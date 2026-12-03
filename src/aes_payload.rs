//! AES Encrypted Payload Extractor
//!
//! Extracts AES-encrypted payloads from JavaScript/TypeScript files,
//! decrypts them using keys found in the same code, and writes the
//! decrypted content to temp files for analysis.
//!
//! Common malware pattern:
//! ```javascript
//! const crypto = require("crypto");
//! let d = crypto.createDecipheriv("aes-256-cbc", "32-byte-key-here", Buffer.from("hex-iv", "hex"));
//! let b = d.update("hex-ciphertext", "hex", "utf8");
//! b += d.final("utf8");
//! eval(b);
//! ```

use crate::Language;
use aho_corasick::AhoCorasick;
use regex::Regex;
use std::ops::Deref;
use std::sync::LazyLock;

/// Represents an extracted AES-encrypted payload
#[derive(Debug)]
pub struct AesExtractedPayload {
    /// In-memory decrypted content
    pub data: Vec<u8>,
    /// Encoding chain (e.g., `["aes-256-cbc"]`)
    pub encoding_chain: Vec<String>,
    /// Preview of decrypted content (first 40 chars, printable only)
    pub preview: String,
    /// What the decrypted payload looks like, when indicators say.
    pub detected_type: Option<Language>,
    /// Byte offset in original file where pattern was found
    pub original_offset: usize,
    /// The algorithm used (e.g., "aes-256-cbc")
    pub algorithm: String,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
struct AesParams<'a> {
    algorithm: &'a str,
    key: AesKey<'a>,
    iv: [u8; 16],
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
enum AesKey<'a> {
    Aes128(&'a [u8; 16]),
    Aes256(&'a [u8; 32]),
}

impl Deref for AesKey<'_> {
    type Target = [u8];

    fn deref(&self) -> &Self::Target {
        match self {
            Self::Aes128(key) => *key,
            Self::Aes256(key) => *key,
        }
    }
}

impl<const N: usize> PartialEq<[u8; N]> for AesKey<'_> {
    fn eq(&self, other: &[u8; N]) -> bool {
        **self == *other
    }
}

/// Extracted ciphertext from code
#[derive(Debug)]
struct CiphertextBlob {
    /// Raw ciphertext bytes (decoded from hex)
    data: Vec<u8>,
    /// Offset in source
    offset: usize,
}

/// Maximum recursion depth for nested decryption
const MAX_RECURSION_DEPTH: usize = 3;

/// Minimum ciphertext length (in hex chars) to consider - filters noise
const MIN_CIPHERTEXT_HEX_LEN: usize = 64;

/// Maximum ciphertext length to prevent memory issues (10MB decoded)
const MAX_CIPHERTEXT_BYTES: usize = 10 * 1024 * 1024;

/// Most ciphertext bytes decrypted per input, across every key, blob and
/// nested layer. Every key is tried on every blob, so without it a file of
/// many keys and blobs costs their product, and each decrypted copy is kept.
const MAX_DECRYPTED_BYTES: usize = 64 * 1024 * 1024;

/// What one attempt costs against [`MAX_DECRYPTED_BYTES`] beyond its
/// ciphertext (key schedule, allocation), so many tiny blobs stay bounded.
const ATTEMPT_OVERHEAD: usize = 1024;

// Pre-compiled regexes for pattern matching
static RE_CREATE_DECIPHERIV: LazyLock<Option<Regex>> = LazyLock::new(|| {
    // Match: createDecipheriv("aes-256-cbc", "key", Buffer.from("iv", "hex"))
    // Or: createDecipheriv("aes-256-cbc", key_var, iv_var)
    Regex::new(
        r#"createDecipheriv\s*\(\s*["']([^"']+)["']\s*,\s*["']([^"']+)["']\s*,\s*Buffer\.from\s*\(\s*["']([a-fA-F0-9]+)["']\s*,\s*["']hex["']\s*\)"#
    )
    .ok()
});

static RE_DECIPHER_UPDATE: LazyLock<Option<Regex>> = LazyLock::new(|| {
    // Match: .update("hex_ciphertext", "hex", "utf8")
    // The hex string can be very long (megabytes)
    Regex::new(
        r#"\.update\s*\(\s*["']([a-fA-F0-9]+)["']\s*,\s*["']hex["']\s*,\s*["']utf8["']\s*\)"#,
    )
    .ok()
});

static RE_HEX_STRING: LazyLock<Option<Regex>> = LazyLock::new(|| {
    // Match long hex strings in quotes (potential ciphertext)
    Regex::new(r#"["']([a-fA-F0-9]{64,})["']"#).ok()
});

static VALID_CODE_INDICATORS: LazyLock<Option<AhoCorasick>> = LazyLock::new(|| {
    AhoCorasick::new([
        "function", "const ", "let ", "var ", "import ", "require(", "module.", "exports",
        "class ", "def ", "if ", "for ", "while ",
    ])
    .ok()
});

static JS_INDICATORS: LazyLock<Option<AhoCorasick>> = LazyLock::new(|| {
    AhoCorasick::new([
        "function",
        "const ",
        "let ",
        "require(",
        "module.exports",
        "=>",
        "async ",
    ])
    .ok()
});

static PYTHON_INDICATORS: LazyLock<Option<AhoCorasick>> =
    LazyLock::new(|| AhoCorasick::new(["def ", "import ", "class "]).ok());

/// Extract AES parameters from JavaScript/TypeScript content
fn extract_aes_params(content: &str) -> Vec<AesParams<'_>> {
    let mut params = Vec::new();
    // A repeated call decrypts nothing new; trying it again only repeats work
    // and output.
    let mut seen = std::collections::HashSet::new();
    let Some(regex) = RE_CREATE_DECIPHERIV.as_ref() else {
        return params;
    };

    // Find createDecipheriv calls with inline key and IV
    for caps in regex.captures_iter(content) {
        let algorithm = caps.get(1).map(|m| m.as_str()).unwrap_or("");
        let key_str = caps.get(2).map(|m| m.as_str()).unwrap_or("");
        let iv_hex = caps.get(3).map(|m| m.as_str()).unwrap_or("");

        let Ok(iv) = hex::decode(iv_hex) else {
            continue;
        };
        let Ok(iv) = <[u8; 16]>::try_from(iv) else {
            continue;
        };

        let key = key_str.as_bytes();
        let key = match algorithm.to_ascii_lowercase().as_str() {
            "aes-128-cbc" | "aes128" => <&[u8; 16]>::try_from(key).ok().map(AesKey::Aes128),
            "aes-256-cbc" | "aes256" => <&[u8; 32]>::try_from(key).ok().map(AesKey::Aes256),
            _ => None,
        };
        if let Some(key) = key {
            let param = AesParams { algorithm, key, iv };
            if seen.insert(param) {
                params.push(param);
            }
        }
    }

    params
}

/// Extract ciphertext blobs from content
fn extract_ciphertext_blobs(content: &str) -> Vec<CiphertextBlob> {
    let mut blobs = Vec::new();
    let Some(update_regex) = RE_DECIPHER_UPDATE.as_ref() else {
        return blobs;
    };

    // First try to find .update("hex", "hex", "utf8") pattern
    for caps in update_regex.captures_iter(content) {
        let hex_str = caps.get(1).map(|m| m.as_str()).unwrap_or("");
        if !(MIN_CIPHERTEXT_HEX_LEN..=2 * MAX_CIPHERTEXT_BYTES).contains(&hex_str.len()) {
            continue;
        }

        if let Ok(data) = hex::decode(hex_str) {
            blobs.push(CiphertextBlob {
                data,
                offset: caps.get(0).map(|m| m.start()).unwrap_or(0),
            });
        }
    }

    // If no .update() pattern found, look for standalone long hex strings
    if blobs.is_empty() {
        let Some(hex_regex) = RE_HEX_STRING.as_ref() else {
            return blobs;
        };

        for caps in hex_regex.captures_iter(content) {
            let hex_str = caps.get(1).map(|m| m.as_str()).unwrap_or("");
            if !(MIN_CIPHERTEXT_HEX_LEN..=2 * MAX_CIPHERTEXT_BYTES).contains(&hex_str.len()) {
                continue;
            }

            // Skip if this looks like an IV (32 hex chars = 16 bytes)
            if hex_str.len() == 32 {
                continue;
            }

            if let Ok(data) = hex::decode(hex_str)
                && data.len() % 16 == 0
            {
                // AES block size check
                blobs.push(CiphertextBlob {
                    data,
                    offset: caps.get(0).map(|m| m.start()).unwrap_or(0),
                });
            }
        }
    }

    blobs
}

/// Decrypt AES-256-CBC ciphertext
pub fn decrypt_aes_256_cbc(ciphertext: &[u8], key: &[u8], iv: &[u8]) -> Option<Vec<u8>> {
    use aes::cipher::{BlockModeDecrypt, KeyIvInit, block_padding::Pkcs7};
    type Aes256CbcDec = cbc::Decryptor<aes::Aes256>;

    if key.len() != 32 || iv.len() != 16 {
        return None;
    }

    let key_array: [u8; 32] = key.try_into().ok()?;
    let iv_array: [u8; 16] = iv.try_into().ok()?;

    let cipher = Aes256CbcDec::new(&key_array.into(), &iv_array.into());
    let mut buf = ciphertext.to_vec();

    let len = cipher.decrypt_padded::<Pkcs7>(&mut buf).ok()?.len();
    buf.truncate(len);
    Some(buf)
}

/// Decrypt AES-128-CBC ciphertext
pub fn decrypt_aes_128_cbc(ciphertext: &[u8], key: &[u8], iv: &[u8]) -> Option<Vec<u8>> {
    use aes::cipher::{BlockModeDecrypt, KeyIvInit, block_padding::Pkcs7};
    type Aes128CbcDec = cbc::Decryptor<aes::Aes128>;

    if key.len() != 16 || iv.len() != 16 {
        return None;
    }

    let key_array: [u8; 16] = key.try_into().ok()?;
    let iv_array: [u8; 16] = iv.try_into().ok()?;

    let cipher = Aes128CbcDec::new(&key_array.into(), &iv_array.into());
    let mut buf = ciphertext.to_vec();

    let len = cipher.decrypt_padded::<Pkcs7>(&mut buf).ok()?.len();
    buf.truncate(len);
    Some(buf)
}

/// Try to decrypt ciphertext with given params
fn try_decrypt(ciphertext: &[u8], params: &AesParams<'_>) -> Option<Vec<u8>> {
    match params.key {
        AesKey::Aes128(key) => decrypt_aes_128_cbc(ciphertext, key, &params.iv),
        AesKey::Aes256(key) => decrypt_aes_256_cbc(ciphertext, key, &params.iv),
    }
}

/// Validate that decrypted content looks reasonable
fn validate_decrypted_content(plaintext: &[u8]) -> bool {
    if plaintext.is_empty() {
        return false;
    }

    // Check if it's valid UTF-8 (most JavaScript payloads are)
    let Ok(text) = std::str::from_utf8(plaintext) else {
        // Could be binary, check for known binary signatures
        if plaintext.len() > 4 {
            // ELF, Mach-O, PE signatures
            if matches!(
                plaintext.first_chunk::<2>(),
                Some([0x7F, b'E'] | [0xFE, 0xED] | [0xCA, 0xFE] | [b'M', b'Z'])
            ) {
                return true;
            }
        }
        return false;
    };

    // For text content, check it's not just random garbage

    // Must have some alphanumeric content
    let alpha_count = text.chars().filter(|c| c.is_alphanumeric()).count();
    if alpha_count < plaintext.len() / 4 {
        return false;
    }

    // Check for common code patterns
    VALID_CODE_INDICATORS
        .as_ref()
        .is_some_and(|indicators| indicators.is_match(text))
}

/// Detect the type of decrypted payload
fn detect_payload_type(data: &[u8]) -> Option<Language> {
    // Check if valid UTF-8
    let Ok(text) = std::str::from_utf8(data) else {
        return None;
    };

    // JavaScript indicators
    if JS_INDICATORS
        .as_ref()
        .is_some_and(|indicators| indicators.is_match(text))
    {
        return Some(Language::JavaScript);
    }

    // Python indicators
    if PYTHON_INDICATORS
        .as_ref()
        .is_some_and(|indicators| indicators.is_match(text))
    {
        return Some(Language::Python);
    }

    // Shell indicators
    if text.starts_with("#!/") || text.contains("echo ") {
        return Some(Language::Shell);
    }

    None
}

/// Generate a preview string (first 40 chars, printable only)
fn generate_preview(data: &[u8]) -> String {
    let is_printable = data.iter().take(40).all(|&b| {
        b.is_ascii_alphanumeric()
            || b.is_ascii_punctuation()
            || b == b' '
            || b == b'\n'
            || b == b'\r'
            || b == b'\t'
    });

    if !is_printable {
        return "<binary data>".to_string();
    }

    let preview = String::from_utf8_lossy(data.get(..40).unwrap_or(data));
    preview.replace('\n', " ").replace('\r', "")
}

/// Extract all AES-encrypted payloads from JavaScript/TypeScript content
#[must_use]
pub fn extract_aes_payloads(content: &[u8]) -> Vec<AesExtractedPayload> {
    let mut payloads = Vec::new();

    // The extractor only matches `createDecipheriv(...)`. Skip the
    // hex-blob regexes on the >99% of JS members that have no AES.
    if memchr::memmem::find(content, b"createDecipheriv").is_none() {
        return payloads;
    }

    // Convert to string (AES patterns are in text)
    let Ok(content_str) = std::str::from_utf8(content) else {
        return payloads;
    };

    // Extract AES parameters and ciphertext
    let params_list = extract_aes_params(content_str);
    let ciphertext_list = extract_ciphertext_blobs(content_str);

    if params_list.is_empty() || ciphertext_list.is_empty() {
        return payloads;
    }

    // Try all combinations of params and ciphertext
    let mut budget = MAX_DECRYPTED_BYTES;
    for params in &params_list {
        for blob in &ciphertext_list {
            let Some(left) = budget.checked_sub(blob.data.len() + ATTEMPT_OVERHEAD) else {
                tracing::debug!("AES payload search hit its work budget");
                return payloads;
            };
            budget = left;
            if let Some(decrypted) = try_decrypt(&blob.data, params) {
                // Validate the decrypted content
                if !validate_decrypted_content(&decrypted) {
                    continue;
                }

                // Detect type
                let detected_type = detect_payload_type(&decrypted);

                // Try nested decryption (up to MAX_RECURSION_DEPTH)
                let (final_decrypted, encoding_chain) =
                    decrypt_nested(decrypted, vec![params.algorithm.to_owned()], 1, &mut budget);
                let preview = generate_preview(&final_decrypted);

                payloads.push(AesExtractedPayload {
                    data: final_decrypted,
                    encoding_chain,
                    preview,
                    detected_type,
                    original_offset: blob.offset,
                    algorithm: params.algorithm.to_owned(),
                });

                // Found a valid decryption, don't try other combinations
                // for this ciphertext
                break;
            }
        }
    }

    payloads
}

/// Recursively try to decrypt nested AES payloads
fn decrypt_nested(
    data: Vec<u8>,
    mut chain: Vec<String>,
    depth: usize,
    budget: &mut usize,
) -> (Vec<u8>, Vec<String>) {
    if depth >= MAX_RECURSION_DEPTH
        // Like the outer pass, skip the regexes without a decipher call.
        || memchr::memmem::find(&data, b"createDecipheriv").is_none()
    {
        return (data, chain);
    }

    // Try to find AES patterns in decrypted content
    let Ok(content_str) = std::str::from_utf8(&data) else {
        return (data, chain);
    };

    let params_list = extract_aes_params(content_str);
    let ciphertext_list = extract_ciphertext_blobs(content_str);

    // Try first valid decryption
    for params in &params_list {
        for blob in &ciphertext_list {
            let Some(left) = budget.checked_sub(blob.data.len() + ATTEMPT_OVERHEAD) else {
                return (data, chain);
            };
            *budget = left;
            if let Some(decrypted) = try_decrypt(&blob.data, params)
                && validate_decrypted_content(&decrypted)
            {
                chain.push(params.algorithm.to_owned());
                return decrypt_nested(decrypted, chain, depth + 1, budget);
            }
        }
    }

    (data, chain)
}

#[cfg(test)]
#[path = "aes_payload_test.rs"]
mod tests;
