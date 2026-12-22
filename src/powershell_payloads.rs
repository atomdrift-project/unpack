//! Bounded reconstruction of literal PowerShell payload containers.
//! No script functions are executed. AES candidates require explicit CBC and
//! PKCS7 usage, valid padding and a recognized source/binary result. Candidate
//! relationships are hypotheses, not claims that the program executed them.
use base64::{
    Engine as _,
    engine::general_purpose::{STANDARD, URL_SAFE_NO_PAD},
};
use regex::Regex;
use std::sync::LazyLock;

use crate::aes_payload::{decrypt_aes_128_cbc, decrypt_aes_256_cbc};

/// What a recovered payload is.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Kind {
    /// A PE image whose headers parse.
    Pe,
    /// UTF-8 text: the caller decides whether it is source code.
    Text,
}

/// One payload rebuilt from a PowerShell script's literals.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Payload {
    /// Where its literal starts in the script.
    pub offset: usize,
    /// How it was encoded, outermost first, `/`-separated
    /// (`decimal-byte-array`, `base64/aes-cbc`, `base64/xor`,
    /// `base64/xor/base64`).
    pub encoding: &'static str,
    /// What it is.
    pub kind: Kind,
    /// The payload bytes.
    pub data: Vec<u8>,
}

const MAX_SOURCE: usize = 24 * 1024 * 1024;
const MAX_BYTES: usize = 10 * 1024 * 1024;
const MAX_RESULTS: usize = 8;

/// An assignment of a one-line string, or of a here-string up to its body.
static LITERALS: LazyLock<Option<Regex>> = LazyLock::new(|| {
    Regex::new(
        r#"(?m)^\s*\$[A-Za-z_][\w:]*\s*=\s*(?:'([^'\r\n]*)'|"([^"\r\n]*)"|@'\r?(\n)|@"\r?(\n))"#,
    )
    .ok()
});

/// The first `max` strings `source` assigns to variables: each one's text,
/// offset and whether it was double-quoted.
///
/// Here-string terminators are searched for outside the regex: inside it,
/// every unclosed opening would scan to the end of the file again.
fn assigned_strings(source: &str, max: usize) -> Vec<(&str, usize, bool)> {
    let mut out = Vec::new();
    let Some(re) = LITERALS.as_ref() else {
        return out;
    };
    let mut from = 0;
    // Whether a terminator of each quote may still follow.
    let mut single = true;
    let mut double = true;
    while out.len() < max
        && let Some(c) = re.captures_at(source, from)
        && let Some(end) = c.get(0).map(|m| m.end())
    {
        from = end;
        if let Some(m) = c.get(1).or(c.get(2)) {
            out.push((m.as_str(), m.start(), c.get(2).is_some()));
            continue;
        }
        let is_double = c.get(4).is_some();
        let (terminator, open) = if is_double {
            ("\n\"@", &mut double)
        } else {
            ("\n'@", &mut single)
        };
        if !*open {
            continue;
        }
        let Some(body) = source.get(end..).and_then(|rest| {
            rest.get(..memchr::memmem::find(rest.as_bytes(), terminator.as_bytes())?)
        }) else {
            *open = false;
            continue;
        };
        from = end + body.len() + terminator.len();
        out.push((body.strip_suffix('\r').unwrap_or(body), end, is_double));
    }
    out
}
static BYTE_ARRAY: LazyLock<Option<Regex>> = LazyLock::new(|| {
    Regex::new(r"(?i)\[\s*byte\s*\[\s*\]\s*\]\s*\$[A-Za-z_]\w*\s*=\s*@?\(\s*([0-9,\s]{512,})\s*\)")
        .ok()
});

/// Whether `haystack` contains `needle`, ASCII case ignored, without copying
/// the haystack to lowercase it.
pub(crate) fn contains_ignore_ascii_case(haystack: &[u8], needle: &[u8]) -> bool {
    let Some((&first, rest)) = needle.split_first() else {
        return true;
    };
    memchr::memchr2_iter(
        first.to_ascii_lowercase(),
        first.to_ascii_uppercase(),
        haystack,
    )
    .any(|at| {
        haystack
            .get(at + 1..at + needle.len())
            .is_some_and(|tail| tail.eq_ignore_ascii_case(rest))
    })
}

fn base64_bytes(value: &str) -> Option<Vec<u8>> {
    if value.len() > MAX_SOURCE {
        return None;
    }
    let clean: Vec<u8> = value.bytes().filter(|b| !b.is_ascii_whitespace()).collect();
    if clean.len() > MAX_BYTES * 4 / 3 + 4 {
        return None;
    }
    STANDARD
        .decode(&clean)
        .or_else(|_| URL_SAFE_NO_PAD.decode(&clean))
        .ok()
}

fn valid_pe(bytes: &[u8]) -> bool {
    bytes.len() >= 256 && crate::image::pe(bytes).is_some()
}

/// Keep `data` when it is a PE, or (unless `pe_only`) UTF-8 text.
fn push(
    out: &mut Vec<Payload>,
    data: Vec<u8>,
    encoding: &'static str,
    offset: usize,
    pe_only: bool,
) {
    if data.len() > MAX_BYTES || out.len() >= MAX_RESULTS || out.iter().any(|p| p.data == data) {
        return;
    }
    let kind = if valid_pe(&data) {
        Kind::Pe
    } else if pe_only || std::str::from_utf8(&data).is_err() {
        return;
    } else {
        Kind::Text
    };
    out.push(Payload {
        offset,
        encoding,
        kind,
        data,
    });
}

/// Payloads a PowerShell script of at most 24 MiB carries as literals: a
/// typed decimal byte array holding a PE, or Base64 constants decrypted by
/// explicit AES-CBC/PKCS7 or `-bxor` code in the same script. At most eight.
#[must_use]
pub fn extract(content: &[u8]) -> Vec<Payload> {
    let mut out = Vec::new();
    if content.len() > MAX_SOURCE {
        return out;
    }
    let has = |needle: &str| contains_ignore_ascii_case(content, needle.as_bytes());
    let byte_array = has("byte");
    let aes = has("security.cryptography.aes")
        && has("ciphermode]::cbc")
        && has("paddingmode]::pkcs7")
        && has("createdecryptor");
    let xor = has("-bxor") && has("frombase64string") && memchr::memchr(b'%', content).is_some();
    if !byte_array && !aes && !xor {
        return out;
    }
    let Ok(source) = std::str::from_utf8(content) else {
        return out;
    };
    // A typed decimal byte array can contain a complete native or managed PE.
    if byte_array && let Some(re) = BYTE_ARRAY.as_ref() {
        for c in re.captures_iter(source).take(MAX_RESULTS) {
            let Some(m) = c.get(1) else {
                continue;
            };
            let data = m
                .as_str()
                .split(',')
                .map(|s| s.trim().parse::<u8>().ok())
                .collect::<Option<Vec<_>>>();
            if let Some(data) = data {
                push(&mut out, data, "decimal-byte-array", m.start(), true);
            }
        }
    }
    if !aes && !xor {
        return out;
    }
    let literals: Vec<_> = assigned_strings(source, 64)
        .into_iter()
        // Interpolated double-quoted values are not constants.
        .filter(|(text, _, double)| !double || !text.contains(['$', '`']))
        .map(|(text, offset, _)| (text, offset))
        .collect();
    let decoded: Vec<_> = literals
        .iter()
        .filter_map(|(s, o)| base64_bytes(s).map(|b| (b, *o)))
        .collect();
    let mut work = 128 * 1024 * 1024usize;
    if aes {
        let keys: Vec<_> = decoded
            .iter()
            .filter(|(b, _)| matches!(b.len(), 16 | 32))
            .take(8)
            .collect();
        let ivs: Vec<_> = decoded
            .iter()
            .filter(|(b, _)| b.len() == 16)
            .take(8)
            .collect();
        for (cipher, offset) in decoded
            .iter()
            .filter(|(b, _)| b.len() >= 64 && b.len().is_multiple_of(16))
            .take(8)
        {
            for (key, _) in &keys {
                for (iv, _) in &ivs {
                    let Some(remaining) = work.checked_sub(cipher.len()) else {
                        return out;
                    };
                    work = remaining;
                    let plain = if key.len() == 32 {
                        decrypt_aes_256_cbc(cipher, key, iv)
                    } else {
                        decrypt_aes_128_cbc(cipher, key, iv)
                    };
                    if let Some(plain) = plain {
                        push(&mut out, plain, "base64/aes-cbc", *offset, false);
                    }
                }
            }
        }
    }
    if xor {
        let keys: Vec<_> = literals
            .iter()
            .filter(|(s, _)| !s.is_empty() && s.len() <= 64 && s.is_ascii())
            .take(16)
            .collect();
        for (cipher, offset) in decoded.iter().filter(|(b, _)| b.len() >= 256).take(8) {
            for (key, _) in &keys {
                let Some(remaining) = work.checked_sub(cipher.len()) else {
                    return out;
                };
                work = remaining;
                let plain: Vec<u8> = cipher
                    .iter()
                    .zip(key.as_bytes().iter().cycle())
                    .map(|(b, k)| b ^ k)
                    .collect();
                if valid_pe(&plain) {
                    push(&mut out, plain, "base64/xor", *offset, true);
                } else if let Ok(text) = std::str::from_utf8(&plain)
                    && let Some(pe) = base64_bytes(text)
                {
                    push(&mut out, pe, "base64/xor/base64", *offset, true);
                }
            }
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn assigned_strings_match_powershell_quoting() {
        let source = "$a = 'one'\r\n$b=\"two\"\n$c = @'\r\nthr\nee\r\n'@\n$d=@\"\n$x\n\"@\n\
                      $e=@'\n\n'@\n$f=@\"\nopen\n$g='last'\n";
        let found = assigned_strings(source, 64);
        let texts: Vec<_> = found
            .iter()
            .map(|&(text, _, double)| (text, double))
            .collect();
        assert_eq!(
            texts,
            [
                ("one", false),
                ("two", true),
                ("thr\nee", false),
                ("$x", true),
                ("", false),
                ("last", false)
            ]
        );
        for (text, offset, _) in found {
            assert!(source[offset..].starts_with(text));
        }
        assert_eq!(assigned_strings(source, 2).len(), 2);
    }
    use aes::cipher::{BlockModeEncrypt, KeyIvInit, block_padding::Pkcs7};

    fn pe() -> Vec<u8> {
        let mut b = vec![0u8; 1024];
        b[..2].copy_from_slice(b"MZ");
        b[60..64].copy_from_slice(&128u32.to_le_bytes());
        b[128..132].copy_from_slice(b"PE\0\0");
        b[132..134].copy_from_slice(&0x14cu16.to_le_bytes());
        b[148..150].copy_from_slice(&224u16.to_le_bytes());
        b[152..154].copy_from_slice(&0x10bu16.to_le_bytes());
        b
    }

    #[test]
    fn decimal_pe_requires_byte_range_and_complete_header() {
        let bytes = pe();
        assert!(valid_pe(&bytes));
        let numbers = bytes
            .iter()
            .map(u8::to_string)
            .collect::<Vec<_>>()
            .join(",");
        let code = format!("[Byte[]]$renamed = ({numbers})");
        let out = extract(code.as_bytes());
        assert_eq!(
            (out[0].kind, out[0].encoding),
            (Kind::Pe, "decimal-byte-array")
        );
        assert_eq!(out[0].data, bytes);
        assert!(extract(code.replace("77,90", "999,90").as_bytes()).is_empty());
        assert!(extract(code.replace("77,90", "77,91").as_bytes()).is_empty());
    }

    #[test]
    fn xor_rekeys_and_renames_without_executing_functions() {
        for key in ["different-key", "second_key!"] {
            let text = STANDARD.encode(pe());
            let bytes: Vec<_> = text
                .bytes()
                .enumerate()
                .map(|(i, b)| b ^ key.as_bytes()[i % key.len()])
                .collect();
            let code = format!(
                "$seed = '{key}'\n$blob = '{}'\n[Convert]::FromBase64String($blob); $output[$i] = $raw[$i] -bxor $key[$i % $key.Length]",
                STANDARD.encode(bytes)
            );
            let out = extract(code.as_bytes());
            assert_eq!(out.len(), 1);
            assert_eq!(out[0].data, pe());
            assert!(extract(code.replace("-bxor", "-bor").as_bytes()).is_empty());
        }
    }

    #[test]
    fn aes_accepts_multiline_and_rejects_wrong_key_mode_and_interpolation() {
        let plain=b"$ErrorActionPreference = 'Stop'\nWrite-Host 'decoded constant script'\nNew-Object IO.MemoryStream\n";
        let key = [37u8; 32];
        let iv = [59u8; 16];
        let encrypted = cbc::Encryptor::<aes::Aes256>::new(&key.into(), &iv.into())
            .encrypt_padded_vec::<Pkcs7>(plain);
        let code = format!(
            "$one = @'\r\n{}\r\n'@\r\n$two = '{}'\n$three = '{}'\n$a=[System.Security.Cryptography.Aes]::Create(); $a.Mode=[Security.Cryptography.CipherMode]::CBC; $a.Padding=[Security.Cryptography.PaddingMode]::PKCS7; $a.CreateDecryptor()",
            STANDARD.encode(encrypted),
            STANDARD.encode(key),
            STANDARD.encode(iv)
        );
        let out = extract(code.as_bytes());
        assert_eq!(out.len(), 1);
        assert_eq!(out[0].data, plain);
        assert_eq!(out[0].kind, Kind::Text);
        assert_eq!(out[0].encoding, "base64/aes-cbc");
        assert!(extract(code.replace("::CBC", "::ECB").as_bytes()).is_empty());
        assert!(
            extract(
                code.replace(&STANDARD.encode(key), &STANDARD.encode([4u8; 32]))
                    .as_bytes()
            )
            .is_empty()
        );
        assert!(
            extract(
                code.replace(
                    &format!("'{}'", STANDARD.encode(key)),
                    &format!("\"${}\"", STANDARD.encode(key))
                )
                .as_bytes()
            )
            .is_empty()
        );
    }
}
