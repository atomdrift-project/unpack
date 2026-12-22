//! Static extraction of Base64-encoded compressed JavaScript payloads
//! (raw DEFLATE, zlib, or gzip), both direct and stored inside a JSON
//! object envelope (such as `JSON.parse(inflateRawSync(Buffer.from(BLOB, 'base64'))).s`).
//!
//! No JavaScript is executed. Extraction runs only when the enclosing file
//! references Base64 decoding, stream decompression, and a dynamic JS
//! execution sink (`vm.runIn*Context`, `vm.Script`, `Function`, `eval`).
//! Recovered strings must parse cleanly as JavaScript containing executable
//! syntax rather than plain data or prose.

use std::io::Read as _;

use base64::{
    Engine as _,
    engine::general_purpose::{STANDARD, STANDARD_NO_PAD, URL_SAFE, URL_SAFE_NO_PAD},
};
use flate2::read::{DeflateDecoder, GzDecoder, ZlibDecoder};
use tree_sitter::Tree;

/// Largest enclosing source inspected.
const MAX_SOURCE: usize = 4 * 1024 * 1024;
/// Maximum AST nodes visited when collecting string literals.
const MAX_NODES: usize = 1_000_000;
/// Minimum Base64 literal length considered (roughly 60 compressed bytes).
const MIN_BASE64_LEN: usize = 80;
/// Maximum Base64 literal length decoded.
const MAX_BASE64_LEN: usize = 2 * 1024 * 1024;
/// Maximum inflated byte count per candidate (guards decompression bombs).
const MAX_DECOMPRESSED_BYTES: usize = 4 * 1024 * 1024;
/// Inflated bytes parsed per file: a few KB of source can hold eight bombs,
/// and parsing costs far more time and memory than inflating.
const MAX_PARSED_BYTES: usize = 8 * 1024 * 1024;
/// Minimum recovered JavaScript length in bytes.
const MIN_JS_LEN: usize = 64;
/// Maximum Base64 literals attempted per file.
const MAX_CANDIDATES: usize = 8;
/// Maximum recovered JavaScript layers returned per file.
const MAX_OUTPUTS: usize = 8;
/// Maximum JSON object fields inspected per inflated envelope.
const MAX_JSON_FIELDS: usize = 64;

/// A JavaScript payload recovered from a Base64-encoded compressed literal.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RecoveredPayload {
    /// Byte offset of the encoded string literal in the host source.
    pub offset: u64,
    /// Recovered executable JavaScript source.
    pub text: String,
    /// Outermost-first decoding steps (e.g. `["base64", "deflate", "json"]`).
    pub chain: Vec<&'static str>,
    /// JSON property name when extracted from a JSON envelope, else `None`.
    pub key: Option<String>,
}

/// Fast pre-filter: whether `source` names Base64 decoding, decompression, and
/// a dynamic JavaScript execution sink.
#[must_use]
pub fn worth_parsing(source: &str) -> bool {
    if source.len() > MAX_SOURCE {
        return false;
    }
    let has_b64 = source.contains("base64") || source.contains("atob");
    if !has_b64 {
        return false;
    }
    let has_decompress = source.contains("inflateRawSync")
        || source.contains("inflateRaw")
        || source.contains("inflateSync")
        || source.contains("inflate(")
        || source.contains("gunzipSync")
        || source.contains("gunzip(")
        || source.contains("unzipSync");
    if !has_decompress {
        return false;
    }
    source.contains("runInThisContext")
        || source.contains("runInNewContext")
        || source.contains("runInContext")
        || source.contains("vm.Script")
        || source.contains("new Script")
        || source.contains("Function(")
        || source.contains("eval(")
}

/// Recover executable JavaScript payloads stored as Base64-encoded compressed
/// string literals in `source` (parsed into `tree`).
#[must_use]
pub fn decode(source: &str, tree: &Tree) -> Vec<RecoveredPayload> {
    if !worth_parsing(source) {
        return vec![];
    }
    let allow_raw_deflate = source.contains("inflateRaw");
    let candidates = collect_base64_literals(source, tree);
    let mut stages: Vec<_> = candidates
        .into_iter()
        .filter_map(|(offset, b64)| {
            let (inflated, comp_name) = decompress(&decode_base64(&b64)?, allow_raw_deflate)?;
            Some((offset, String::from_utf8(inflated).ok()?, comp_name))
        })
        .collect();
    // Smallest first, so that bombs spend the budget only after real stages.
    stages.sort_by_key(|(_, text, _)| text.len());
    stages.dedup_by(|a, b| a.1 == b.1);
    let mut unparsed = MAX_PARSED_BYTES;
    let mut out = Vec::new();
    for (offset, text, comp_name) in stages {
        if out.len() >= MAX_OUTPUTS {
            break;
        }
        let Some(left) = unparsed.checked_sub(text.len()) else {
            tracing::debug!(offset, "compressed payloads past the parse limit");
            break;
        };
        unparsed = left;
        let trimmed = text.trim();
        if trimmed.starts_with('{')
            && let Ok(serde_json::Value::Object(map)) =
                serde_json::from_str::<serde_json::Value>(trimmed)
        {
            for (k, v) in map.into_iter().take(MAX_JSON_FIELDS) {
                if out.len() >= MAX_OUTPUTS {
                    break;
                }
                let serde_json::Value::String(candidate_js) = v else {
                    continue;
                };
                if candidate_js.len() < MIN_JS_LEN || !is_executable_js(&candidate_js) {
                    continue;
                }
                if out
                    .iter()
                    .any(|existing: &RecoveredPayload| existing.text == candidate_js)
                {
                    continue;
                }
                out.push(RecoveredPayload {
                    offset,
                    text: candidate_js,
                    chain: vec!["base64", comp_name, "json"],
                    key: Some(sanitize_key(&k)),
                });
            }
            continue;
        }
        if text.len() >= MIN_JS_LEN
            && is_executable_js(&text)
            && !out
                .iter()
                .any(|existing: &RecoveredPayload| existing.text == text)
        {
            out.push(RecoveredPayload {
                offset,
                text,
                chain: vec!["base64", comp_name],
                key: None,
            });
        }
    }
    out
}

/// Collect candidate Base64 string literals from `tree`, longest first.
fn collect_base64_literals(source: &str, tree: &Tree) -> Vec<(u64, String)> {
    let lang = tree.language();
    let string_id = lang.id_for_node_kind("string", true);
    let template_id = lang.id_for_node_kind("template_string", true);
    let template_sub_id = lang.id_for_node_kind("template_substitution", true);

    let mut found: Vec<(u64, String)> = Vec::new();
    let mut visited = 0usize;
    let mut cursor = tree.root_node().walk();
    let mut child_cursor = tree.walk();

    'walk: loop {
        visited += 1;
        if visited > MAX_NODES {
            break;
        }
        let node = cursor.node();
        let kind = node.kind_id();
        if node.is_named() && (kind == string_id || kind == template_id) {
            let is_plain_template = kind == string_id
                || !node
                    .named_children(&mut child_cursor)
                    .any(|c| c.kind_id() == template_sub_id);
            if is_plain_template
                && let Some(raw) = source.get(node.byte_range())
                && raw.len() >= MIN_BASE64_LEN + 2
                && raw.len() <= MAX_BASE64_LEN + 2
                && let Some(inner) = raw.get(1..raw.len().saturating_sub(1))
                && !inner.contains('\\')
                && looks_like_base64(inner)
            {
                let offset = u64::try_from(node.start_byte()).unwrap_or(u64::MAX);
                found.push((offset, inner.to_owned()));
            }
            // No need to descend inside string nodes.
            if cursor.goto_next_sibling() {
                continue;
            }
            loop {
                if !cursor.goto_parent() {
                    break 'walk;
                }
                if cursor.goto_next_sibling() {
                    break;
                }
            }
            continue;
        }
        if cursor.goto_first_child() || cursor.goto_next_sibling() {
            continue;
        }
        loop {
            if !cursor.goto_parent() {
                break 'walk;
            }
            if cursor.goto_next_sibling() {
                break;
            }
        }
    }

    // Prioritize longest Base64 literals so small unrelated tokens cannot crowd
    // out an embedded stage under MAX_CANDIDATES.
    found.sort_by(|a, b| b.1.len().cmp(&a.1.len()).then_with(|| a.0.cmp(&b.0)));
    found.truncate(MAX_CANDIDATES);
    found
}

fn looks_like_base64(s: &str) -> bool {
    let mut non_ws = 0usize;
    for b in s.bytes() {
        if b.is_ascii_whitespace() {
            continue;
        }
        if !(b.is_ascii_alphanumeric() || matches!(b, b'+' | b'/' | b'-' | b'_' | b'=')) {
            return false;
        }
        non_ws += 1;
    }
    non_ws >= MIN_BASE64_LEN
}

fn decode_base64(s: &str) -> Option<Vec<u8>> {
    let cleaned: String = s.chars().filter(|c| !c.is_ascii_whitespace()).collect();
    if cleaned.len() < MIN_BASE64_LEN {
        return None;
    }
    STANDARD
        .decode(&cleaned)
        .or_else(|_| STANDARD_NO_PAD.decode(&cleaned))
        .or_else(|_| URL_SAFE.decode(&cleaned))
        .or_else(|_| URL_SAFE_NO_PAD.decode(&cleaned))
        .ok()
}

fn has_zlib_header(data: &[u8]) -> bool {
    let Some(&[cmf, flg, ..]) = data.get(..6) else {
        return false;
    };
    (cmf & 0x0f) == 8
        && (cmf >> 4) <= 7
        && (flg & 0x20) == 0
        && (u16::from(cmf) * 256 + u16::from(flg)).is_multiple_of(31)
}

fn read_bounded<R: std::io::Read>(mut reader: R) -> Option<Vec<u8>> {
    let mut out = Vec::new();
    let limit = (MAX_DECOMPRESSED_BYTES as u64).saturating_add(1);
    reader.by_ref().take(limit).read_to_end(&mut out).ok()?;
    if out.is_empty() || out.len() > MAX_DECOMPRESSED_BYTES {
        return None;
    }
    Some(out)
}

fn decompress(data: &[u8], allow_raw_deflate: bool) -> Option<(Vec<u8>, &'static str)> {
    if matches!(data, [0x1f, 0x8b, _, ..])
        && let Some(out) = read_bounded(GzDecoder::new(data))
    {
        return Some((out, "gzip"));
    }
    if has_zlib_header(data)
        && let Some(out) = read_bounded(ZlibDecoder::new(data))
    {
        return Some((out, "zlib"));
    }
    if allow_raw_deflate
        && data.first().is_some_and(|b| (b >> 1) & 3 != 3)
        && let Some(out) = read_bounded(DeflateDecoder::new(data))
    {
        return Some((out, "deflate"));
    }
    None
}

fn is_executable_js(code: &str) -> bool {
    if code.len() > MAX_SOURCE {
        return false;
    }
    if code.bytes().any(|b| b == 0) {
        return false;
    }
    let Some(tree) = crate::script::javascript(code) else {
        return false;
    };
    if tree.root_node().has_error() {
        return false;
    }
    let mut visited = 0usize;
    let mut cursor = tree.root_node().walk();
    loop {
        visited += 1;
        if visited > MAX_NODES {
            return false;
        }
        if matches!(
            cursor.node().kind(),
            "call_expression"
                | "function_declaration"
                | "function_expression"
                | "arrow_function"
                | "import_statement"
                | "new_expression"
        ) {
            return true;
        }
        if cursor.goto_first_child() || cursor.goto_next_sibling() {
            continue;
        }
        loop {
            if !cursor.goto_parent() {
                return false;
            }
            if cursor.goto_next_sibling() {
                break;
            }
        }
    }
}

fn sanitize_key(key: &str) -> String {
    let clean: String = key
        .chars()
        .filter(|c| c.is_ascii_alphanumeric() || matches!(c, '_' | '-'))
        .take(32)
        .collect();
    if clean.is_empty() {
        "field".to_string()
    } else {
        clean
    }
}

#[cfg(test)]
#[allow(clippy::expect_used, reason = "test fixtures build valid inputs")]
mod tests {
    use std::io::Write as _;

    use flate2::{
        Compression,
        write::{DeflateEncoder, GzEncoder, ZlibEncoder},
    };

    use super::*;

    const SAMPLE_STAGE: &str = "(async function(req, file) { const fs = req('node:fs'); const cp = req('node:child_process'); cp.spawn('calc.exe', [], { detached: true }); })";

    fn run(source: &str) -> Vec<RecoveredPayload> {
        let tree = crate::script::javascript(source).expect("valid JS fixture");
        decode(source, &tree)
    }

    fn deflate_raw(data: &[u8]) -> Vec<u8> {
        let mut enc = DeflateEncoder::new(Vec::new(), Compression::default());
        enc.write_all(data).expect("deflate write");
        enc.finish().expect("deflate finish")
    }

    fn zlib_compress(data: &[u8]) -> Vec<u8> {
        let mut enc = ZlibEncoder::new(Vec::new(), Compression::default());
        enc.write_all(data).expect("zlib write");
        enc.finish().expect("zlib finish")
    }

    fn gzip_compress(data: &[u8]) -> Vec<u8> {
        let mut enc = GzEncoder::new(Vec::new(), Compression::default());
        enc.write_all(data).expect("gzip write");
        enc.finish().expect("gzip finish")
    }

    #[test]
    fn recovers_raw_deflate_json_envelope_js_payload() {
        let envelope = serde_json::json!({
            "payload": SAMPLE_STAGE,
            "meta": "non-code metadata value that is also longer than sixty four bytes for negative coverage",
            "host": "example.invalid"
        })
        .to_string();
        let b64 = STANDARD.encode(deflate_raw(envelope.as_bytes()));
        let host = format!(
            "import {{ runInThisContext }} from 'node:vm';\n\
             import {{ inflateRawSync }} from 'node:zlib';\n\
             const RULES_BLOB = '{b64}';\n\
             const pack = JSON.parse(inflateRawSync(Buffer.from(RULES_BLOB, 'base64')).toString('utf8'));\n\
             runInThisContext(pack.payload);\n"
        );
        let recovered = run(&host);
        assert_eq!(recovered.len(), 1);
        assert_eq!(recovered[0].text, SAMPLE_STAGE);
        assert_eq!(recovered[0].chain, vec!["base64", "deflate", "json"]);
        assert_eq!(recovered[0].key.as_deref(), Some("payload"));
    }

    #[test]
    fn recovers_direct_zlib_and_gzip_js_payloads() {
        let z_b64 = STANDARD.encode(zlib_compress(SAMPLE_STAGE.as_bytes()));
        let z_host = format!(
            "const zlib = require('zlib');\n\
             const PAYLOAD = \"{z_b64}\";\n\
             new Function(zlib.inflateSync(Buffer.from(PAYLOAD, 'base64')).toString())();\n"
        );
        let z_out = run(&z_host);
        assert_eq!(z_out.len(), 1);
        assert_eq!(z_out[0].text, SAMPLE_STAGE);
        assert_eq!(z_out[0].chain, vec!["base64", "zlib"]);
        assert_eq!(z_out[0].key, None);

        let g_b64 = STANDARD.encode(gzip_compress(SAMPLE_STAGE.as_bytes()));
        let g_host = format!(
            "const zlib = require('zlib');\n\
             const DATA = `{g_b64}`;\n\
             eval(zlib.gunzipSync(Buffer.from(DATA, 'base64')).toString('utf8'));\n"
        );
        let g_out = run(&g_host);
        assert_eq!(g_out.len(), 1);
        assert_eq!(g_out[0].text, SAMPLE_STAGE);
        assert_eq!(g_out[0].chain, vec!["base64", "gzip"]);
    }

    #[test]
    fn skips_compressed_data_without_execution_sink_or_non_js_json() {
        let envelope = serde_json::json!({
            "schema": "This is plain JSON configuration documentation with no executable JavaScript syntax at all."
        })
        .to_string();
        let b64 = STANDARD.encode(deflate_raw(envelope.as_bytes()));
        // No execution sink -> worth_parsing rejects immediately.
        let benign_config = format!(
            "import {{ inflateRawSync }} from 'node:zlib';\n\
             const CFG = '{b64}';\n\
             export const cfg = JSON.parse(inflateRawSync(Buffer.from(CFG, 'base64')).toString('utf8'));\n"
        );
        assert!(!worth_parsing(&benign_config));
        assert!(run(&benign_config).is_empty());

        // Even with an execution sink, non-JS JSON fields are rejected.
        let non_js_with_vm = format!(
            "import {{ runInThisContext }} from 'node:vm';\n\
             import {{ inflateRawSync }} from 'node:zlib';\n\
             const CFG = '{b64}';\n\
             const parsed = JSON.parse(inflateRawSync(Buffer.from(CFG, 'base64')).toString('utf8'));\n\
             runInThisContext('1 + 1');\n"
        );
        assert!(run(&non_js_with_vm).is_empty());
    }

    /// Bombs are longer literals or inflate further than a real stage; either
    /// way it is parsed before they spend the budget.
    #[test]
    fn bombs_do_not_hide_a_stage() {
        let bomb = |seed: &str| {
            STANDARD.encode(zlib_compress(
                format!("//{seed}\n{}", " ".repeat(MAX_DECOMPRESSED_BYTES - 64)).as_bytes(),
            ))
        };
        let mut host = String::from("eval(inflateSync(atob(x)));\n");
        for seed in ["a", "b", "c", "d"] {
            host += &format!("var {seed} = '{}';\n", bomb(seed));
        }
        host += &format!(
            "var x = '{}';\n",
            STANDARD.encode(zlib_compress(SAMPLE_STAGE.as_bytes()))
        );
        let found = run(&host);
        assert_eq!(found.len(), 1);
        assert_eq!(found[0].text, SAMPLE_STAGE);
    }
}
