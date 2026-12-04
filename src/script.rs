//! Shared support for the script reconstructors: parsing a source the
//! caller has no syntax tree for, and decoding string-literal escapes.

use std::cell::Cell;
use std::ops::ControlFlow;

use tree_sitter::{Language, ParseOptions, ParseState, Parser, Tree};

/// Largest source any reconstructor parses itself.
pub(crate) const MAX_SOURCE: usize = 4 * 1024 * 1024;

/// Parse progress polls (one per 100 parser operations) allowed: a base
/// plus one per four input bytes, filefacts' calibration. Real sources use
/// a small fraction of it. Error recovery is deliberately not capped: junk
/// prepended to a script would otherwise hide it from every reconstructor,
/// and recovery over junk measured linear.
const POLL_BASE: u64 = 20_000;
const BYTES_PER_POLL: u64 = 4;
/// Bytes handed to the lexer per read, so the bytes fetched measure how far
/// it travels, re-scans included. Chunking does not change the tree.
const LEXER_CHUNK: usize = 64;
/// Lexer bytes fetched allowed: a base plus a multiple of the input. It
/// stops external scanners that re-read a line on every token, which the
/// poll budget does not see: tree-sitter-python rescans the rest of an
/// indented `#` comment run on each of its lines, so 800 KB of them ran for
/// minutes.
const FETCH_BASE: u64 = 64 << 20;
const FETCH_FACTOR: u64 = 16;

/// A syntax tree for `source`, or `None` when it is too large or the parse
/// overruns its work budget; either way the work is linear in the input.
fn parse(source: &str, language: &Language) -> Option<Tree> {
    if source.len() > MAX_SOURCE {
        return None;
    }
    let mut parser = Parser::new();
    parser.set_language(language).ok()?;
    let len = u64::try_from(source.len()).ok()?;
    let poll_budget = POLL_BASE + len / BYTES_PER_POLL;
    let fetch_budget = FETCH_BASE + len * FETCH_FACTOR;
    let fetched = Cell::new(0u64);
    let mut read = |offset: usize, _| {
        // Whole characters only: the lexer decodes each chunk on its own.
        let end = (offset.saturating_add(LEXER_CHUNK)..source.len())
            .find(|&end| source.is_char_boundary(end))
            .unwrap_or(source.len());
        let chunk = source.as_bytes().get(offset..end).unwrap_or_default();
        fetched.set(fetched.get().saturating_add(chunk.len() as u64));
        // Past the budget the lexer sees end of input and the next poll
        // abandons the parse.
        if fetched.get() > fetch_budget {
            &[][..]
        } else {
            chunk
        }
    };
    let mut polls = 0u64;
    let mut progress = |_: &ParseState| {
        polls += 1;
        if polls > poll_budget || fetched.get() > fetch_budget {
            ControlFlow::Break(())
        } else {
            ControlFlow::Continue(())
        }
    };
    let options = ParseOptions::new().progress_callback(&mut progress);
    let tree = parser.parse_with_options(&mut read, None, Some(options));
    // A parse that finished between hitting the fetch budget and the next
    // poll built its tree on a false end of input.
    let tree = tree.filter(|_| fetched.get() <= fetch_budget);
    if tree.is_none() {
        tracing::debug!(bytes = source.len(), "syntax tree parse abandoned");
    }
    tree
}

/// A JavaScript syntax tree for `source`, at most [`MAX_SOURCE`] bytes.
pub(crate) fn javascript(source: &str) -> Option<Tree> {
    parse(source, &tree_sitter_javascript::LANGUAGE.into())
}

/// A Lua syntax tree for `source`, at most [`MAX_SOURCE`] bytes.
pub(crate) fn lua(source: &str) -> Option<Tree> {
    parse(source, &tree_sitter_lua::LANGUAGE.into())
}

/// A Python syntax tree for `source`, at most [`MAX_SOURCE`] bytes.
pub(crate) fn python(source: &str) -> Option<Tree> {
    parse(source, &tree_sitter_python::LANGUAGE.into())
}

/// Decode the escape sequences a parsed JavaScript or Python string body
/// carries, to the text the program uses. An unrecognized escape keeps its
/// backslash, and a doubled backslash stays one literal backslash.
///
/// This mirrors filefacts' `decode_source_escapes_for_type` for every
/// language but Lua, so a value recovered here equals the literal filefacts
/// reports; change both together.
pub(crate) fn decode_escapes(s: &str) -> String {
    if !s.contains('\\') {
        return s.to_string();
    }
    let mut out = String::with_capacity(s.len());
    let mut chars = s.chars().peekable();
    while let Some(c) = chars.next() {
        if c != '\\' {
            out.push(c);
            continue;
        }
        let Some(esc) = chars.next() else {
            out.push('\\');
            break;
        };
        match esc {
            'n' => out.push('\n'),
            'r' => out.push('\r'),
            't' => out.push('\t'),
            '0' => out.push('\0'),
            'a' => out.push('\u{7}'),
            'b' => out.push('\u{8}'),
            'f' => out.push('\u{c}'),
            'v' => out.push('\u{b}'),
            '\\' | '\'' | '"' | '`' | '/' | '$' => out.push(esc),
            // A line continuation: neither character is part of the value.
            '\n' => {}
            'x' => match take_hex(&mut chars, 2).and_then(char::from_u32) {
                Some(decoded) => out.push(decoded),
                None => out.push_str("\\x"),
            },
            'u' => {
                let mut probe = chars.clone();
                match unicode_escape(&mut probe) {
                    Some(decoded) => {
                        chars = probe;
                        out.push(decoded);
                    }
                    None => out.push_str("\\u"),
                }
            }
            other => {
                out.push('\\');
                out.push(other);
            }
        }
    }
    out
}

type Chars<'a> = std::iter::Peekable<std::str::Chars<'a>>;

/// Exactly `n` hex digits, consumed only when all are present.
fn take_hex(chars: &mut Chars<'_>, n: usize) -> Option<u32> {
    let mut lookahead = chars.clone();
    let mut value = 0;
    for _ in 0..n {
        value = value * 16 + lookahead.next()?.to_digit(16)?;
    }
    *chars = lookahead;
    Some(value)
}

/// The body of a `\u` escape: `\uNNNN`, `\u{…}`, or a surrogate pair
/// written as two consecutive `\uNNNN` escapes.
fn unicode_escape(chars: &mut Chars<'_>) -> Option<char> {
    if chars.next_if_eq(&'{').is_some() {
        let mut value = 0;
        for (digits, d) in chars.by_ref().enumerate() {
            if d == '}' {
                return (digits > 0).then_some(value).and_then(char::from_u32);
            }
            if digits == 6 {
                return None;
            }
            value = value * 16 + d.to_digit(16)?;
        }
        return None;
    }
    let first = take_hex(chars, 4)?;
    if let Some(decoded) = char::from_u32(first) {
        return Some(decoded);
    }
    if !(0xD800..=0xDBFF).contains(&first) {
        return None;
    }
    let mut lookahead = chars.clone();
    if lookahead.next() != Some('\\') || lookahead.next() != Some('u') {
        return None;
    }
    let low = take_hex(&mut lookahead, 4)?;
    if !(0xDC00..=0xDFFF).contains(&low) {
        return None;
    }
    let decoded = char::from_u32(0x10000 + ((first - 0xD800) << 10) + (low - 0xDC00))?;
    *chars = lookahead;
    Some(decoded)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn escapes_decode_like_filefacts() {
        assert_eq!(
            decode_escapes(r"powershell\x20-c\x20\x22irm\x22"),
            "powershell -c \"irm\""
        );
        assert_eq!(decode_escapes(r"\u0041\u{1F600}\ud83d\ude00"), "A😀😀");
        assert_eq!(decode_escapes(r"C:\\x41\d"), r"C:\x41\d");
        assert_eq!(decode_escapes(r"\u12"), r"\u12");
        assert_eq!(decode_escapes("a\\\nb"), "ab");
    }

    #[test]
    fn parsers_build_trees_within_bounds() {
        assert!(javascript("var a = 1;").is_some_and(|t| !t.root_node().has_error()));
        assert!(python("a = 1\n").is_some_and(|t| !t.root_node().has_error()));
        assert!(javascript(&" ".repeat(MAX_SOURCE + 1)).is_none());
    }

    #[test]
    fn parses_stay_within_their_work_budget() {
        // The Python scanner rescans an indented comment run on each of its
        // lines; without the fetch budget this runs for minutes.
        let comments = format!("def f():\n{}    pass\n", "    # c\n".repeat(40_000));
        assert!(python(&comments).is_none());
        // Junk before a script costs error recovery, not the parse.
        let junk = format!("{}var a = 1;", "#@!%^&*~".repeat(1024));
        assert!(javascript(&junk).is_some());
        // Chunks end on character boundaries.
        let wide = format!("var s = '{}';", "é漢😀".repeat(1000));
        assert!(javascript(&wide).is_some_and(|t| !t.root_node().has_error()));
    }
}
