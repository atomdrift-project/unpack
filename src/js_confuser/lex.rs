//! A JavaScript tokenizer just precise enough to reduce js-confuser output:
//! identifiers, numbers, string, template and regex literals, punctuators,
//! and the bracket each opening bracket closes. It is linear in the source,
//! and it gives up (returns `None`) on input that cannot be JavaScript: an
//! unterminated literal or comment, or unbalanced brackets. That makes a
//! truncated or corrupted file cheap to reject.

/// What a token is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Kind {
    Ident,
    Number,
    /// A quoted string, or a template literal without substitutions.
    Str,
    /// A piece of a template literal that has substitutions.
    Template,
    Regex,
    Punct,
}

/// A token's kind and its byte span in the source.
#[derive(Clone, Copy, Debug)]
pub(super) struct Token {
    pub(super) kind: Kind,
    pub(super) start: u32,
    pub(super) end: u32,
}

/// A tokenized source and its bracket pairs.
pub(super) struct Lexed<'a> {
    pub(super) source: &'a str,
    pub(super) tokens: Vec<Token>,
    /// For each `(`, `[` or `{` token the index of its closer, and back.
    /// [`NONE`] for every other token.
    pub(super) pair: Vec<u32>,
}

pub(super) const NONE: u32 = u32::MAX;

impl<'a> Lexed<'a> {
    pub(super) fn text(&self, index: usize) -> &'a str {
        self.tokens
            .get(index)
            .and_then(|t| self.source.get(t.start as usize..t.end as usize))
            .unwrap_or("")
    }

    pub(super) fn kind(&self, index: usize) -> Option<Kind> {
        self.tokens.get(index).map(|t| t.kind)
    }

    /// Whether token `index` is the punctuator `p`.
    pub(super) fn is(&self, index: usize, p: &str) -> bool {
        self.kind(index) == Some(Kind::Punct) && self.text(index) == p
    }

    /// Whether token `index` is the identifier or keyword `word`.
    pub(super) fn is_word(&self, index: usize, word: &str) -> bool {
        self.kind(index) == Some(Kind::Ident) && self.text(index) == word
    }

    /// The bracket matching the one at `index`.
    pub(super) fn partner(&self, index: usize) -> Option<usize> {
        match self.pair.get(index) {
            Some(&p) if p != NONE => Some(p as usize),
            _ => None,
        }
    }

    /// The value of a string token: its body with escapes decoded.
    pub(super) fn string(&self, index: usize) -> Option<String> {
        let token = self.tokens.get(index)?;
        if token.kind != Kind::Str {
            return None;
        }
        let body = self
            .source
            .get(token.start as usize + 1..(token.end as usize).checked_sub(1)?)?;
        Some(crate::script::decode_escapes(body))
    }
}

const PUNCTUATORS: [&str; 52] = [
    ">>>=", "...", "===", "!==", "**=", "<<=", ">>=", ">>>", "&&=", "||=", "??=", "=>", "==", "!=",
    "<=", ">=", "&&", "||", "??", "?.", "++", "--", "+=", "-=", "*=", "/=", "%=", "&=", "|=", "^=",
    "<<", ">>", "**", "{", "}", "(", ")", "[", "]", ";", ",", "<", ">", "+", "-", "*", "/", "%",
    "&", "|", "^", "!",
];
const SINGLE: &[u8] = b"~?:=.@#";

/// Bytes scanned for regular expressions that turn out to be divisions, as a
/// multiple of the source. Real sources scan a fraction of one source length;
/// an unclosed class (`/[/[/[…`) would rescan the rest at every `/`.
const REGEX_RESCANS: usize = 8;

/// Words after which a `/` starts a regular expression, not a division.
const BEFORE_REGEX: [&str; 14] = [
    "return",
    "typeof",
    "case",
    "do",
    "else",
    "in",
    "of",
    "new",
    "delete",
    "void",
    "throw",
    "instanceof",
    "yield",
    "await",
];

/// Whether a token can end an operand, so that a `[`, `+` or `(` after it
/// continues an expression rather than starting one. A `}` may close a block
/// or an object literal; it counts as not ending one, the reading that keeps
/// callers sound.
pub(super) fn ends_operand(kind: Kind, text: &str) -> bool {
    match kind {
        Kind::Ident => !BEFORE_REGEX.contains(&text),
        Kind::Punct => matches!(text, ")" | "]" | "++" | "--"),
        Kind::Template => text.ends_with('`'),
        Kind::Number | Kind::Str | Kind::Regex => true,
    }
}

fn ident_byte(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_' || b == b'$' || b >= 0x80
}

/// Tokenize `source`, keeping at most `max_tokens` tokens.
pub(super) fn lex(source: &str, max_tokens: usize) -> Option<Lexed<'_>> {
    u32::try_from(source.len()).ok()?;
    let bytes = source.as_bytes();
    let mut tokens: Vec<Token> = Vec::with_capacity((source.len() / 4).min(max_tokens));
    // Open brackets; `None` marks the `${` of a template substitution.
    let mut stack: Vec<Option<usize>> = Vec::new();
    let mut pair: Vec<u32> = Vec::with_capacity(tokens.capacity());
    let mut i = 0usize;
    let mut rescans = source.len().saturating_mul(REGEX_RESCANS);
    let push = |tokens: &mut Vec<Token>, pair: &mut Vec<u32>, kind, start: usize, end: usize| {
        tokens.push(Token {
            kind,
            start: u32::try_from(start).unwrap_or(u32::MAX),
            end: u32::try_from(end).unwrap_or(u32::MAX),
        });
        pair.push(NONE);
    };
    while let Some(&c) = bytes.get(i) {
        if tokens.len() >= max_tokens {
            return None;
        }
        let start = i;
        match c {
            b' ' | b'\t' | b'\n' | b'\r' | 0x0b | 0x0c => i += 1,
            b'/' if bytes.get(i + 1) == Some(&b'/') => {
                i = memchr::memchr(b'\n', bytes.get(i..)?).map_or(bytes.len(), |n| i + n);
            }
            b'/' if bytes.get(i + 1) == Some(&b'*') => {
                i = i + 2 + memchr::memmem::find(bytes.get(i + 2..)?, b"*/")? + 2;
            }
            b'"' | b'\'' => {
                i = string_end(bytes, i, c).ok()?;
                push(&mut tokens, &mut pair, Kind::Str, start, i);
            }
            b'`' => {
                let (end, open) = template_end(bytes, i + 1)?;
                i = end;
                if open {
                    stack.push(None);
                    push(&mut tokens, &mut pair, Kind::Template, start, i);
                } else {
                    push(&mut tokens, &mut pair, Kind::Str, start, i);
                }
            }
            b'}' if matches!(stack.last(), Some(None)) => {
                stack.pop();
                let (end, open) = template_end(bytes, i + 1)?;
                i = end;
                if open {
                    stack.push(None);
                }
                push(&mut tokens, &mut pair, Kind::Template, start, i);
            }
            b'0'..=b'9' => {
                i = number_end(bytes, i);
                push(&mut tokens, &mut pair, Kind::Number, start, i);
            }
            b'.' if bytes.get(i + 1).is_some_and(u8::is_ascii_digit) => {
                i = number_end(bytes, i);
                push(&mut tokens, &mut pair, Kind::Number, start, i);
            }
            b'/' if regex_allowed(source, &tokens) => match regex_end(bytes, i) {
                Ok(end) => {
                    i = end;
                    push(&mut tokens, &mut pair, Kind::Regex, start, i);
                }
                Err(stop) => {
                    let Some(left) = rescans.checked_sub(stop - i) else {
                        tracing::debug!(at = i, "tokenizer abandoned: unclosed regex literals");
                        return None;
                    };
                    rescans = left;
                    i += 1;
                    push(&mut tokens, &mut pair, Kind::Punct, start, i);
                }
            },
            c if ident_byte(c) || c == b'\\' => {
                i += 1;
                while bytes.get(i).is_some_and(|&b| ident_byte(b) || b == b'\\') {
                    i += 1;
                }
                // Never split a UTF-8 sequence.
                while !source.is_char_boundary(i) {
                    i += 1;
                }
                push(&mut tokens, &mut pair, Kind::Ident, start, i);
            }
            _ => {
                let rest = bytes.get(i..)?;
                // The first-byte test spares a `memcmp` per spelling that
                // cannot match, which otherwise dominates lexing.
                let len = PUNCTUATORS
                    .iter()
                    .find(|p| p.as_bytes().first() == Some(&c) && rest.starts_with(p.as_bytes()))
                    .map(|p| p.len())
                    .or_else(|| SINGLE.contains(&c).then_some(1))?;
                i += len;
                let index = tokens.len();
                push(&mut tokens, &mut pair, Kind::Punct, start, i);
                match c {
                    b'(' | b'[' | b'{' => stack.push(Some(index)),
                    b')' | b']' | b'}' => {
                        let open = stack.pop()??;
                        let want = match c {
                            b')' => b'(',
                            b']' => b'[',
                            _ => b'{',
                        };
                        let opener = tokens.get(open)?;
                        if bytes.get(opener.start as usize) != Some(&want) {
                            return None;
                        }
                        *pair.get_mut(open)? = u32::try_from(index).ok()?;
                        *pair.get_mut(index)? = u32::try_from(open).ok()?;
                    }
                    _ => {}
                }
            }
        }
    }
    if !stack.is_empty() {
        return None;
    }
    Some(Lexed {
        source,
        tokens,
        pair,
    })
}

/// The end of the quoted string starting at `start`, or `Err` with where the
/// scan stopped if a raw line break or the end of the source comes first.
pub(super) fn string_end(bytes: &[u8], start: usize, quote: u8) -> Result<usize, usize> {
    let mut j = start + 1;
    while let Some(n) = bytes
        .get(j..)
        .and_then(|rest| memchr::memchr3(quote, b'\\', b'\n', rest))
    {
        j += n;
        match bytes.get(j) {
            Some(b'\\') => j += 2,
            Some(b'\n') => return Err(j),
            _ => return Ok(j + 1),
        }
    }
    Err(bytes.len())
}

/// From inside a template literal: the end of this piece and whether it ends
/// at a `${` substitution rather than the closing backtick.
fn template_end(bytes: &[u8], mut j: usize) -> Option<(usize, bool)> {
    loop {
        let n = memchr::memchr3(b'`', b'\\', b'$', bytes.get(j..)?)?;
        j += n;
        match bytes.get(j)? {
            b'\\' => j += 2,
            b'`' => return Some((j + 1, false)),
            _ if bytes.get(j + 1) == Some(&b'{') => return Some((j + 2, true)),
            _ => j += 1,
        }
    }
}

fn number_end(bytes: &[u8], mut j: usize) -> usize {
    let hex = bytes.get(j) == Some(&b'0') && matches!(bytes.get(j + 1), Some(b'x' | b'X'));
    while let Some(&b) = bytes.get(j) {
        let exponent_sign = !hex
            && matches!(b, b'+' | b'-')
            && matches!(bytes.get(j.wrapping_sub(1)), Some(b'e' | b'E'));
        if b.is_ascii_alphanumeric() || b == b'_' || b == b'.' || exponent_sign {
            j += 1;
        } else {
            break;
        }
    }
    j
}

fn regex_allowed(source: &str, tokens: &[Token]) -> bool {
    let Some(last) = tokens.last() else {
        return true;
    };
    let text = source
        .get(last.start as usize..last.end as usize)
        .unwrap_or("");
    match last.kind {
        Kind::Ident => BEFORE_REGEX.contains(&text),
        Kind::Punct => !matches!(text, ")" | "]" | "}" | "++" | "--"),
        Kind::Template => !text.ends_with('`'),
        _ => false,
    }
}

/// The end of the regular expression literal at `start`, or `Err` with where
/// the scan stopped if a line break or the end of the source comes first
/// (then the `/` was a division after all).
fn regex_end(bytes: &[u8], start: usize) -> Result<usize, usize> {
    let mut j = start + 1;
    let mut class = false;
    loop {
        match *bytes.get(j).ok_or(bytes.len())? {
            b'\\' => j += 1,
            b'\n' | b'\r' => return Err(j),
            b'[' => class = true,
            b']' => class = false,
            b'/' if !class => break,
            _ => {}
        }
        j += 1;
    }
    j += 1;
    while bytes.get(j).is_some_and(|&b| ident_byte(b)) {
        j += 1;
    }
    Ok(j)
}
