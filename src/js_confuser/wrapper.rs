//! The bodies of `Function("…")` and `new Function("a", "…")` calls whose
//! arguments are all string literals (or `+` joins of them).
//!
//! Building a function from a constant string is how js-confuser (and
//! others) hide a whole program inside one literal: the outer file is a single
//! call, so every literal, identifier and call of the real program is escaped
//! text the analyzer never sees as code. The body is the program; reporting
//! it as a layer makes it code again. Only constant arguments qualify: a body
//! built from variables is not recovered.
use super::lex::string_end;
use memchr::memmem;

/// Smallest body worth reporting; `Function("return this")` is not hiding
/// anything.
const MIN_BODY: usize = 256;
/// Most bodies reported from one source.
const MAX_BODIES: usize = 16;
/// Most literal arguments (parameter names and body pieces) read per call.
const MAX_PIECES: usize = 4096;

/// A constant function body and the byte offset of its `Function` keyword.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FunctionBody {
    /// Where the `Function` identifier starts.
    pub offset: usize,
    /// The body with its escapes decoded.
    pub text: String,
}

/// Every constant `Function` body in `source`, in source order. Scanning
/// resumes after each parsed call, so the work is linear in the source.
pub fn function_bodies(source: &str) -> Vec<FunctionBody> {
    let bytes = source.as_bytes();
    let mut out = Vec::new();
    let finder = memmem::Finder::new(b"Function(");
    let mut from = 0;
    while out.len() < MAX_BODIES {
        let Some(hit) = bytes.get(from..).and_then(|rest| finder.find(rest)) else {
            break;
        };
        let at = from + hit;
        let before = at.checked_sub(1).and_then(|i| bytes.get(i)).copied();
        if before.is_some_and(|b| b.is_ascii_alphanumeric() || b == b'_' || b == b'$') {
            from = at + 1;
            continue;
        }
        match arguments(bytes, at + "Function(".len()) {
            Some((pieces, end)) => {
                if let Some(text) = pieces.last()
                    && text.len() >= MIN_BODY
                {
                    out.push(FunctionBody {
                        offset: at,
                        text: text.clone(),
                    });
                }
                from = end;
            }
            None => from = at + 1,
        }
    }
    out
}

fn skip_space(bytes: &[u8], mut i: usize) -> usize {
    while bytes.get(i).is_some_and(u8::is_ascii_whitespace) {
        i += 1;
    }
    i
}

/// The decoded literal arguments starting at `i`, and the index after the
/// closing parenthesis; `None` unless every argument is constant.
fn arguments(bytes: &[u8], mut i: usize) -> Option<(Vec<String>, usize)> {
    let mut args = Vec::new();
    i = skip_space(bytes, i);
    if bytes.get(i) == Some(&b')') {
        return None;
    }
    loop {
        let mut value = String::new();
        loop {
            i = skip_space(bytes, i);
            let quote = *bytes.get(i)?;
            if !matches!(quote, b'"' | b'\'') {
                return None;
            }
            let end = string_end(bytes, i, quote).ok()?;
            let body = std::str::from_utf8(bytes.get(i + 1..end - 1)?).ok()?;
            value.push_str(&crate::script::decode_escapes(body));
            i = skip_space(bytes, end);
            if bytes.get(i) == Some(&b'+') {
                i += 1;
                continue;
            }
            break;
        }
        args.push(value);
        if args.len() > MAX_PIECES {
            return None;
        }
        match bytes.get(i)? {
            b',' => i += 1,
            b')' => return Some((args, i + 1)),
            _ => return None,
        }
    }
}
