//! Reduce Dean Edwards' Packer (decimal, base 36 and base 62) and constant
//! string-array reads by literal substitution. No JavaScript is executed: the
//! decoder body must match a published Packer function exactly, up to
//! parameter names and optional braces, and every input must be a literal.
use regex::Regex;
use std::{collections::HashMap, sync::LazyLock};
use tree_sitter::{Node, Tree};

const SIMPLE: &str = r#"function unpack(p,a,c,k,e,d){while(c--){if(k[c]){p=p.replace(new RegExp('\\b'+c+'\\b','g'),k[c])}}return p}"#;
const MAX_SOURCE: usize = 4 * 1024 * 1024;
const MAX_TOTAL: usize = 16 * 1024 * 1024;
const MAX_NODES: usize = 2_000_000;
const MAX_TABLE: usize = 16_384;
const CANONICAL: &str = r#"function unpack(p,a,c,k,e,d){e=function(c){return c};if(!''.replace(/^/,String)){while(c--){d[c]=k[c]||c}k=[function(e){return d[e]}];e=function(){return'\\w+'};c=1};while(c--){if(k[c]){p=p.replace(new RegExp('\\b'+e(c)+'\\b','g'),k[c])}}return p}"#;
static SCRIPT_ELEMENT: LazyLock<Option<Regex>> =
    LazyLock::new(|| Regex::new(r"(?is)<script\b[^>]*>(.*?)</script").ok());
static WORD: LazyLock<Option<Regex>> = LazyLock::new(|| Regex::new(r"(?-u:\b\w+\b)").ok());
/// How a decoder body spells the dictionary index `c` in the payload.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Digits {
    /// `c`, in decimal.
    Decimal,
    /// `c.toString(36)`, whatever the radix argument says.
    Base36,
    /// Radix `a`: `0-9a-z`, then `String.fromCharCode(c+29)` from `A`.
    Base62,
}
/// One published decoder body.
struct Decoder {
    body: String,
    digits: Digits,
    /// It substitutes every word in one pass through a function. Otherwise
    /// it runs one `replace` per word, last to first, so a word a
    /// replacement inserts is replaced in turn.
    one_pass: bool,
}
/// The spelling function the radix decoders open with.
const BASE36: &str = "e=function(c){return c.toString(36)};";
const BASE62: &str = "e=function(c){return(c<a?'':e(parseInt(c/a)))+((c=c%a)>35?String.fromCharCode(c+29):c.toString(36))};";
/// What follows it: the one-pass table when `replace` accepts a function,
/// then the substitution loop.
const TABLE: &str = r"if(!''.replace(/^/,String)){while(c--){d[e(c)]=k[c]||e(c)}k=[function(e){return d[e]}];e=function(){return'\\w+'};c=1};";
const LOOP: &str =
    r"while(c--){if(k[c]){p=p.replace(new RegExp('\\b'+e(c)+'\\b','g'),k[c])}}return p";
/// Every published decoder body, normalized once.
static DECODERS: LazyLock<Option<Vec<Decoder>>> = LazyLock::new(|| {
    let decoder = |source: &str, digits, one_pass| {
        let tree = parse(source)?;
        let body = decoder_body(*children(tree.root_node()).first()?, source)?;
        Some(Decoder {
            body,
            digits,
            one_pass,
        })
    };
    let radix =
        |spell: &str, table: &str| format!("function unpack(p,a,c,k,e,d){{{spell}{table}{LOOP}}}");
    Some(vec![
        decoder(CANONICAL, Digits::Decimal, true)?,
        decoder(SIMPLE, Digits::Decimal, false)?,
        decoder(&radix(BASE36, TABLE), Digits::Base36, true)?,
        decoder(&radix(BASE36, ""), Digits::Base36, false)?,
        decoder(&radix(BASE62, TABLE), Digits::Base62, true)?,
        decoder(&radix(BASE62, ""), Digits::Base62, false)?,
    ])
});
/// The word a payload uses for dictionary entry `index`.
fn spell(mut index: usize, digits: Digits, radix: usize) -> Option<String> {
    let radix = match digits {
        Digits::Decimal => return Some(index.to_string()),
        Digits::Base36 => 36,
        Digits::Base62 => radix,
    };
    let mut word = Vec::new();
    loop {
        let digit = u8::try_from(index % radix).ok()?;
        word.push(match digit {
            0..=9 => b'0' + digit,
            10..=35 => b'a' + digit - 10,
            _ => digit.checked_add(29)?,
        });
        index /= radix;
        if index == 0 {
            break;
        }
    }
    word.reverse();
    String::from_utf8(word).ok()
}

/// An error-free JavaScript syntax tree for `source`.
fn parse(source: &str) -> Option<Tree> {
    if source.len() > MAX_SOURCE {
        return None;
    }
    crate::script::javascript(source).filter(|tree| !tree.root_node().has_error())
}
fn text<'a>(node: Node<'_>, source: &'a str) -> Option<&'a str> {
    source.get(node.byte_range())
}
fn children(node: Node<'_>) -> Vec<Node<'_>> {
    let mut cursor = node.walk();
    node.named_children(&mut cursor)
        .filter(|n| n.kind() != "comment")
        .collect()
}
/// Every named node under `root` but comments, each with the index of its
/// parent (the root's is its own). `Node::parent` searches down from the
/// root, so calling it for each of many uses takes quadratic time.
fn nodes(root: Node<'_>) -> Option<Vec<(Node<'_>, usize)>> {
    let mut pending = vec![(root, 0)];
    let mut result = Vec::new();
    while let Some((node, parent)) = pending.pop() {
        if result.len() >= MAX_NODES {
            return None;
        }
        let index = result.len();
        pending.extend(children(node).into_iter().map(|child| (child, index)));
        result.push((node, parent));
    }
    Some(result)
}
fn literal(node: Node<'_>, source: &str) -> Option<String> {
    if node.kind() != "string" {
        return None;
    }
    let raw = text(node, source)?;
    Some(crate::script::decode_escapes(
        raw.get(1..raw.len().checked_sub(1)?)?,
    ))
}
fn integer(node: Node<'_>, source: &str) -> Option<usize> {
    if node.kind() != "number" {
        return None;
    }
    let raw = text(node, source)?;
    if let Some(hex) = raw.strip_prefix("0x").or_else(|| raw.strip_prefix("0X")) {
        // `from_str_radix` would also accept a sign JavaScript does not.
        hex.bytes()
            .all(|b| b.is_ascii_hexdigit())
            .then(|| usize::from_str_radix(hex, 16).ok())
            .flatten()
    } else {
        canonical_index(raw)
    }
}
/// A decimal integer spelled as JavaScript prints it: no sign, and no
/// leading zero, which would make `010` octal in a literal and keep a
/// `\b007\b` word from matching the Packer's `\b7\b`.
fn canonical_index(raw: &str) -> Option<usize> {
    if raw.is_empty()
        || !raw.bytes().all(|b| b.is_ascii_digit())
        || (raw.len() > 1 && raw.starts_with('0'))
    {
        return None;
    }
    raw.parse().ok()
}
fn member<'a>(node: Node<'a>, source: &str) -> Option<(Node<'a>, String)> {
    let object = node.child_by_field_name("object")?;
    let property = if node.kind() == "member_expression" {
        text(node.child_by_field_name("property")?, source)?.to_owned()
    } else if node.kind() == "subscript_expression" {
        literal(node.child_by_field_name("index")?, source)?
    } else {
        return None;
    };
    Some((object, property))
}

/// Whether `parent` writes or deletes its child element `target`:
/// assignments, updates, `delete`, `for (t[0] of ...)` heads, and
/// destructuring targets (`[t[0]] = ...`, `({a: t[0]} = ...)`).
fn written(parent: Node<'_>, target: Node<'_>, source: &str) -> bool {
    let is = |n: Option<Node<'_>>| n.is_some_and(|n| n.id() == target.id());
    match parent.kind() {
        "assignment_expression" | "augmented_assignment_expression" | "for_in_statement" => {
            is(parent.child_by_field_name("left"))
        }
        "update_expression" => is(parent.child_by_field_name("argument")),
        "unary_expression" => {
            parent
                .child_by_field_name("operator")
                .and_then(|n| text(n, source))
                == Some("delete")
        }
        "array_pattern" | "rest_pattern" => true,
        "pair_pattern" => is(parent.child_by_field_name("value")),
        "assignment_pattern" | "object_assignment_pattern" => {
            is(parent.child_by_field_name("left"))
        }
        _ => false,
    }
}
/// Constant string-array reads are reduced only when every use is a fixed,
/// read-only subscript. Passing the array, writes and shadowing all reject it.
#[must_use]
pub fn constant_tables(source: &str) -> Option<String> {
    reduce_tables(source, &parse(source)?)
}
/// [`constant_tables`] over `tree`, the error-free parse of `source`.
fn reduce_tables(source: &str, tree: &Tree) -> Option<String> {
    let all = nodes(tree.root_node())?;
    let mut edits = Vec::<(usize, usize, String)>::new();
    let mut fuel = 8_000_000usize;
    // Bytes the kept edits insert. One long string can be read many times.
    let mut inserted = 0usize;
    for declaration in children(tree.root_node()) {
        if !matches!(
            declaration.kind(),
            "variable_declaration" | "lexical_declaration"
        ) {
            continue;
        }
        for binding in children(declaration) {
            if binding.kind() != "variable_declarator" {
                continue;
            }
            let Some(name) = binding.child_by_field_name("name") else {
                continue;
            };
            let Some(value) = binding.child_by_field_name("value") else {
                continue;
            };
            if name.kind() != "identifier" || value.kind() != "array" {
                continue;
            }
            let items = children(value);
            if items.is_empty() || items.len() > MAX_TABLE {
                continue;
            }
            let Some(strings) = items
                .into_iter()
                .map(|n| literal(n, source))
                .collect::<Option<Vec<_>>>()
            else {
                continue;
            };
            let name_text = text(name, source)?;
            let mut uses = Vec::new();
            let mut valid = true;
            let mut added = 0usize;
            for &(node, parent) in &all {
                fuel = fuel.checked_sub(1)?;
                // Shorthand properties read or write the array by name too.
                if !matches!(
                    node.kind(),
                    "identifier"
                        | "shorthand_property_identifier"
                        | "shorthand_property_identifier_pattern"
                ) || text(node, source) != Some(name_text)
                    || node.id() == name.id()
                {
                    continue;
                }
                let Some(&(parent, grandparent)) = all.get(parent) else {
                    valid = false;
                    break;
                };
                if parent.kind() != "subscript_expression"
                    || parent
                        .child_by_field_name("object")
                        .is_none_or(|n| n.id() != node.id())
                {
                    valid = false;
                    break;
                }
                if all
                    .get(grandparent)
                    .is_some_and(|&(p, _)| written(p, parent, source))
                {
                    valid = false;
                    break;
                }
                let Some(index) = parent
                    .child_by_field_name("index")
                    .and_then(|n| integer(n, source))
                else {
                    valid = false;
                    break;
                };
                let Some(item) = strings.get(index) else {
                    valid = false;
                    break;
                };
                // Quoted text is never shorter. Past the limit nothing more is
                // stored, but a later use can still rule the table out.
                added = added.saturating_add(item.len());
                if inserted.saturating_add(added) <= MAX_SOURCE {
                    uses.push((
                        parent.start_byte(),
                        parent.end_byte(),
                        serde_json::to_string(item).ok()?,
                    ));
                }
            }
            if valid {
                inserted = inserted.saturating_add(added);
                if inserted > MAX_SOURCE {
                    return None;
                }
                edits.extend(uses);
            }
        }
    }
    if edits.is_empty() {
        return None;
    }
    edits.sort_by_key(|e| e.0);
    edits.dedup_by_key(|e| (e.0, e.1));
    let mut result = String::new();
    let mut at = 0;
    for (start, end, value) in edits {
        if start < at
            || result
                .len()
                .checked_add(start - at)?
                .checked_add(value.len())?
                > MAX_SOURCE
        {
            return None;
        }
        result.push_str(source.get(at..start)?);
        result.push_str(&value);
        at = end;
    }
    result.push_str(source.get(at..)?);
    (result.len() <= MAX_SOURCE).then_some(result)
}

// Compare the complete decoder body, preserving operators, control flow and
// literals. Only parameter names, optional semicolons, the braces around a
// single statement and member spelling vary.
fn normalize(
    node: Node<'_>,
    source: &str,
    names: &HashMap<String, String>,
    depth: usize,
) -> Option<String> {
    // Far longer than either decoder's form: a large function stops early
    // instead of being rendered whole for every candidate call.
    const MAX_FORM: usize = 4096;
    if depth > 128 {
        return None;
    }
    if let Some((object, property)) = member(node, source) {
        return Some(format!(
            "member({},{})",
            normalize(object, source, names, depth + 1)?,
            property
        ));
    }
    if let Some(value) = literal(node, source) {
        return Some(format!("str{}", serde_json::to_string(&value).ok()?));
    }
    if node.kind() == "statement_block" {
        let statements = children(node);
        let mut statements = statements.iter().filter(|n| n.kind() != "empty_statement");
        if let (Some(&only), None) = (statements.next(), statements.next()) {
            return normalize(only, source, names, depth + 1);
        }
    }
    if node.child_count() == 0 {
        let raw = text(node, source)?;
        return Some(names.get(raw).cloned().unwrap_or_else(|| raw.to_owned()));
    }
    let mut out = format!("{}(", node.kind());
    let mut cursor = node.walk();
    for child in node.children(&mut cursor) {
        if matches!(child.kind(), ";" | "comment" | "empty_statement") {
            continue;
        }
        out.push_str(&normalize(child, source, names, depth + 1)?);
        out.push('|');
        if out.len() > MAX_FORM {
            return None;
        }
    }
    out.push(')');
    Some(out)
}
fn decoder_body(function: Node<'_>, source: &str) -> Option<String> {
    if !matches!(
        function.kind(),
        "function_expression" | "function_declaration"
    ) {
        return None;
    }
    let parameters = children(function.child_by_field_name("parameters")?);
    if parameters.len() != 6 || parameters.iter().any(|n| n.kind() != "identifier") {
        return None;
    }
    let mut names = HashMap::new();
    for (node, canonical) in parameters.into_iter().zip(["p", "a", "c", "k", "e", "d"]) {
        names.insert(text(node, source)?.to_owned(), canonical.to_owned());
    }
    if names.len() != 6 {
        return None;
    }
    normalize(function.child_by_field_name("body")?, source, &names, 0)
}
/// One Packer layer of `source`, parsed into `tree`.
fn unpack_once(source: &str, tree: &Tree) -> Option<String> {
    let decoders = DECODERS.as_ref()?;
    for (call, _) in nodes(tree.root_node())? {
        if call.kind() != "call_expression"
            || call
                .child_by_field_name("function")
                .and_then(|n| text(n, source))
                != Some("eval")
        {
            continue;
        }
        // A malformed lookalike is skipped, not allowed to hide a later call.
        let Some(args) = call.child_by_field_name("arguments").map(children) else {
            continue;
        };
        let &[packed] = args.as_slice() else {
            continue;
        };
        if packed.kind() != "call_expression" {
            continue;
        }
        let Some(body) = packed
            .child_by_field_name("function")
            .and_then(|function| decoder_body(function, source))
        else {
            continue;
        };
        let Some(decoder) = decoders.iter().find(|decoder| decoder.body == body) else {
            continue;
        };
        let Some(args) = packed.child_by_field_name("arguments").map(children) else {
            continue;
        };
        if (decoder.one_pass && args.len() != 6)
            || (!decoder.one_pass && !(4..=6).contains(&args.len()))
        {
            continue;
        }
        let [payload, radix, count, table, rest @ ..] = args.as_slice() else {
            continue;
        };
        let Some(radix) = integer(*radix, source).filter(|radix| match decoder.digits {
            Digits::Decimal => *radix == 10,
            Digits::Base36 => true,
            Digits::Base62 => (2..=62).contains(radix),
        }) else {
            continue;
        };
        let Some(count) = integer(*count, source) else {
            continue;
        };
        if count > MAX_TABLE || table.kind() != "call_expression" {
            continue;
        }
        let (Some((table_node, method)), Some(separator)) = (
            table
                .child_by_field_name("function")
                .and_then(|n| member(n, source)),
            table.child_by_field_name("arguments").map(children),
        ) else {
            continue;
        };
        if method != "split"
            || !matches!(separator.as_slice(), [only] if literal(*only, source).as_deref() == Some("|"))
        {
            continue;
        }
        if rest
            .first()
            .is_some_and(|zero| integer(*zero, source) != Some(0))
            || rest
                .get(1)
                .is_some_and(|object| object.kind() != "object" || !children(*object).is_empty())
        {
            continue;
        }
        let (Some(payload), Some(dictionary)) =
            (literal(*payload, source), literal(table_node, source))
        else {
            continue;
        };
        let words: Vec<_> = dictionary.split('|').collect();
        // The simple decoder replaces with a string, where `$&`, `$'`, `` $` ``
        // and `$$` are patterns, not text; the canonical one uses a function.
        if words.len() != count
            || (!decoder.one_pass
                && words
                    .iter()
                    .any(|w| ["$$", "$&", "$'", "$`"].iter().any(|p| w.contains(p))))
        {
            continue;
        }
        // An empty entry stands for its own spelling and is never replaced.
        let mut expanded = HashMap::<String, String>::new();
        let mut stored = 0usize;
        for (index, word) in words
            .iter()
            .enumerate()
            .filter(|(_, word)| !word.is_empty())
        {
            let item = if decoder.one_pass {
                (*word).to_owned()
            } else {
                replace_words(word, &expanded)?
            };
            stored = stored.checked_add(item.len())?;
            if stored > MAX_TOTAL {
                return None;
            }
            expanded.insert(spell(index, decoder.digits, radix)?, item);
        }
        let result = replace_words(&payload, &expanded)?;
        return (result.len() <= MAX_SOURCE).then_some(result);
    }
    None
}
/// `input` with every word that spells an entry of `words` replaced by it.
fn replace_words(input: &str, words: &HashMap<String, String>) -> Option<String> {
    let mut result = String::new();
    let mut at = 0;
    for found in WORD.as_ref()?.find_iter(input) {
        let replacement = words
            .get(found.as_str())
            .map_or(found.as_str(), String::as_str);
        let prefix = input.get(at..found.start())?;
        if result
            .len()
            .checked_add(prefix.len())?
            .checked_add(replacement.len())?
            > MAX_SOURCE
        {
            return None;
        }
        result.push_str(prefix);
        result.push_str(replacement);
        at = found.end();
    }
    let tail = input.get(at..)?;
    if result.len().checked_add(tail.len())? > MAX_SOURCE {
        return None;
    }
    result.push_str(tail);
    Some(result)
}
/// Whether `source` spells `eval(function`, the shape of every Packer call,
/// with only what the parser skips between the tokens: white space,
/// comments and an optional-call `?.`. This is a superset of what
/// [`unpack_once`] accepts, and table substitution (string literals for
/// subscripts) cannot create the shape, so a source without it is skipped
/// before any parse.
fn packer_call_text(source: &str) -> bool {
    // Comments full of `eval/*` would make the scan quadratic; past this
    // budget, answer yes and let the parse decide.
    let mut budget = source.len().saturating_mul(2);
    memchr::memmem::find_iter(source.as_bytes(), b"eval").any(|at| {
        let after = source.get(at + 4..).unwrap_or_default();
        let rest = skip_trivia(after);
        let rest = rest.strip_prefix("?.").map_or(rest, skip_trivia);
        let Some(rest) = rest.strip_prefix('(') else {
            budget = budget.saturating_sub(after.len() - rest.len());
            return budget == 0;
        };
        let rest = skip_trivia(rest);
        budget = budget.saturating_sub(after.len() - rest.len());
        rest.starts_with("function") || budget == 0
    })
}
/// `s` past the white space and comments tree-sitter-javascript skips.
fn skip_trivia(mut s: &str) -> &str {
    const LINE_END: [char; 4] = ['\n', '\r', '\u{2028}', '\u{2029}'];
    loop {
        s = s.trim_start_matches(|c: char| {
            c.is_whitespace() || matches!(c, '\u{feff}' | '\u{2060}' | '\u{200b}')
        });
        if let Some(body) = s.strip_prefix("/*") {
            let Some(end) = body.find("*/") else {
                return "";
            };
            s = body.get(end + 2..).unwrap_or_default();
        } else if let Some(body) = ["//", "<!--", "-->"]
            .iter()
            .find_map(|open| s.strip_prefix(open))
        {
            s = body
                .find(LINE_END)
                .map_or("", |end| body.get(end..).unwrap_or_default());
        } else {
            return s;
        }
    }
}
/// The one named child of `node`, if it has exactly one.
fn only(node: Node<'_>) -> Option<Node<'_>> {
    match children(node).as_slice() {
        &[child] => Some(child),
        _ => None,
    }
}
/// The text of a program that is nothing but `eval("…")`, as the packers
/// that escape a script before packing it leave it.
fn eval_literal(source: &str, tree: &Tree) -> Option<String> {
    let call = Some(only(tree.root_node())?)
        .filter(|n| n.kind() == "expression_statement")
        .and_then(only)
        .filter(|n| n.kind() == "call_expression")?;
    if text(call.child_by_field_name("function")?, source)? != "eval" {
        return None;
    }
    let argument = only(call.child_by_field_name("arguments")?).filter(|n| n.kind() == "string")?;
    let raw = text(argument, source)?;
    let mut rest = raw.get(1..raw.len().checked_sub(1)?)?;
    // JavaScript's legacy octal escapes, which the shared decoder leaves.
    let mut result = String::new();
    while let Some(at) = rest.find('\\') {
        let digits = rest.get(at + 1..)?;
        let most = if digits.starts_with(['0', '1', '2', '3']) {
            3
        } else {
            2
        };
        let octal = digits
            .bytes()
            .take(most)
            .take_while(|b| (b'0'..=b'7').contains(b))
            .count();
        if octal > 0 {
            result.push_str(rest.get(..at)?);
            let code = u8::from_str_radix(digits.get(..octal)?, 8).ok()?;
            result.push(char::from(code));
            rest = digits.get(octal..)?;
        } else {
            // One whole escape: `\x41`, `\u0041`, `\u{41}` or one character.
            let length = match digits.as_bytes().first()? {
                b'x' => 3,
                b'u' if digits.as_bytes().get(1) == Some(&b'{') => digits.find('}')? + 1,
                b'u' => 5,
                _ => digits.chars().next()?.len_utf8(),
            };
            let end = at + 1 + length;
            result.push_str(&crate::script::decode_escapes(rest.get(..end)?));
            rest = rest.get(end..)?;
        }
    }
    result.push_str(rest);
    Some(result)
}
/// [`decode`] for every script in `source`: the whole text when it is a
/// script, or the body of each `<script>` element (at most 64) of a page.
/// Each result carries the offset its script starts at.
#[must_use]
pub fn decode_scripts(source: &str) -> Vec<(usize, String)> {
    if source.len() > MAX_SOURCE || !source.contains("RegExp") || !packer_call_text(source) {
        return Vec::new();
    }
    if let Some(decoded) = decode(source) {
        return vec![(0, decoded)];
    }
    let Some(element) = SCRIPT_ELEMENT.as_ref() else {
        return Vec::new();
    };
    element
        .captures_iter(source)
        .take(64)
        .filter_map(|script| {
            let body = script.get(1)?;
            Some((body.start(), decode(body.as_str())?))
        })
        .collect()
}
/// The source a Packer `eval(function(p,a,c,k,e,d){…}(…))` wrapper unpacks
/// to, repeating for nested layers (at most ten), with constant string-array
/// reads substituted between layers.
#[must_use]
pub fn decode(source: &str) -> Option<String> {
    // Both decoders loop with `while`, a keyword no escape can spell.
    if source.len() > MAX_SOURCE
        || !source.contains("RegExp")
        || !source.contains("while")
        || !packer_call_text(source)
    {
        return None;
    }
    let mut current = source.to_owned();
    let mut decoded = false;
    let mut budget = MAX_TOTAL;
    for _ in 0..10 {
        // One parse serves both passes unless substitution changed the text.
        let tree = parse(&current);
        let (reduced, tree) = match tree.as_ref().and_then(|t| reduce_tables(&current, t)) {
            Some(reduced) => {
                let tree = parse(&reduced);
                (reduced, tree)
            }
            None => (current.clone(), tree),
        };
        let next = tree.and_then(|tree| {
            packer_call_text(&reduced)
                .then(|| unpack_once(&reduced, &tree))
                .flatten()
                .or_else(|| decoded.then(|| eval_literal(&reduced, &tree)).flatten())
        });
        let Some(next) = next else {
            if decoded {
                current = reduced;
            }
            break;
        };
        budget = budget.checked_sub(next.len())?;
        current = next;
        decoded = true;
    }
    decoded.then_some(current)
}

#[cfg(test)]
#[allow(clippy::unwrap_used)]
mod tests {
    use super::*;
    fn packed() -> String {
        format!(
            "eval({}('0.1(2)',10,3,'console|log|42'.split('|'),0,{{}}))",
            CANONICAL.replacen("function unpack", "function", 1)
        )
    }
    #[test]
    fn decodes_without_running_source() -> Result<(), serde_json::Error> {
        assert_eq!(decode(&packed()).as_deref(), Some("console.log(42)"));
        let two = format!(
            "eval({}({},10,0,''.split('|'),0,{{}}))",
            CANONICAL.replacen("function unpack", "function", 1),
            serde_json::to_string(&packed())?
        );
        // A malformed dictionary cardinality is rejected rather than guessed.
        assert!(decode(&two).is_none());
        Ok(())
    }
    #[test]
    fn nested_and_reverse_dictionary() -> Result<(), serde_json::Error> {
        let two = format!(
            "eval({}({},10,1,''.split('|'),0,{{}}))",
            CANONICAL.replacen("function unpack", "function", 1),
            serde_json::to_string(&packed())?
        );
        assert_eq!(decode(&two).as_deref(), Some("console.log(42)"));
        let cascade = format!(
            "eval({}('1 0',10,2,'console|0'.split('|'),0,{{}}))",
            SIMPLE.replacen("function unpack", "function", 1)
        );
        assert_eq!(decode(&cascade).as_deref(), Some("console console"));
        let short = cascade.replace(",0,{})", ")");
        assert_eq!(decode(&short).as_deref(), Some("console console"));
        assert_eq!(
            decode(&("eval(unrelated());".to_owned() + &packed())).as_deref(),
            Some("console.log(42)")
        );
        Ok(())
    }
    fn radix(spell: &str, table: &str, arguments: &str) -> String {
        format!("eval(function(p,a,c,k,e,r){{{spell}{table}{LOOP}}}({arguments}))")
            .replace("d[", "r[")
    }
    #[test]
    fn decodes_the_radix_spellings() {
        // Entry 36 is `A` and 62 wraps to `10`; an empty entry is itself.
        let words: Vec<_> = (0..63)
            .map(|i| match i {
                1 => String::new(),
                36 => "console".to_owned(),
                37 => "log".to_owned(),
                _ => format!("w{i}"),
            })
            .collect();
        let arguments = format!(
            "'A.B(1,10,z)',62,63,'{}'.split('|'),0,{{}}",
            words.join("|")
        );
        for table in [TABLE, ""] {
            assert_eq!(
                decode(&radix(BASE62, table, &arguments)).as_deref(),
                Some("console.log(1,w62,w35)")
            );
            // Base 36 has no upper case, and entry 36 is its `10`.
            assert_eq!(
                decode(&radix(BASE36, table, &arguments)).as_deref(),
                Some("A.B(1,console,w35)")
            );
        }
        // Packer 2 wrote the same loops without braces.
        let bare = radix(BASE62, TABLE, &arguments)
            .replace("{r[e(c)]=k[c]||e(c)}", "r[e(c)]=k[c]||e(c);")
            .replace("{if(k[c]){", "if(k[c])")
            .replace(",k[c])}}", ",k[c]);");
        assert_eq!(decode(&bare).as_deref(), Some("console.log(1,w62,w35)"));
        assert!(decode(&radix(BASE62, "", &arguments).replace("c+29", "c+30")).is_none());
    }
    #[test]
    fn decodes_an_escaped_script_inside_a_page() {
        let packed = radix(
            BASE62,
            TABLE,
            r#"'0("\\1\\2(\\3)\\4")',10,5,'eval|141|x62|u0063|n'.split('|'),0,{}"#,
        );
        assert_eq!(decode(&packed).as_deref(), Some("ab(c)\n"));
        let page = format!("<html><b>eval(function</b><SCRIPT type='x'>{packed}</SCRIPT></html>");
        let start = page.find("eval(function(p").unwrap();
        assert_eq!(decode_scripts(&page), [(start, "ab(c)\n".to_owned())]);
        assert_eq!(decode_scripts(&packed), [(0, "ab(c)\n".to_owned())]);
        assert!(
            decode_scripts("<script>eval(function(a){return a}('RegExp'))</script>").is_empty()
        );
    }
    #[test]
    fn rejects_changed_semantics_or_dynamic_inputs() {
        for s in [
            packed().replace("return p}", "return 'different'}"),
            packed().replace("10,3", "36,3"),
            packed().replace("'console|log|42'", "readFile()"),
            "eval('console.log(42)')".to_owned(),
        ] {
            assert!(decode(&s).is_none());
        }
    }
    #[test]
    fn substitutes_table_reads_on_assignment_right_hand_sides() {
        assert_eq!(
            constant_tables("var t=['a','b'];let value;value=t[0];value+=t[1];").as_deref(),
            Some("var t=['a','b'];let value;value=\"a\";value+=\"b\";")
        );
        assert!(constant_tables("var t=['a','b'];t[0]+='x';console.log(t[1]);").is_none());
        assert!(constant_tables("var t=['1','b'];t[0]++;console.log(t[1]);").is_none());
    }
    /// A benign minified bundle that names `eval`, `RegExp` and `while`
    /// but makes no Packer call.
    fn benign_bundle(size: usize) -> String {
        let unit = "var t=['a','b'];function f(a,b){var r=new RegExp(t[0]+b,'g');while(a--){b=b.replace(r,t[1])}return typeof eval=='function'?b:r}\n";
        unit.repeat(size / unit.len())
    }
    #[test]
    fn benign_bundles_without_a_packer_call_stop_before_parsing() {
        let bundle = benign_bundle(MAX_SOURCE - 1024);
        let started = std::time::Instant::now();
        assert!(decode(&bundle).is_none());
        let elapsed = started.elapsed();
        assert!(
            elapsed < std::time::Duration::from_secs(1),
            "took {elapsed:?}"
        );
    }
    #[test]
    fn packer_gate_skips_only_what_the_parser_skips() {
        let spaced = packed().replacen("eval(", "eval /* a */\n( // b\n", 1);
        assert_eq!(decode(&spaced).as_deref(), Some("console.log(42)"));
        assert!(packer_call_text(
            "eval\u{feff}?.(<!-- c\n-->d\u{2028}function"
        ));
        assert!(!packer_call_text("eval('function')"));
        assert!(!packer_call_text("eval(fn); function"));
        assert!(!packer_call_text("eval /* unterminated function"));
        // Comments packed with `eval/*` stay linear: the budget answers yes.
        assert!(packer_call_text(&"eval/*".repeat(100_000)));
    }
    #[test]
    fn words_and_counts_follow_javascript_number_spelling() {
        // `007` is not the word `7`, and `010` is octal: neither is a slot.
        let cascade = format!(
            "eval({}('7 007',10,8,'0|1|2|3|4|5|6|seven'.split('|'),0,{{}}))",
            SIMPLE.replacen("function unpack", "function", 1)
        );
        assert_eq!(decode(&cascade).as_deref(), Some("seven 007"));
        assert!(decode(&cascade.replace(",10,8,", ",10,010,")).is_none());
        // A string replacement expands `$&`; the reduction would not.
        let dollar = cascade.replace("seven", "$&");
        assert!(decode(&dollar).is_none());
        assert!(constant_tables("var t=['a','b'];x(t[01]);").is_none());
    }
    #[test]
    fn refuses_tables_written_through_patterns_delete_or_shorthand() {
        for s in [
            "var t=['a','b'];[t[0]]=['x'];console.log(t[0]);",
            "var t=['a','b'];({k:t[0]}={k:'x'});console.log(t[0]);",
            "var t=['a','b'];for(t[0] of ['x']);console.log(t[0]);",
            "var t=['a','b'];delete t[0];console.log(t[0]);",
            "var t=['a','b'];({t}={t:['x']});console.log(t[0]);",
            "var t=['a','b'];var o={t};o.t[0]='x';console.log(t[0]);",
        ] {
            assert!(constant_tables(s).is_none(), "{s}");
        }
    }
    #[test]
    fn refuses_mutated_or_shadowed_constant_tables() {
        assert!(constant_tables("var t=['a','b'];t[0]='x';console.log(t[1]);").is_none());
        assert!(
            constant_tables("var t=['a','b'];function f(t){return t[0]} console.log(t[1]);")
                .is_none()
        );
        assert!(constant_tables("var t=['a','b'];unknown(t);console.log(t[1]);").is_none());
        assert!(decode(&"x".repeat(MAX_SOURCE + 1)).is_none());
    }

    /// Rendering every read before checking the total stored gigabytes.
    #[test]
    fn many_reads_of_one_long_string_stop_at_the_limit() {
        let table = |reads: usize| {
            format!(
                "var t=[\"{}\"];{}",
                "a".repeat(100_000),
                "t[0];".repeat(reads)
            )
        };
        assert!(constant_tables(&table(2)).is_some());
        assert_eq!(constant_tables(&table(5_000)), None);
    }

    #[test]
    fn deep_uses_are_still_checked_for_writes() {
        let nested = |tail: &str| format!("var t=[\"a\"];x=t[0]{}{tail}", "+t[0]".repeat(5_000));
        assert!(constant_tables(&nested(";")).is_some());
        assert_eq!(constant_tables(&nested(";t[0]=1;")), None);
    }
}
