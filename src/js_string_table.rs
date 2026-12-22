//! Bounded reduction of checksum-rotated JavaScript literal tables.
//!
//! This recognizes the table decoder, proves its rotation checksum, and reduces
//! only constant calls through side-effect-free numeric proxies. It never runs
//! JavaScript, follows imports, or substitutes dynamic call arguments. The host
//! remains analyzed separately; the result is an additional decoded source view.
use base64::{Engine as _, engine::general_purpose::STANDARD_NO_PAD};
use std::{borrow::Cow, cell::Cell, collections::HashMap, sync::LazyLock};
use tree_sitter::{Language, Node, Tree};

const ALPHABET: &str = "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789+/";
const MAX_SOURCE: usize = 4 * 1024 * 1024;
const MAX_TABLE: usize = 16384;
/// Decoders and their aliases; obfuscators alias the decoder in every function.
const MAX_DECODERS: usize = 4096;
const MAX_NODES: usize = 1_000_000;
const MAX_FUEL: usize = 2_000_000;
type Span = (usize, usize);

#[derive(Clone)]
enum Value {
    Number(f64),
    String(String),
}
#[derive(Clone)]
struct Val {
    value: Value,
    decoded: bool,
}
impl Val {
    fn number(n: f64) -> Self {
        Self {
            value: Value::Number(n),
            decoded: false,
        }
    }
    fn string(s: String) -> Self {
        Self {
            value: Value::String(s),
            decoded: false,
        }
    }
    /// ECMAScript `ToNumber`.
    fn numeric(&self) -> f64 {
        match &self.value {
            Value::Number(n) => *n,
            Value::String(s) => {
                let s = s.trim_matches(js_space);
                if s.is_empty() {
                    return 0.;
                }
                for (prefixes, radix) in [(["0x", "0X"], 16), (["0o", "0O"], 8), (["0b", "0B"], 2)]
                {
                    if let Some(digits) = prefixes.iter().find_map(|p| s.strip_prefix(p)) {
                        return radix_value(digits, radix).unwrap_or(f64::NAN);
                    }
                }
                if matches!(s, "Infinity" | "+Infinity" | "-Infinity") {
                    return if s.starts_with('-') {
                        f64::NEG_INFINITY
                    } else {
                        f64::INFINITY
                    };
                }
                if !s
                    .bytes()
                    .all(|b| b.is_ascii_digit() || matches!(b, b'+' | b'-' | b'.' | b'e' | b'E'))
                {
                    return f64::NAN;
                }
                s.parse().unwrap_or(f64::NAN)
            }
        }
    }
    /// ECMAScript `ToString`.
    fn text(&self) -> Cow<'_, str> {
        match &self.value {
            Value::String(s) => Cow::Borrowed(s),
            Value::Number(n) => Cow::Owned(js_number_text(*n)),
        }
    }
    fn into_text(self) -> String {
        match self.value {
            Value::String(s) => s,
            Value::Number(n) => js_number_text(n),
        }
    }
}
/// ECMAScript white space and line terminators, which `ToNumber` and
/// `parseInt` skip. Unicode `White_Space` adds U+0085 and lacks U+FEFF.
fn js_space(c: char) -> bool {
    (c.is_whitespace() && c != '\u{85}') || c == '\u{feff}'
}
/// The value of nonempty `digits` in `radix` (2, 8 or 16), rounded to
/// nearest as ECMAScript rounds it at any length.
#[expect(
    clippy::cast_precision_loss,
    reason = "u128 to f64 rounds to nearest; the sticky bit makes that exact"
)]
fn radix_value(digits: &str, radix: u32) -> Option<f64> {
    // `from_str_radix` would also accept a leading sign; JavaScript does not.
    if digits.is_empty() || !digits.chars().all(|c| c.is_digit(radix)) {
        return None;
    }
    let bits = radix.trailing_zeros();
    let (mut mantissa, mut scale) = (0u128, 0i32);
    for digit in digits.chars().filter_map(|c| c.to_digit(radix)) {
        if mantissa >> (128 - bits) == 0 {
            mantissa = mantissa << bits | u128::from(digit);
        } else {
            // Past 124 significant bits a digit only decides rounding: keep
            // it as a sticky low bit, far below the 53 an f64 holds.
            scale = scale.saturating_add(bits.cast_signed());
            mantissa |= u128::from(digit != 0);
        }
    }
    Some(mantissa as f64 * 2f64.powi(scale))
}
/// ECMAScript `Number::toString`: the shortest round-trip digits, placed
/// as JavaScript places them (`1e+21`, `1e-7`, `Infinity`, `0` for `-0`).
fn js_number_text(n: f64) -> String {
    if n.is_nan() {
        return "NaN".into();
    }
    if n == 0. {
        return "0".into();
    }
    if n.is_infinite() {
        return if n > 0. { "Infinity" } else { "-Infinity" }.into();
    }
    // `{:e}` prints the shortest round-trip digits as `d.ddde±x`.
    let scientific = format!("{:e}", n.abs());
    let (mantissa, exponent) = scientific.split_once('e').unwrap_or((&scientific, "0"));
    let digits = mantissa.replace('.', "");
    let k = i64::try_from(digits.len()).unwrap_or(i64::MAX);
    // The decimal point sits after `point` digits.
    let point = exponent.parse::<i64>().unwrap_or(0) + 1;
    let body = if k <= point && point <= 21 {
        digits + &"0".repeat(usize::try_from(point - k).unwrap_or(0))
    } else if 0 < point && point <= 21 {
        let (int, frac) = digits.split_at(usize::try_from(point).unwrap_or(0));
        format!("{int}.{frac}")
    } else if -6 < point && point <= 0 {
        format!(
            "0.{}{digits}",
            "0".repeat(usize::try_from(-point).unwrap_or(0))
        )
    } else {
        let sign = if point > 0 { '+' } else { '-' };
        let (first, rest) = digits.split_at(1);
        let dot = if rest.is_empty() { "" } else { "." };
        format!("{first}{dot}{rest}e{sign}{}", (point - 1).abs())
    };
    if n < 0. { format!("-{body}") } else { body }
}
struct Table {
    binding: usize,
    visible: Span,
    function: Span,
    name: String,
    scope: Span,
    strings: Vec<String>,
    base64_strings: Option<Vec<String>>,
}
struct Object {
    visible: Span,
    declaration: usize,
    name: String,
    scope: Span,
    fields: HashMap<String, Val>,
    forwards: HashMap<String, usize>,
}
struct Proxy<'a> {
    binding: usize,
    visible: Span,
    parameters: Vec<String>,
    result: Node<'a>,
}
#[derive(Clone)]
struct Decoder {
    binding: usize,
    visible: Span,
    function: Span,
    producer_call: Span,
    table: usize,
    offset: f64,
    rc4: bool,
    plain: bool,
    alias_value: Option<Span>,
    available_at: usize,
    /// The start of the decoder's own one-time redefinition, if it has one.
    self_write: Option<usize>,
}
struct Context<'a> {
    source: &'a str,
    scopes: Scopes<'a>,
    tables: Vec<Table>,
    objects: Vec<Object>,
    proxies: Vec<Proxy<'a>>,
    decoders: Vec<Decoder>,
    /// Positions in `objects`, `proxies` and `decoders`, by the declaration
    /// each is bound by. A source can reuse one name thousands of times, so a
    /// lookup by name would try them all.
    objects_at: IdMap<usize, usize>,
    proxies_at: IdMap<usize, usize>,
    decoders_at: IdMap<usize, usize>,
    active: usize,
    rotation: usize,
    fuel: Cell<usize>,
}
static JAVASCRIPT: LazyLock<Language> = LazyLock::new(|| tree_sitter_javascript::LANGUAGE.into());
/// JavaScript node kind names by kind id. `Node::kind` re-measures and
/// re-validates the grammar's C string on every call, which was a third of
/// decoding a large file.
static KINDS: LazyLock<Vec<&'static str>> = LazyLock::new(|| {
    let language: &'static Language = &JAVASCRIPT;
    (0..language.node_kind_count())
        .map(|id| {
            u16::try_from(id)
                .ok()
                .and_then(|id| language.node_kind_for_id(id))
                .unwrap_or_default()
        })
        .collect()
});
/// JavaScript field names, at their field ids less one. Tree-sitter looks a
/// field name up with a C string compare against every field name.
static FIELDS: LazyLock<Vec<&'static str>> = LazyLock::new(|| {
    let language: &'static Language = &JAVASCRIPT;
    (1..=language.field_count())
        .map(|id| {
            u16::try_from(id)
                .ok()
                .and_then(|id| language.field_name_for_id(id))
                .unwrap_or_default()
        })
        .collect()
});
/// `n.kind()`. Every node here is from a JavaScript tree; [`decode`] checks.
fn kind<'t>(n: Node<'t>) -> &'t str {
    KINDS
        .get(usize::from(n.kind_id()))
        .copied()
        .unwrap_or_else(|| n.kind())
}
/// `child_by_field_name`, by field id; see [`FIELDS`] and [`kind`].
trait Field<'t> {
    fn field(&self, name: &str) -> Option<Node<'t>>;
}
impl<'t> Field<'t> for Node<'t> {
    fn field(&self, name: &str) -> Option<Node<'t>> {
        let id = FIELDS.iter().position(|f| *f == name)? + 1;
        self.child_by_field_id(u16::try_from(id).ok()?)
    }
}
fn text<'a>(n: Node<'_>, s: &'a str) -> Option<&'a str> {
    s.get(n.byte_range())
}
fn children(n: Node<'_>) -> Vec<Node<'_>> {
    let mut c = n.walk();
    n.named_children(&mut c)
        .filter(|n| kind(*n) != "comment")
        .collect()
}
fn scope_function(n: Node<'_>) -> bool {
    scope_function_kind(kind(n))
}
fn scope_function_kind(kind: &str) -> bool {
    matches!(
        kind,
        "function_declaration"
            | "function_expression"
            | "arrow_function"
            | "generator_function"
            | "generator_function_declaration"
    )
}
/// The nearest function or program enclosing `n`.
fn scope<'a>(parents: &Parents<'a>, n: Node<'a>) -> Span {
    parents.get(&n.id()).map_or((0, usize::MAX), |up| up.scope)
}
fn covers(span: Span, at: usize) -> bool {
    span.0 <= at && at < span.1
}
fn raw_string(n: Node<'_>, source: &str) -> Option<String> {
    if !matches!(kind(n), "string" | "string_literal") {
        return None;
    }
    let s = text(n, source)?;
    let first = s.as_bytes().first()?;
    if !matches!(first, b'\'' | b'"') || s.as_bytes().last()? != first {
        return None;
    }
    Some(crate::script::decode_escapes(s.get(1..s.len() - 1)?))
}
fn member<'a>(n: Node<'a>, source: &str) -> Option<(Node<'a>, String)> {
    if kind(n) == "member_expression" {
        Some((
            n.field("object")?,
            text(n.field("property")?, source)?.to_owned(),
        ))
    } else if kind(n) == "subscript_expression" {
        Some((n.field("object")?, raw_string(n.field("index")?, source)?))
    } else {
        None
    }
}
// Numeric proxy constants must not escape or be assigned through aliases.
fn immutable_object(object: &Object, scopes: &Scopes<'_>, source: &str) -> bool {
    let group = scopes.groups.get(&object.declaration);
    // A second declaration in the same scope reassigns the object.
    if group
        .and_then(|g| scopes.declarations.get(g))
        .is_some_and(|d| d.len() > 1)
    {
        return false;
    }
    group
        .and_then(|g| scopes.uses.get(g))
        .into_iter()
        .flatten()
        .filter(|n| {
            covers(object.scope, n.start_byte())
                && matches!(kind(**n), "identifier" | "shorthand_property_identifier")
                && text(**n, source) == Some(object.name.as_str())
        })
        .all(|n| {
            if n.start_byte() == object.declaration {
                return true;
            }
            let Some(parent) = scopes.parent(*n) else {
                return false;
            };
            if !matches!(kind(parent), "member_expression" | "subscript_expression")
                || parent
                    .field("object")
                    .is_none_or(|o| o.byte_range() != n.byte_range())
            {
                return false;
            }
            // Every write through the object is to a target chain rooted at
            // one of its references (`o.a`, `(o['b']).c`), so walking up just
            // that chain finds it; each node is in at most one chain.
            let mut target = parent;
            while let Some(up) = scopes.parent(target).filter(|up| {
                kind(*up) == "parenthesized_expression"
                    || (matches!(kind(*up), "member_expression" | "subscript_expression")
                        && up.field("object") == Some(target))
            }) {
                target = up;
            }
            !scopes
                .parent(target)
                .is_some_and(|p| written(p, target, source))
        })
}
/// Whether `parent` writes or deletes its child `target`: assignments,
/// updates, `delete`, `for (... in/of ...)` heads and destructuring targets.
fn written(parent: Node<'_>, target: Node<'_>, source: &str) -> bool {
    let is = |n: Option<Node<'_>>| n == Some(target);
    match kind(parent) {
        "assignment_expression" | "augmented_assignment_expression" | "for_in_statement" => {
            is(parent.field("left"))
        }
        "update_expression" => true,
        "unary_expression" => {
            parent.field("operator").and_then(|n| text(n, source)) == Some("delete")
        }
        "array_pattern" | "rest_pattern" => true,
        "pair_pattern" => is(parent.field("value")),
        "assignment_pattern" | "object_assignment_pattern" => is(parent.field("left")),
        _ => false,
    }
}
fn forward_arity(n: Node<'_>, source: &str) -> Option<usize> {
    if text(n, source)?.trim_start().starts_with("async") {
        return None;
    }
    if !is_function(n) && kind(n) != "arrow_function" {
        return None;
    }
    let parameters = children(n.field("parameters")?);
    if parameters.is_empty() || parameters.iter().any(|p| kind(*p) != "identifier") {
        return None;
    }
    let names: std::collections::HashSet<_> =
        parameters.iter().filter_map(|n| text(*n, source)).collect();
    if names.len() != parameters.len() {
        return None;
    }
    let &[statement] = children(n.field("body")?).as_slice() else {
        return None;
    };
    if kind(statement) != "return_statement" {
        return None;
    }
    let call = statement.named_child(0)?;
    let (target, forwarded) = parameters.split_first()?;
    if kind(call) != "call_expression"
        || call.field("function").and_then(|n| text(n, source)) != text(*target, source)
    {
        return None;
    }
    let arguments = children(call.field("arguments")?);
    if arguments.len() != forwarded.len()
        || !arguments
            .iter()
            .zip(forwarded)
            .all(|(a, p)| kind(*a) == "identifier" && text(*a, source) == text(*p, source))
    {
        return None;
    }
    Some(parameters.len())
}
/// The property name a literal key spells. Computed and numeric keys, whose
/// property names this reducer does not compute, have none.
fn property_key(key: Node<'_>, source: &str) -> Option<String> {
    match kind(key) {
        "property_identifier" => text(key, source).map(str::to_owned),
        _ => raw_string(key, source),
    }
}
fn add_literal_objects<'a>(ctx: &mut Context<'a>, all: &[Node<'a>]) {
    'objects: for &n in all {
        let Some((name, value)) = declaration(n) else {
            continue;
        };
        if kind(value) != "object" {
            continue;
        }
        let Some(name_text) = text(name, ctx.source) else {
            continue;
        };
        if ctx.objects_at.contains_key(&name.start_byte()) {
            continue;
        }
        let mut object = Object {
            visible: visible_scope(&ctx.scopes.parents, n),
            declaration: name.start_byte(),
            name: name_text.to_owned(),
            scope: scope(&ctx.scopes.parents, n),
            fields: HashMap::new(),
            forwards: HashMap::new(),
        };
        for pair in children(value) {
            // A spread, shorthand, method or computed key can (re)define any
            // property, so an object with one is not a table of constants.
            let (Some(key), Some(value)) = (
                pair.field("key")
                    .filter(|_| kind(pair) == "pair")
                    .and_then(|key| property_key(key, ctx.source)),
                pair.field("value"),
            ) else {
                continue 'objects;
            };
            object.fields.remove(&key);
            object.forwards.remove(&key);
            if key == "__proto__" {
                continue;
            }
            if let Some(arity) = forward_arity(value, ctx.source) {
                object.forwards.insert(key, arity);
            } else if let Some(value) = ctx.eval(value, &[], 0) {
                object.fields.insert(key, value);
            }
        }
        if (!object.fields.is_empty() || !object.forwards.is_empty())
            && immutable_object(&object, &ctx.scopes, ctx.source)
        {
            ctx.objects_at.insert(object.declaration, ctx.objects.len());
            ctx.objects.push(object);
        }
        if ctx.objects.len() > 4096 {
            break;
        }
    }
}
fn render_reduced<'a>(ctx: &Context<'a>, n: Node<'a>, depth: usize) -> Option<String> {
    if depth > 48 {
        return None;
    }
    // Constant joins are the obfuscator's split strings ('htt' + 'p').
    if let Some(value) = ctx.eval(n, &[], 0)
        && (value.decoded
            || matches!(
                kind(n),
                "member_expression" | "subscript_expression" | "binary_expression"
            ))
        && let Value::String(value) = value.value
    {
        return serde_json::to_string(&value).ok();
    }
    if kind(n) == "call_expression" {
        let function = n.field("function")?;
        let (receiver, key) = ctx.member_value(function, &[], 0)?;
        let object = ctx.object(text(receiver, ctx.source)?, receiver.start_byte())?;
        let arity = *object.forwards.get(&key)?;
        let arguments = children(n.field("arguments")?);
        let (&callee, rest) = arguments.split_first()?;
        if arguments.len() != arity
            || kind(callee) != "identifier"
            || text(callee, ctx.source) == Some("eval")
            || arguments.iter().any(|n| kind(*n) == "spread_element")
        {
            return None;
        }
        let mut out = text(callee, ctx.source)?.to_owned();
        out.push('(');
        for (i, &arg) in rest.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            out.push_str(&render_children(ctx, arg, depth + 1)?);
        }
        out.push(')');
        return Some(out);
    }
    None
}
/// `n` with every reducible descendant reduced, or `None` when the subtree is
/// too deep to render whole; the caller then reduces its parts one by one.
fn render_children<'a>(ctx: &Context<'a>, n: Node<'a>, depth: usize) -> Option<String> {
    if depth > 48 {
        return None;
    }
    if let Some(value) = render_reduced(ctx, n, depth + 1) {
        return Some(value);
    }
    // Splice the rendered children front to back between their gaps.
    let mut out = String::new();
    let mut at = n.start_byte();
    for child in children(n) {
        out.push_str(ctx.source.get(at..child.start_byte())?);
        out.push_str(&render_children(ctx, child, depth + 1)?);
        at = child.end_byte();
    }
    out.push_str(ctx.source.get(at..n.end_byte())?);
    Some(out)
}

fn unwrap(mut n: Node<'_>) -> Node<'_> {
    loop {
        if !matches!(
            kind(n),
            "parenthesized_expression" | "expression_statement" | "else_clause" | "statement_block"
        ) {
            return n;
        }
        let &[only] = children(n).as_slice() else {
            return n;
        };
        n = only;
    }
}
fn table_producer(f: Node<'_>, binding: Node<'_>, source: &str) -> bool {
    let Some(name) = f.field("name").and_then(|n| text(n, source)) else {
        return false;
    };
    let Some(body) = f.field("body").map(children) else {
        return false;
    };
    let &[declaration, assignment, result] = body.as_slice() else {
        return false;
    };
    if !matches!(children(declaration).as_slice(), &[declarator]
        if declarator
            .field("name")
            .is_some_and(|n| n.byte_range() == binding.byte_range()))
    {
        return false;
    }
    let assigned = unwrap(assignment);
    if kind(assigned) != "assignment_expression"
        || assigned.field("left").and_then(|n| text(n, source)) != Some(name)
    {
        return false;
    }
    let Some(cache) = assigned.field("right") else {
        return false;
    };
    if !is_function(cache) {
        return false;
    }
    let Some(cache_body) = cache.field("body").map(children) else {
        return false;
    };
    if !matches!(cache_body.as_slice(), &[cached]
        if kind(cached) == "return_statement"
            && cached.named_child(0).and_then(|n| text(n, source)) == text(binding, source))
    {
        return false;
    }
    if kind(result) != "return_statement" {
        return false;
    }
    let Some(call) = result.named_child(0) else {
        return false;
    };
    kind(call) == "call_expression"
        && call.field("function").and_then(|n| text(n, source)) == Some(name)
        && call
            .field("arguments")
            .is_some_and(|n| children(n).is_empty())
}
fn rotate_call(n: Node<'_>, array: &str, source: &str) -> bool {
    let n = unwrap(n);
    if kind(n) != "call_expression" {
        return false;
    }
    let Some((object, key)) = n.field("function").and_then(|n| member(n, source)) else {
        return false;
    };
    if text(object, source) != Some(array) || key != "push" {
        return false;
    }
    let Some(args) = n.field("arguments").map(children) else {
        return false;
    };
    let &[inner] = args.as_slice() else {
        return false;
    };
    kind(inner) == "call_expression"
        && inner
            .field("function")
            .and_then(|n| member(n, source))
            .is_some_and(|(object, key)| text(object, source) == Some(array) && key == "shift")
        && inner
            .field("arguments")
            .is_some_and(|n| children(n).is_empty())
}
/// Whether `function` is the checksum rotation loop, and if so the spans of
/// its exit condition and of the checksum that computes. Read once per
/// function, not once per comparison it contains.
fn rotation_shape(ctx: &Context<'_>, function: Node<'_>) -> Option<(Span, Span)> {
    let source = ctx.source;
    let parameters = function.field("parameters").map(children)?;
    let body = function.field("body").map(children)?;
    let mut array = None;
    let mut loop_node = None;
    for statement in body {
        match kind(statement) {
            "function_declaration" => {
                if !statement
                    .field("name")
                    .is_some_and(|n| ctx.proxies_at.contains_key(&n.start_byte()))
                {
                    return None;
                }
            }
            "lexical_declaration" | "variable_declaration" => {
                for var in children(statement) {
                    let (name, value) = declaration(var)?;
                    if kind(value) == "object" && ctx.objects_at.contains_key(&name.start_byte()) {
                        continue;
                    }
                    if ctx.decoder(name.start_byte()).is_some_and(|d| {
                        d.alias_value == Some((value.start_byte(), value.end_byte()))
                    }) {
                        continue;
                    }
                    if kind(value) == "call_expression"
                        && value.field("function").and_then(|n| text(n, source))
                            == parameters.first().and_then(|p| text(*p, source))
                        && value
                            .field("arguments")
                            .is_some_and(|n| children(n).is_empty())
                        && array.is_none()
                    {
                        array = text(name, source);
                    } else {
                        return None;
                    }
                }
            }
            "while_statement" => {
                if loop_node.replace(statement).is_some() {
                    return None;
                }
            }
            _ => return None,
        }
    }
    let (Some(array), Some(loop_node)) = (array, loop_node) else {
        return None;
    };
    let test = loop_node.field("condition").and_then(|n| text(n, source))?;
    if !matches!(
        test.chars()
            .filter(|c| !c.is_whitespace())
            .collect::<String>()
            .as_str(),
        "(!![])" | "!![]"
    ) {
        return None;
    }
    let loop_body = loop_node.field("body").map(children)?;
    let &[trial] = loop_body.as_slice() else {
        return None;
    };
    if kind(trial) != "try_statement" {
        return None;
    }
    let try_body = trial.field("body").map(children)?;
    let &[computation, branch] = try_body.as_slice() else {
        return None;
    };
    let &[declarator] = children(computation).as_slice() else {
        return None;
    };
    let checksum = declarator.field("value")?;
    let condition = unwrap(branch.field("condition")?);
    if kind(branch) != "if_statement"
        || branch
            .field("consequence")
            .is_none_or(|n| kind(unwrap(n)) != "break_statement")
        || branch
            .field("alternative")
            .is_none_or(|n| !rotate_call(n, array, source))
    {
        return None;
    }
    let catch = children(trial)
        .into_iter()
        .find(|n| kind(*n) == "catch_clause")?;
    let catch_body = catch.field("body").map(children)?;
    let span = |n: Node<'_>| (n.start_byte(), n.end_byte());
    matches!(catch_body.as_slice(), &[only] if rotate_call(only, array, source))
        .then(|| (span(condition), span(checksum)))
}
#[derive(Clone, Copy)]
enum ReductionRegion {
    Whole,
    ImmediatePrefix {
        owner: Span,
        after: usize,
        before: usize,
    },
}
impl ReductionRegion {
    fn allows<'a>(self, parents: &Parents<'a>, node: Node<'a>) -> bool {
        match self {
            Self::Whole => true,
            Self::ImmediatePrefix {
                owner,
                after,
                before,
            } => {
                node.start_byte() >= after
                    && node.end_byte() <= before
                    && scope(parents, node) == owner
            }
        }
    }
}
fn table_reference_region(
    ctx: &Context<'_>,
    nodes: &Nodes<'_>,
    rotator: Span,
) -> Option<ReductionRegion> {
    let d = ctx.decoders.get(ctx.active)?;
    let table = ctx.tables.get(d.table)?;
    // References to a shadowing parameter are not escapes of the decoder.
    // Audit every decoder sharing this table, not just the first checksum leg,
    // in one pass over the references.
    let mut alias_values = std::collections::HashSet::new();
    // An alias repeats its decoder's producer call.
    let mut producer_calls = Vec::new();
    for decoder in ctx.decoders.iter().filter(|other| other.table == d.table) {
        match decoder.alias_value {
            Some(value) => {
                alias_values.insert(value);
            }
            None => producer_calls.push(decoder.producer_call),
        }
    }
    for &n in &nodes.scoping {
        if kind(n) != "identifier" {
            continue;
        }
        let Some(decoder) = text(n, ctx.source)
            .and_then(|name| ctx.scopes.declaration(name, n.start_byte()))
            .and_then(|declaration| ctx.decoder(declaration))
            .filter(|decoder| decoder.table == d.table)
        else {
            continue;
        };
        let called = || {
            ctx.scopes.parent(n).is_some_and(|p| {
                kind(p) == "call_expression"
                    && p.field("function")
                        .is_some_and(|f| f.byte_range() == n.byte_range())
            })
        };
        let escapes = covers(decoder.visible, n.start_byte())
            && !(covers(decoder.function, n.start_byte())
                || n.start_byte() == decoder.binding
                || alias_values.contains(&(n.start_byte(), n.end_byte()))
                || called());
        if escapes {
            return None;
        }
    }
    let unsafe_refs: Vec<_> = starting_within(&nodes.scoping, table.scope)
        .iter()
        .copied()
        .filter(|n| {
            kind(*n) == "identifier"
                && covers(table.scope, n.start_byte())
                && text(*n, ctx.source) == Some(table.name.as_str())
        })
        .filter(|n| {
            // A simple parameter declaration is not an array escape. A direct body
            // function declaration with the same name shadows it; normal binding
            // resolution still controls every reduced call in the body.
            let owner_parameter = ctx.scopes.parent(*n).is_some_and(|p| {
                kind(p) == "formal_parameters"
                    && ctx
                        .scopes
                        .parent(p)
                        .is_some_and(|f| (f.start_byte(), f.end_byte()) == table.scope)
            });
            !owner_parameter
                && !covers(table.function, n.start_byte())
                && !producer_calls
                    .iter()
                    .any(|&call| covers(call, n.start_byte()))
                && !covers(rotator, n.start_byte())
        })
        .collect();
    if unsafe_refs.is_empty() {
        return Some(ReductionRegion::Whole);
    }
    // A terminal return may pass the producer to unknown/deferred code. The
    // array is then no longer proved immutable for nested callbacks. Recover
    // only immediate owner expressions after the direct checksum rotation and
    // before that return. Every deferred function body remains untouched.
    let owner = nodes
        .functions
        .iter()
        .copied()
        .find(|n| is_function(*n) && (n.start_byte(), n.end_byte()) == table.scope)?;
    let body = owner.field("body")?;
    let returned = children(body)
        .into_iter()
        .rfind(|n| kind(*n) != "comment")?;
    if kind(returned) != "return_statement"
        || !unsafe_refs
            .iter()
            .all(|n| returned.start_byte() <= n.start_byte() && n.end_byte() <= returned.end_byte())
    {
        return None;
    }
    let mut rotation_call = nodes
        .expressions
        .iter()
        .copied()
        .find(|n| (n.start_byte(), n.end_byte()) == rotator && kind(*n) == "call_expression")?;
    while let Some(parent) = ctx
        .scopes
        .parent(rotation_call)
        .filter(|n| kind(*n) == "parenthesized_expression")
    {
        rotation_call = parent;
    }
    let statement = ctx.scopes.parent(rotation_call)?;
    if kind(statement) != "expression_statement"
        || ctx.scopes.parent(statement) != Some(body)
        || rotator.1 > returned.start_byte()
    {
        return None;
    }
    Some(ReductionRegion::ImmediatePrefix {
        owner: table.scope,
        after: rotator.1,
        before: returned.start_byte(),
    })
}

#[derive(Clone)]
struct Binding {
    scope: Span,
    declaration: usize,
}
/// Where the binding `node` declares is visible: the enclosing function
/// for `var`, else the enclosing block.
fn visible_scope<'a>(parents: &Parents<'a>, node: Node<'a>) -> Span {
    let Some(up) = parents.get(&node.id()) else {
        return (0, usize::MAX);
    };
    if kind(node) == "variable_declarator" && kind(up.parent) == "variable_declaration" {
        if up.in_function {
            up.scope
        } else {
            (0, usize::MAX)
        }
    } else {
        up.block
    }
}
/// Where assignments, updates and `for ... in/of` heads write identifiers, by
/// the declaration written.
type Writes = IdMap<usize, Vec<usize>>;
fn identifier_writes(
    writes: &Writes,
    visible: Span,
    declaration: usize,
    allowed: Option<usize>,
) -> bool {
    writes
        .get(&declaration)
        .into_iter()
        .flatten()
        .any(|&at| Some(at) != allowed && covers(visible, at))
}
/// Every identifier write target, for [`identifier_writes`].
/// Destructuring writes each bound name; property targets write none.
fn write_nodes(all: &[Node<'_>], scopes: &Scopes<'_>, source: &str) -> Option<Writes> {
    let mut out = Writes::default();
    for &n in all {
        if !matches!(
            kind(n),
            "assignment_expression"
                | "augmented_assignment_expression"
                | "update_expression"
                | "for_in_statement"
        ) {
            continue;
        }
        let Some(target) = n.field("left").or_else(|| n.field("argument")).map(unwrap) else {
            continue;
        };
        let names = if matches!(kind(target), "array_pattern" | "object_pattern") {
            pattern_bindings(target)?
        } else {
            vec![target]
        };
        for name in names {
            let at = name.start_byte();
            if let Some(declaration) =
                text(name, source).and_then(|text| scopes.declaration(text, at))
            {
                out.entry(declaration).or_default().push(at);
            }
        }
    }
    Some(out)
}
/// ECMAScript `ToInt32`.
#[expect(
    clippy::cast_possible_truncation,
    clippy::cast_sign_loss,
    clippy::cast_possible_wrap,
    reason = "ToInt32: the truncated modulus is an integer in [0, 2^32), reinterpreted"
)]
fn js_i32(value: f64) -> i32 {
    if !value.is_finite() || value == 0.0 {
        0
    } else {
        (value.trunc().rem_euclid(4_294_967_296.0) as u32) as i32
    }
}
fn parse_number(s: &str) -> Option<f64> {
    let s = s.replace('_', "");
    for (p, radix) in [
        ("0x", 16),
        ("0X", 16),
        ("0o", 8),
        ("0O", 8),
        ("0b", 2),
        ("0B", 2),
    ] {
        if let Some(v) = s.strip_prefix(p) {
            return radix_value(v, radix);
        }
    }
    // `010` is octal in sloppy mode and `019` decimal: decline both.
    if s.len() > 1 && s.starts_with('0') && s.as_bytes().get(1).is_some_and(u8::is_ascii_digit) {
        return None;
    }
    s.parse().ok()
}
/// ECMAScript `parseInt` with no radix: `NaN`, not failure, when no digits
/// lead, as JavaScript computes it.
fn parse_int(s: &str) -> f64 {
    let s = s.trim_start_matches(js_space);
    let (sign, s) = if let Some(s) = s.strip_prefix('-') {
        (-1., s)
    } else {
        (1., s.strip_prefix('+').unwrap_or(s))
    };
    let (radix, s) = match s.strip_prefix("0x").or_else(|| s.strip_prefix("0X")) {
        Some(s) => (16, s),
        None => (10, s),
    };
    let digits = s
        .find(|c: char| !c.is_digit(radix))
        .map_or(s, |end| s.get(..end).unwrap_or_default());
    // Decimal parsing rounds correctly at any length.
    let value = if radix == 10 {
        digits.parse().ok()
    } else {
        radix_value(digits, radix)
    };
    sign * value.unwrap_or(f64::NAN)
}
fn base64_text(encoded: &str) -> Option<String> {
    let mut mapped = Vec::with_capacity(encoded.len());
    const STANDARD: &[u8] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
    for c in encoded.bytes().take_while(|b| *b != b'=') {
        mapped.push(*STANDARD.get(ALPHABET.as_bytes().iter().position(|b| *b == c)?)?);
    }
    String::from_utf8(STANDARD_NO_PAD.decode(mapped).ok()?).ok()
}
/// RC4 over UTF-16 code units, as the decoder's JavaScript computes it.
#[expect(
    clippy::indexing_slicing,
    reason = "the 256-entry state is indexed modulo 256; the key index modulo its nonzero length"
)]
fn rc4(cipher: &str, key: &str) -> Option<String> {
    // At most three bytes make one unit: an overlong key is not read at all.
    if key.len() > 256 * 3 {
        return None;
    }
    let key: Vec<u16> = key.encode_utf16().collect();
    if key.is_empty() || key.len() > 256 {
        return None;
    }
    let mut state: [u16; 256] = std::array::from_fn(|i| u16::try_from(i).unwrap_or(0));
    let mut j = 0;
    for i in 0..256 {
        j = (j + usize::from(state[i]) + usize::from(key[i % key.len()])) % 256;
        state.swap(i, j);
    }
    let (mut i, mut j) = (0, 0);
    let mut out = Vec::new();
    for c in cipher.encode_utf16() {
        i = (i + 1) % 256;
        j = (j + usize::from(state[i])) % 256;
        state.swap(i, j);
        out.push(c ^ state[(usize::from(state[i]) + usize::from(state[j])) % 256]);
    }
    String::from_utf16(&out).ok()
}
/// A named node's parent and nearest enclosing scopes, found top-down once.
/// `Node::parent` searches down from the root on every call, so walking up
/// a deep tree with it, or to a distant scope at all, is quadratic.
#[derive(Clone, Copy)]
struct Up<'a> {
    parent: Node<'a>,
    /// The nearest enclosing function or program; see [`scope`].
    scope: Span,
    /// Whether that is a function rather than the program.
    in_function: bool,
    /// The nearest enclosing statement block or program.
    block: Span,
}
/// Hashes the integer keys of the per-node maps (node ids, byte offsets)
/// with a multiply and rotate; SipHash dominated decoding large files.
/// These keys are heap addresses and offsets below 4 MiB, not values a
/// sample chooses freely, and the rotate spreads aligned ones over buckets.
#[derive(Default)]
struct IdHasher(u64);
impl std::hash::Hasher for IdHasher {
    fn finish(&self) -> u64 {
        self.0.rotate_left(26)
    }
    fn write(&mut self, bytes: &[u8]) {
        for &b in bytes {
            self.write_u64(u64::from(b));
        }
    }
    fn write_u64(&mut self, n: u64) {
        self.0 = (self.0.rotate_left(5) ^ n).wrapping_mul(0xf135_7aea_2e62_a9c5);
    }
    fn write_usize(&mut self, n: usize) {
        self.write_u64(n as u64);
    }
}
/// A map keyed by node ids, byte offsets or spans.
type IdMap<K, V> = HashMap<K, V, std::hash::BuildHasherDefault<IdHasher>>;
/// [`Up`] for every named node, by node id.
type Parents<'a> = IdMap<usize, Up<'a>>;
fn parent<'a>(parents: &Parents<'a>, n: Node<'a>) -> Option<Node<'a>> {
    parents.get(&n.id()).map(|up| up.parent)
}
/// The nodes of a tree in preorder, all and by the kinds the passes visit,
/// sorted once so no pass re-reads every node's kind.
#[derive(Default)]
struct Nodes<'a> {
    all: Vec<Node<'a>>,
    /// `variable_declarator`s.
    declarators: Vec<Node<'a>>,
    /// Function declarations and expressions, arrows and generators.
    functions: Vec<Node<'a>>,
    /// Assignments, updates and `for ... in/of` loops.
    writes: Vec<Node<'a>>,
    /// Calls, binary operations and member reads: the reducible kinds.
    expressions: Vec<Node<'a>>,
    /// Identifiers, and the scopes ([`Binding::scope`]) around them.
    scoping: Vec<Node<'a>>,
}
/// Every node under `root`, and [`Up`] for the named ones, from one cursor
/// walk, or `None` past [`MAX_NODES`].
fn index(root: Node<'_>) -> Option<(Nodes<'_>, Parents<'_>)> {
    // What a node passes to its children: itself as parent, and its
    // enclosing scopes, replaced by itself when it is one.
    fn inner<'a>(n: Node<'a>, kind: &str, up: Up<'a>) -> Up<'a> {
        let span = (n.start_byte(), n.end_byte());
        let program = kind == "program";
        let function = scope_function_kind(kind);
        Up {
            parent: n,
            scope: if function || program { span } else { up.scope },
            in_function: function || (!program && up.in_function),
            block: if program || kind == "statement_block" {
                span
            } else {
                up.block
            },
        }
    }
    let count = root.descendant_count();
    if count > MAX_NODES {
        return None;
    }
    let mut nodes = Nodes {
        all: Vec::with_capacity(count),
        ..Nodes::default()
    };
    let mut parents = Parents::default();
    let outside = Up {
        parent: root,
        scope: (0, usize::MAX),
        in_function: false,
        block: (0, usize::MAX),
    };
    // What each open ancestor of the cursor passes down, outermost first.
    let mut path: Vec<Up<'_>> = Vec::new();
    let mut cursor = root.walk();
    loop {
        let n = cursor.node();
        nodes.all.push(n);
        let up = path.last().copied();
        let named = n.is_named();
        let kind = if named { kind(n) } else { "" };
        if named {
            if let Some(up) = up {
                parents.insert(n.id(), up);
            }
            let list = match kind {
                "variable_declarator" => Some(&mut nodes.declarators),
                "assignment_expression"
                | "augmented_assignment_expression"
                | "update_expression"
                | "for_in_statement" => Some(&mut nodes.writes),
                "call_expression"
                | "binary_expression"
                | "member_expression"
                | "subscript_expression" => Some(&mut nodes.expressions),
                _ => None,
            };
            if let Some(list) = list {
                list.push(n);
            }
            if scope_function_kind(kind) {
                nodes.functions.push(n);
            }
            if scope_function_kind(kind)
                || matches!(
                    kind,
                    "program"
                        | "statement_block"
                        | "identifier"
                        | "shorthand_property_identifier"
                        | "shorthand_property_identifier_pattern"
                )
            {
                nodes.scoping.push(n);
            }
        }
        if cursor.goto_first_child() {
            path.push(inner(n, kind, up.unwrap_or(outside)));
            continue;
        }
        while !cursor.goto_next_sibling() {
            if !cursor.goto_parent() {
                return Some((nodes, parents));
            }
            path.pop();
        }
    }
}
/// A binding group: the names one scope binds, by scope and name.
type Group<'a> = (Span, &'a str);
/// Every reference resolved once to its binding group, the narrowest scope
/// that binds its name. Scopes are syntax-node spans, so they nest, and one
/// preorder walk with a binding stack per name resolves every reference in
/// linear time; scanning all bindings per query costs `references x bindings`.
struct Scopes<'a> {
    parents: Parents<'a>,
    /// The group of each bound reference, by the reference's start.
    resolved: IdMap<usize, Group<'a>>,
    /// The declarations in each group: several when a scope binds a name
    /// more than once, as `var` and parameters may.
    declarations: HashMap<Group<'a>, Vec<usize>>,
    /// The group each declaration belongs to.
    groups: IdMap<usize, Group<'a>>,
    /// The references resolved to each group.
    uses: HashMap<Group<'a>, Vec<Node<'a>>>,
}
fn reference(n: Node<'_>) -> bool {
    matches!(
        kind(n),
        "identifier" | "shorthand_property_identifier" | "shorthand_property_identifier_pattern"
    )
}
impl<'a> Scopes<'a> {
    fn new(
        all: &[Node<'a>],
        parents: Parents<'a>,
        bindings: &HashMap<&'a str, Vec<Binding>>,
        source: &'a str,
    ) -> Self {
        let mut out = Self {
            parents,
            resolved: IdMap::default(),
            declarations: HashMap::new(),
            groups: IdMap::default(),
            uses: HashMap::new(),
        };
        let mut by_scope: IdMap<Span, Vec<&'a str>> = IdMap::default();
        for (&name, list) in bindings {
            for b in list {
                let declarations = out.declarations.entry((b.scope, name)).or_default();
                if declarations.is_empty() {
                    by_scope.entry(b.scope).or_default().push(name);
                }
                declarations.push(b.declaration);
                out.groups.insert(b.declaration, (b.scope, name));
            }
        }
        let mut stacks: HashMap<&str, Vec<Span>> = HashMap::new();
        let enter = |span: Span, stacks: &mut HashMap<&'a str, Vec<Span>>| {
            for &name in by_scope.get(&span).into_iter().flatten() {
                stacks.entry(name).or_default().push(span);
            }
        };
        // Top-level `var` and function bindings have no enclosing node.
        let mut open = vec![(0, usize::MAX)];
        enter((0, usize::MAX), &mut stacks);
        for &n in all {
            let span = (n.start_byte(), n.end_byte());
            while let Some(&top) = open.last()
                && !(top.0 <= span.0 && span.1 <= top.1)
            {
                open.pop();
                for &name in by_scope.get(&top).into_iter().flatten() {
                    stacks.get_mut(name).and_then(Vec::pop);
                }
            }
            if span.0 < span.1 && open.last() != Some(&span) && by_scope.contains_key(&span) {
                enter(span, &mut stacks);
                open.push(span);
            }
            if span.0 == span.1 || !reference(n) {
                continue;
            }
            if let Some(name) = text(n, source)
                && let Some(&scope) = stacks.get(name).and_then(|s| s.last())
            {
                out.uses.entry((scope, name)).or_default().push(n);
                out.resolved.insert(span.0, (scope, name));
            }
        }
        out
    }
    fn parent(&self, n: Node<'a>) -> Option<Node<'a>> {
        parent(&self.parents, n)
    }
    /// The group of the reference to `name` starting at `at`.
    fn group(&self, name: &str, at: usize) -> Option<&Group<'a>> {
        self.resolved.get(&at).filter(|(_, n)| *n == name)
    }
    /// Whether the reference to `name` starting at `at` is bound at all.
    fn bound(&self, name: &str, at: usize) -> bool {
        self.group(name, at).is_some()
    }
    /// The declaration the reference to `name` at `at` certainly means.
    fn declaration(&self, name: &str, at: usize) -> Option<usize> {
        match self.declarations.get(self.group(name, at)?)?.as_slice() {
            &[declaration] => Some(declaration),
            _ => None,
        }
    }
    /// Whether the reference to `name` at `at` is certainly `declaration`.
    fn resolves(&self, name: &str, at: usize, declaration: usize) -> bool {
        self.declaration(name, at) == Some(declaration)
    }
    // Keep ambiguous references in the immutability audit, while ignoring a
    // definite inner binding with the same spelling.
    fn may_resolve(&self, name: &str, at: usize, declaration: usize) -> bool {
        self.group(name, at)
            .is_some_and(|g| self.groups.get(&declaration) == Some(g))
    }
}
impl<'a> Context<'a> {
    fn index(&mut self) {
        let positions = |declarations: &mut dyn Iterator<Item = usize>| {
            declarations.enumerate().map(|(i, at)| (at, i)).collect()
        };
        self.objects_at = positions(&mut self.objects.iter().map(|o| o.declaration));
        self.proxies_at = positions(&mut self.proxies.iter().map(|p| p.binding));
        self.decoders_at = positions(&mut self.decoders.iter().map(|d| d.binding));
    }
    /// The decoder or alias bound by `declaration`.
    fn decoder(&self, declaration: usize) -> Option<&Decoder> {
        self.decoders.get(*self.decoders_at.get(&declaration)?)
    }
    fn resolves(&self, name: &str, at: usize, declaration: usize) -> bool {
        self.scopes.resolves(name, at, declaration)
    }

    fn member_value(
        &self,
        n: Node<'a>,
        env: &[(&str, Val)],
        depth: usize,
    ) -> Option<(Node<'a>, String)> {
        if let Some(value) = member(n, self.source) {
            return Some(value);
        }
        if kind(n) == "subscript_expression" {
            let key = self.eval(n.field("index")?, env, depth + 1)?;
            if let Value::String(key) = key.value {
                return Some((n.field("object")?, key));
            }
        }
        None
    }

    /// Take `cost` from the evaluation budget, or fail once it is spent.
    fn spend(&self, cost: usize) -> Option<()> {
        self.fuel.set(self.fuel.get().checked_sub(cost)?);
        Some(())
    }
    /// The object `name` at the identifier `at` reads, if it is a proxy object.
    fn object(&self, name: &str, at: usize) -> Option<&Object> {
        let declaration = self.scopes.declaration(name, at)?;
        self.objects
            .get(*self.objects_at.get(&declaration)?)
            .filter(|o| covers(o.visible, at))
    }
    /// `value`, charged for the copy, so one step cannot copy megabytes.
    fn copied(&self, value: &Val) -> Option<Val> {
        if let Value::String(s) = &value.value {
            self.spend(s.len() / 64)?;
        }
        Some(value.clone())
    }
    fn eval(&self, n: Node<'a>, env: &[(&str, Val)], depth: usize) -> Option<Val> {
        if depth > 48 {
            return None;
        }
        // Finding a child reads its siblings, and comments are siblings.
        self.spend(1 + n.child_count() as usize / 16)?;
        let raw = text(n, self.source)?;
        let bound = |name: &str| env.iter().any(|(k, _)| *k == name);
        match kind(n) {
            "number" => Some(Val::number(parse_number(raw)?)),
            "string" | "string_literal" => {
                self.spend(raw.len() / 64)?;
                Some(Val::string(raw_string(n, self.source)?))
            }
            "identifier" => {
                self.spend(env.len() / 16)?;
                self.copied(env.iter().find(|(k, _)| *k == raw).map(|(_, v)| v)?)
            }
            "parenthesized_expression" => self.eval(n.named_child(0)?, env, depth + 1),
            "unary_expression" => {
                let arg = self.eval(n.field("argument")?, env, depth + 1)?;
                let op = text(n.field("operator")?, self.source)?;
                let v = match op {
                    "-" => -arg.numeric(),
                    "+" => arg.numeric(),
                    "~" => f64::from(!js_i32(arg.numeric())),
                    _ => return None,
                };
                Some(Val {
                    value: Value::Number(v),
                    decoded: arg.decoded,
                })
            }
            "binary_expression" => {
                let a = self.eval(n.field("left")?, env, depth + 1)?;
                let b = self.eval(n.field("right")?, env, depth + 1)?;
                let op = text(n.field("operator")?, self.source)?;
                let decoded = a.decoded || b.decoded;
                if op == "+"
                    && (matches!(a.value, Value::String(_)) || matches!(b.value, Value::String(_)))
                {
                    let (a, b) = (a.into_text(), b.into_text());
                    let len = a.len() + b.len();
                    // Copying is charged too, so a join chain stays linear.
                    if len > MAX_SOURCE {
                        return None;
                    }
                    self.spend(len / 64)?;
                    return Some(Val {
                        value: Value::String(a + &b),
                        decoded,
                    });
                }
                let (x, y) = (a.numeric(), b.numeric());
                let v = match op {
                    "+" => x + y,
                    "-" => x - y,
                    "*" => x * y,
                    "/" => x / y,
                    "%" => x % y,
                    "^" => f64::from(js_i32(x) ^ js_i32(y)),
                    "&" => f64::from(js_i32(x) & js_i32(y)),
                    "|" => f64::from(js_i32(x) | js_i32(y)),
                    "<<" => f64::from(js_i32(x).wrapping_shl(js_i32(y).cast_unsigned() & 31)),
                    ">>" => f64::from(js_i32(x).wrapping_shr(js_i32(y).cast_unsigned() & 31)),
                    _ => return None,
                };
                Some(Val {
                    value: Value::Number(v),
                    decoded,
                })
            }
            "member_expression" | "subscript_expression" => {
                let (object, key) = self.member_value(n, env, depth + 1)?;
                let name = text(object, self.source)?;
                if bound(name) {
                    return None;
                }
                self.copied(self.object(name, object.start_byte())?.fields.get(&key)?)
            }
            "call_expression" => {
                let function = n.field("function")?;
                if kind(function) != "identifier" {
                    return None;
                }
                let name = text(function, self.source)?;
                if bound(name) {
                    return None;
                }
                let at = function.start_byte();
                let mut args = Vec::new();
                let arguments = n.field("arguments")?;
                self.spend(arguments.child_count() as usize / 16)?;
                for a in children(arguments) {
                    args.push(self.eval(a, env, depth + 1)?);
                }
                // A checksum can mix plain Base64 and RC4 lookups into the
                // same rotated table. Resolve the actual callee while keeping
                // the selected table and all lexical-binding checks.
                let active_table = self.decoders.get(self.active).map(|d| d.table);
                let declaration = self.scopes.declaration(name, at);
                let d = declaration
                    .and_then(|declaration| self.decoder(declaration))
                    .filter(|d| {
                        Some(d.table) == active_table
                            && covers(d.visible, at)
                            && at >= d.available_at
                    });
                if let Some(d) = d {
                    let index = args.first()?.numeric() - d.offset;
                    if !index.is_finite() || index < 0. || index.fract() != 0. {
                        return None;
                    }
                    let table = self.tables.get(d.table)?;
                    if index >= table.strings.len() as f64 {
                        return None;
                    }
                    #[expect(
                        clippy::cast_possible_truncation,
                        clippy::cast_sign_loss,
                        reason = "a non-negative integer below the table length"
                    )]
                    let index = index as usize;
                    let strings = if d.plain {
                        &table.strings
                    } else {
                        table.base64_strings.as_ref()?
                    };
                    let cipher = strings.get((index + self.rotation) % strings.len())?;
                    self.spend(cipher.len() / 64)?;
                    let value = if d.rc4 {
                        rc4(cipher, &args.get(1)?.text())?
                    } else {
                        cipher.clone()
                    };
                    return Some(Val {
                        value: Value::String(value),
                        decoded: true,
                    });
                }
                if name == "parseInt" {
                    if args.len() != 1 || self.scopes.bound(name, at) {
                        return None;
                    }
                    let a = args.first()?;
                    return Some(Val {
                        value: Value::Number(parse_int(&a.text())),
                        decoded: a.decoded,
                    });
                }
                let p = self
                    .proxies
                    .get(*self.proxies_at.get(&declaration?)?)
                    .filter(|p| covers(p.visible, at))?;
                if args.len() != p.parameters.len() {
                    return None;
                }
                let env: Vec<_> = p.parameters.iter().map(String::as_str).zip(args).collect();
                self.eval(p.result, &env, depth + 1)
            }
            _ => None,
        }
    }
}
/// The nodes of `all`, a preorder walk and so sorted by start, that start
/// within `span`: a contiguous run found by binary search.
fn starting_within<'n, 'a>(all: &'n [Node<'a>], span: Span) -> &'n [Node<'a>] {
    let from = all.partition_point(|n| n.start_byte() < span.0);
    let to = all.partition_point(|n| n.start_byte() < span.1);
    all.get(from..to).unwrap_or_default()
}
#[cfg(test)]
fn nodes(root: Node<'_>) -> Option<Vec<Node<'_>>> {
    index(root).map(|(nodes, _)| nodes.all)
}
/// The identifiers a binding or assignment pattern declares or writes.
/// Default values, computed keys and property targets (`[o[k]] = v`) are
/// read, not bound.
fn pattern_bindings(pattern: Node<'_>) -> Option<Vec<Node<'_>>> {
    let mut out = Vec::new();
    let mut pending = vec![pattern];
    while let Some(n) = pending.pop() {
        if out.len() + pending.len() > MAX_NODES {
            return None;
        }
        match kind(n) {
            "identifier" | "shorthand_property_identifier_pattern" => out.push(n),
            "assignment_pattern" | "object_assignment_pattern" => {
                pending.extend(n.field("left"));
            }
            "pair_pattern" => pending.extend(n.field("value")),
            "member_expression" | "subscript_expression" => {}
            _ => {
                let mut cursor = n.walk();
                pending.extend(n.children(&mut cursor));
            }
        }
    }
    Some(out)
}
fn declaration(n: Node<'_>) -> Option<(Node<'_>, Node<'_>)> {
    if kind(n) != "variable_declarator" {
        return None;
    }
    Some((n.field("name")?, n.field("value")?))
}
/// The self-redefining reader `function D(a, b) { const t = T(); return D =
/// function (i, k) { ... }, D(a, b); }`: its table read, the replacement
/// reader, and the start of the redefinition. The first call forwards the
/// parameters unchanged, so every call behaves as the replacement does.
fn lazy_reader<'a>(
    name: &str,
    parameters: &[String],
    statements: &[Node<'a>],
    source: &str,
) -> Option<(Node<'a>, Node<'a>, usize)> {
    let &[read, result] = statements else {
        return None;
    };
    if !matches!(kind(read), "lexical_declaration" | "variable_declaration")
        || kind(result) != "return_statement"
        || parameters.is_empty()
    {
        return None;
    }
    let sequence = unwrap(result.named_child(0)?);
    if kind(sequence) != "sequence_expression" {
        return None;
    }
    let &[assignment, call] = children(sequence).as_slice() else {
        return None;
    };
    let (assignment, call) = (unwrap(assignment), unwrap(call));
    let reader = unwrap(assignment.field("right")?);
    if kind(assignment) != "assignment_expression"
        || text(assignment.field("left")?, source) != Some(name)
        || kind(reader) != "function_expression"
        || reader.field("name").is_some()
        || text(reader, source)?.trim_start().starts_with("async")
        || kind(call) != "call_expression"
        || text(call.field("function")?, source) != Some(name)
    {
        return None;
    }
    let forwarded = children(call.field("arguments")?);
    if forwarded.len() != parameters.len()
        || !forwarded
            .iter()
            .zip(parameters)
            .all(|(a, p)| kind(*a) == "identifier" && text(*a, source) == Some(p.as_str()))
    {
        return None;
    }
    Some((read, reader, assignment.start_byte()))
}
fn is_function(n: Node<'_>) -> bool {
    matches!(kind(n), "function_declaration" | "function_expression")
}
fn function_name(n: Node<'_>, source: &str) -> Option<String> {
    Some(text(n.field("name")?, source)?.to_owned())
}

/// Whether `source` spells a self-caching producer's tail, `T = function ()
/// { return a; }; return T();`, in one linear scan. This rejects ordinary
/// sources before the syntax-tree walk.
fn producer_text(source: &str) -> bool {
    let bytes = source.as_bytes();
    memchr::memmem::find_iter(bytes, b"function").any(|at| producer_at(bytes, at))
}
fn producer_at(bytes: &[u8], at: usize) -> bool {
    const MAX_NAME: usize = 256;
    let ident = |c: u8| c.is_ascii_alphanumeric() || c == b'_' || c == b'$';
    let space = |i: &mut usize| {
        while bytes.get(*i).is_some_and(u8::is_ascii_whitespace) {
            *i += 1;
        }
    };
    let byte = |i: &mut usize, want: u8| {
        space(i);
        let found = bytes.get(*i) == Some(&want);
        *i += usize::from(found);
        found
    };
    let word = |i: &mut usize, want: &[u8]| {
        space(i);
        let found = bytes.get(*i..).is_some_and(|rest| rest.starts_with(want))
            && !bytes.get(*i + want.len()).copied().is_some_and(ident);
        if found {
            *i += want.len();
        }
        found
    };
    let name = |i: &mut usize| {
        space(i);
        let start = *i;
        while *i - start <= MAX_NAME && bytes.get(*i).copied().is_some_and(ident) {
            *i += 1;
        }
        (start < *i && *i - start <= MAX_NAME)
            .then(|| bytes.get(start..*i))
            .flatten()
    };
    // Backwards over `T =`.
    let mut end = at;
    while end > 0 && bytes.get(end - 1).is_some_and(u8::is_ascii_whitespace) {
        end -= 1;
    }
    if end == 0 || bytes.get(end - 1) != Some(&b'=') {
        return false;
    }
    end -= 1;
    while end > 0 && bytes.get(end - 1).is_some_and(u8::is_ascii_whitespace) {
        end -= 1;
    }
    let mut start = end;
    while start > 0 && end - start < MAX_NAME && bytes.get(start - 1).copied().is_some_and(ident) {
        start -= 1;
    }
    let Some(producer) = bytes.get(start..end).filter(|n| !n.is_empty()) else {
        return false;
    };
    let mut i = at + b"function".len();
    if !(byte(&mut i, b'(')
        && byte(&mut i, b')')
        && byte(&mut i, b'{')
        && word(&mut i, b"return")
        && name(&mut i).is_some())
    {
        return false;
    }
    byte(&mut i, b';');
    if !byte(&mut i, b'}') {
        return false;
    }
    let _ = byte(&mut i, b';') || byte(&mut i, b',');
    word(&mut i, b"return")
        && name(&mut i) == Some(producer)
        && byte(&mut i, b'(')
        && byte(&mut i, b')')
}
/// The string tables held by self-caching producers, `function T() { const
/// a = ['...', ...]; T = function () { return a; }; return T(); }`.
fn tables<'a>(all: &[Node<'a>], parents: &Parents<'a>, source: &str) -> Vec<Table> {
    let mut out = Vec::new();
    for &f in all.iter().filter(|n| is_function(**n)) {
        let Some(body) = f.field("body").map(children) else {
            continue;
        };
        let Some(&first) = body.first() else {
            continue;
        };
        let &[declarator] = children(first).as_slice() else {
            continue;
        };
        let Some((name, value)) = declaration(declarator) else {
            continue;
        };
        if kind(value) != "array" || value.named_child_count() < 20 {
            continue;
        }
        let entries = children(value);
        if !(20..=MAX_TABLE).contains(&entries.len()) {
            continue;
        }
        let (Some(fn_name), Some(binding)) = (function_name(f, source), f.field("name")) else {
            continue;
        };
        if !table_producer(f, name, source) {
            continue;
        }
        let strings: Option<Vec<_>> = entries.iter().map(|e| raw_string(*e, source)).collect();
        if let Some(strings) = strings
            && strings.iter().map(String::len).sum::<usize>() <= MAX_SOURCE
        {
            let base64_strings = strings.iter().map(|s| base64_text(s)).collect();
            out.push(Table {
                binding: binding.start_byte(),
                visible: visible_scope(parents, f),
                function: (f.start_byte(), f.end_byte()),
                name: fn_name,
                scope: scope(parents, f),
                strings,
                base64_strings,
            });
            if out.len() > 8 {
                return Vec::new();
            }
        }
    }
    out
}
/// Whether [`decode`] could accept `source`: its textual gates, in one
/// linear scan, so a caller can skip parsing a source it would reject.
pub(crate) fn worth_parsing(source: &str) -> bool {
    source.len() <= MAX_SOURCE
        && source.contains("parseInt")
        && source.contains("push")
        && source.contains("shift")
        && producer_text(source)
}
/// An additional source view of a JavaScript or TypeScript `source` (at
/// most 4 MiB, parsed into `tree`) with constant calls through a recognized
/// checksum-rotated string-table decoder replaced by their strings, when
/// the rotation is proved.
#[must_use]
pub fn decode(source: &str, tree: &Tree) -> Option<String> {
    if !worth_parsing(source) {
        return None;
    }
    if *tree.language() != *JAVASCRIPT {
        return None;
    }
    let (nodes, parents) = index(tree.root_node())?;
    let all = nodes.all.as_slice();
    // The table producer is the structural gate: everything after it costs
    // much more than this walk, so ordinary sources stop here.
    let tables = tables(&nodes.functions, &parents, source);
    if tables.is_empty() || tables.len() > 8 {
        return None;
    }
    let mut bindings: HashMap<&str, Vec<Binding>> = HashMap::new();
    for &n in nodes.declarators.iter().chain(&nodes.functions) {
        if matches!(kind(n), "variable_declarator" | "function_declaration")
            && let Some(name) = n.field("name")
        {
            let scope = visible_scope(&parents, n);
            for binding in &pattern_bindings(name)? {
                if let Some(name) = text(*binding, source) {
                    bindings.entry(name).or_default().push(Binding {
                        scope,
                        declaration: binding.start_byte(),
                    });
                }
            }
        }
        if scope_function(n)
            && let Some(parameters) = n.field("parameters").or_else(|| n.field("parameter"))
        {
            for binding in &pattern_bindings(parameters)? {
                if let Some(name) = text(*binding, source) {
                    bindings.entry(name).or_default().push(Binding {
                        scope: (n.start_byte(), n.end_byte()),
                        declaration: binding.start_byte(),
                    });
                }
            }
        }
    }
    let mut ctx = Context {
        source,
        scopes: Scopes::new(&nodes.scoping, parents, &bindings, source),
        tables,
        objects: Vec::new(),
        proxies: Vec::new(),
        objects_at: IdMap::default(),
        proxies_at: IdMap::default(),
        decoders_at: IdMap::default(),
        decoders: Vec::new(),
        active: 0,
        rotation: 0,
        fuel: Cell::new(MAX_FUEL),
    };
    for &n in &nodes.declarators {
        if let Some((name, value)) = declaration(n) {
            if kind(value) == "object" {
                let fields = children(value);
                if fields.is_empty() || fields.len() > 512 {
                    continue;
                }
                let mut out = HashMap::new();
                let mut valid = true;
                for p in fields {
                    let Some(k) = p.field("key") else {
                        valid = false;
                        break;
                    };
                    let Some(v) = p.field("value").and_then(|v| ctx.eval(v, &[], 0)) else {
                        valid = false;
                        break;
                    };
                    let Some(key) = property_key(k, source) else {
                        valid = false;
                        break;
                    };
                    out.insert(key, v);
                }
                if valid && let Some(name) = text(name, source) {
                    ctx.objects.push(Object {
                        visible: visible_scope(&ctx.scopes.parents, n),
                        declaration: n
                            .field("name")
                            .map_or(n.start_byte(), |name| name.start_byte()),
                        name: name.to_owned(),
                        scope: scope(&ctx.scopes.parents, n),
                        fields: out,
                        forwards: HashMap::new(),
                    });
                }
            }
        }
    }
    ctx.objects
        .retain(|o| immutable_object(o, &ctx.scopes, source));
    if ctx.objects.len() > 4096 {
        return None;
    }
    ctx.index();
    // Searched once: the source is up to 4 MiB and readers are many.
    let uri_decoding = source.contains("decodeURIComponent");
    for &f in nodes.functions.iter().filter(|n| is_function(**n)) {
        let Some(name) = function_name(f, source) else {
            continue;
        };
        let Some(body) = f.field("body") else {
            continue;
        };
        let statements = children(body);
        let parameters: Vec<_> = f
            .field("parameters")
            .map(children)
            .unwrap_or_default()
            .into_iter()
            .filter_map(|p| {
                (kind(p) == "identifier")
                    .then(|| text(p, source).map(str::to_owned))
                    .flatten()
            })
            .collect();
        if statements.len() <= 2
            && let Some(last) = statements.last()
            && kind(*last) == "return_statement"
            && let Some(result) = last.named_child(0)
            && kind(result) == "call_expression"
        {
            let declarations = statements.split_last().map_or(&[][..], |(_, rest)| rest);
            let safe = declarations.iter().all(|d| {
                children(*d).into_iter().all(|v| {
                    declaration(v).is_some_and(|(name, value)| {
                        kind(value) == "object" && ctx.objects_at.contains_key(&name.start_byte())
                    })
                })
            });
            if safe {
                let binding = f.field("name")?.start_byte();
                ctx.proxies_at.insert(binding, ctx.proxies.len());
                ctx.proxies.push(Proxy {
                    binding,
                    visible: visible_scope(&ctx.scopes.parents, f),
                    parameters: parameters.clone(),
                    result,
                });
            }
        }
        // Flat readers adjust the index first; self-redefining readers read
        // the table once and replace themselves with the adjusting reader.
        let lazy = lazy_reader(&name, &parameters, &statements, source);
        let (reader_parameters, read, reader_statements, self_write) = match &lazy {
            Some((read, reader, write)) => (
                reader
                    .field("parameters")
                    .map(children)
                    .unwrap_or_default()
                    .into_iter()
                    .filter_map(|p| {
                        (kind(p) == "identifier")
                            .then(|| text(p, source).map(str::to_owned))
                            .flatten()
                    })
                    .collect(),
                *read,
                reader.field("body").map(children).unwrap_or_default(),
                Some(*write),
            ),
            None => {
                let Some((&adjust, rest)) = statements.split_first() else {
                    continue;
                };
                let Some((&read, rest)) = rest.split_first() else {
                    continue;
                };
                let mut flat = vec![adjust];
                flat.extend_from_slice(rest);
                (parameters.clone(), read, flat, None)
            }
        };
        let (Some(index_name), &[adjust, lookup_statement, ref tail @ ..]) =
            (reader_parameters.first(), reader_statements.as_slice())
        else {
            continue;
        };
        let Some(assignment) = adjust.named_child(0) else {
            continue;
        };
        if kind(assignment) != "assignment_expression" {
            continue;
        }
        let Some(left) = assignment.field("left") else {
            continue;
        };
        if text(left, source) != Some(index_name.as_str()) {
            continue;
        }
        let Some(right) = assignment.field("right") else {
            continue;
        };
        if kind(right) != "binary_expression"
            || right.field("operator").and_then(|n| text(n, source)) != Some("-")
            || right.field("left").and_then(|n| text(n, source)) != Some(index_name.as_str())
        {
            continue;
        }
        let Some(offset) = right
            .field("right")
            .and_then(|n| ctx.eval(n, &[], 0))
            .map(|v| v.numeric())
        else {
            continue;
        };
        if !offset.is_finite() {
            continue;
        }
        let Some((table_binding, table_call)) = read.named_child(0).and_then(declaration) else {
            continue;
        };
        if kind(table_call) != "call_expression" {
            continue;
        }
        let Some(table_fn) = table_call.field("function").and_then(|n| text(n, source)) else {
            continue;
        };
        let Some(table) = ctx.tables.iter().position(|t| {
            t.name == table_fn
                && covers(t.visible, f.start_byte())
                && ctx.resolves(table_fn, table_call.start_byte(), t.binding)
        }) else {
            continue;
        };
        let Some((_, lookup)) = lookup_statement.named_child(0).and_then(declaration) else {
            continue;
        };
        if kind(lookup) != "subscript_expression"
            || lookup.field("object").and_then(|n| text(n, source)) != text(table_binding, source)
            || lookup.field("index").and_then(|n| text(n, source)) != Some(index_name.as_str())
        {
            continue;
        }
        let Some(raw) = text(f, source) else {
            continue;
        };
        let inside = starting_within(all, (f.start_byte(), f.end_byte()));
        // Readers may nest, and what follows reads each one whole.
        if ctx.spend(raw.len() / 64 + inside.len() / 8).is_none() {
            tracing::debug!(at = f.start_byte(), "string table readers too large");
            return None;
        }
        let encoded = uri_decoding
            && raw.contains(ALPHABET)
            && raw.contains("fromCharCode")
            && raw.contains("indexOf")
            && raw.contains("charAt");
        // Plain table readers must consist solely of the index adjustment,
        // table read, lookup, and return. This rules out arbitrary transforms.
        let plain = !encoded;
        if plain
            && !(matches!(tail, &[result]
                if kind(result) == "return_statement"
                    && result.named_child(0).and_then(|n| text(n, source))
                        == lookup_statement
                            .named_child(0)
                            .and_then(declaration)
                            .and_then(|(name, _)| text(name, source)))
                && children(read).len() == 1
                && children(lookup_statement).len() == 1
                && table_call
                    .field("arguments")
                    .is_some_and(|args| children(args).is_empty()))
        {
            continue;
        }
        if encoded
            && ctx
                .tables
                .get(table)
                .is_none_or(|t| t.base64_strings.is_none())
        {
            continue;
        }
        let table_object = Object {
            visible: (f.start_byte(), f.end_byte()),
            declaration: table_binding.start_byte(),
            name: text(table_binding, source)?.to_owned(),
            scope: (f.start_byte(), f.end_byte()),
            fields: HashMap::new(),
            forwards: HashMap::new(),
        };
        if !immutable_object(&table_object, &ctx.scopes, source)
            || inside.iter().any(|n| {
                kind(*n) == "call_expression"
                    && n.field("function")
                        .and_then(|n| member(n, source))
                        .is_some_and(|(receiver, _)| {
                            text(receiver, source) == Some(table_object.name.as_str())
                                && ctx.scopes.may_resolve(
                                    &table_object.name,
                                    receiver.start_byte(),
                                    table_object.declaration,
                                )
                        })
            })
        {
            continue;
        }
        let rc4 = raw.contains('^')
            && raw.contains("charCodeAt")
            && inside.iter().any(|n| {
                kind(*n) == "binary_expression"
                    && n.field("operator").and_then(|op| text(op, source)) == Some("%")
                    && n.field("right")
                        .and_then(|right| ctx.eval(right, &[], 0))
                        .is_some_and(|v| v.numeric().to_bits() == 256f64.to_bits())
            });
        if !rc4 || reader_parameters.len() >= 2 {
            let binding = f.field("name")?.start_byte();
            ctx.decoders_at.insert(binding, ctx.decoders.len());
            ctx.decoders.push(Decoder {
                binding,
                visible: visible_scope(&ctx.scopes.parents, f),
                function: (f.start_byte(), f.end_byte()),
                producer_call: (table_call.start_byte(), table_call.end_byte()),
                table,
                offset,
                rc4,
                plain,
                alias_value: None,
                available_at: 0,
                self_write,
            });
        }
    }
    let writes = write_nodes(&nodes.writes, &ctx.scopes, source)?;
    ctx.proxies
        .retain(|p| !identifier_writes(&writes, p.visible, p.binding, None));
    ctx.decoders
        .retain(|d| !identifier_writes(&writes, d.visible, d.binding, d.self_write));
    if ctx.decoders.len() > 8 || ctx.proxies.len() > 4096 {
        return None;
    }
    ctx.index();
    // Follow `const` and never-written `var` aliases, each from its own
    // declaration on. Each alias is audited below as another decoder: passing
    // it to unknown code is still an escape.
    let candidates: Vec<_> = nodes
        .declarators
        .iter()
        .copied()
        .filter(|n| declaration(*n).is_some_and(|(_, value)| kind(value) == "identifier"))
        .collect();
    for _ in 0..8 {
        let mut changed = false;
        for &node in &candidates {
            let Some((name, value)) = declaration(node) else {
                continue;
            };
            if !ctx.scopes.parent(node).is_some_and(|p| {
                kind(p) == "variable_declaration"
                    || (kind(p) == "lexical_declaration"
                        && text(p, source).is_some_and(|s| s.trim_start().starts_with("const ")))
            }) || ctx.decoders_at.contains_key(&name.start_byte())
            {
                continue;
            }
            let Some(target_name) = text(value, source) else {
                continue;
            };
            let target = ctx
                .scopes
                .declaration(target_name, value.start_byte())
                .and_then(|declaration| ctx.decoder(declaration))
                .filter(|d| {
                    covers(d.visible, value.start_byte()) && value.start_byte() >= d.available_at
                });
            if let Some(target) = target.cloned() {
                let mut alias = target;
                alias.binding = name.start_byte();
                alias.visible = visible_scope(&ctx.scopes.parents, node);
                alias.alias_value = Some((value.start_byte(), value.end_byte()));
                alias.available_at = node.end_byte();
                alias.self_write = None;
                if !identifier_writes(&writes, alias.visible, alias.binding, None) {
                    ctx.decoders_at.insert(alias.binding, ctx.decoders.len());
                    ctx.decoders.push(alias);
                    changed = true;
                    if ctx.decoders.len() > MAX_DECODERS {
                        return None;
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }
    let mut attempts = 0;
    // Aliases share their decoder's table: try each table once.
    let mut tried = std::collections::HashSet::new();
    for active in 0..ctx.decoders.len() {
        ctx.active = active;
        let Some(table_index) = ctx.decoders.get(active).map(|d| d.table) else {
            continue;
        };
        if !tried.insert(table_index) {
            continue;
        }
        let Some(table_name) = ctx.tables.get(table_index).map(|t| t.name.clone()) else {
            continue;
        };
        for &call in nodes
            .expressions
            .iter()
            .filter(|n| kind(**n) == "call_expression")
        {
            let Some(function) = call.field("function") else {
                continue;
            };
            let mut function = function;
            while kind(function) == "parenthesized_expression" {
                let Some(n) = function.named_child(0) else {
                    break;
                };
                function = n;
            }
            if !is_function(function) {
                continue;
            }
            let Some(args) = call.field("arguments").map(children) else {
                continue;
            };
            let &[table_arg, target_arg] = args.as_slice() else {
                continue;
            };
            if text(table_arg, source) != Some(table_name.as_str()) {
                continue;
            }
            let Some(table) = ctx.tables.get(table_index) else {
                continue;
            };
            if !ctx.resolves(&table.name, table_arg.start_byte(), table.binding) {
                continue;
            }
            // The loop compares with `===`: a string target never matches.
            let Some(Val {
                value: Value::Number(target),
                ..
            }) = ctx.eval(target_arg, &[], 0)
            else {
                continue;
            };
            if !target.is_finite() {
                continue;
            }
            attempts += 1;
            if attempts > 16 || ctx.fuel.get() == 0 {
                return None;
            }
            let Some(parameters) = function.field("parameters").map(children) else {
                continue;
            };
            let &[_, local] = parameters.as_slice() else {
                continue;
            };
            let Some(local) = text(local, source) else {
                continue;
            };
            let Some(body) = function.field("body") else {
                continue;
            };
            let inside: Vec<_> = starting_within(all, (body.start_byte(), body.end_byte()))
                .iter()
                .copied()
                .filter(|n| n.end_byte() <= body.end_byte())
                .collect();
            // The first declaration of each name, for the checksum lookup.
            let mut declared = HashMap::new();
            for n in &inside {
                if let Some((name, value)) = declaration(*n)
                    && let Some(name) = text(name, source)
                {
                    declared.entry(name).or_insert(value);
                }
            }
            // Require the characteristic array rotation, rather than finding an
            // arbitrary checksum coincidence elsewhere in the program.
            let rotates = inside.iter().any(|n| {
                kind(*n) == "call_expression"
                    && n.field("function")
                        .and_then(|f| member(f, source))
                        .is_some_and(|(receiver, key)| {
                            key == "push"
                                && n.field("arguments")
                                    .and_then(|a| a.named_child(0))
                                    .is_some_and(|a| {
                                        kind(a) == "call_expression"
                                            && a.field("function")
                                                .and_then(|f| member(f, source))
                                                .is_some_and(|(r, k)| {
                                                    k == "shift"
                                                        && text(r, source) == text(receiver, source)
                                                })
                                    })
                        })
            });
            if !rotates || !inside.iter().any(|n| kind(*n) == "while_statement") {
                continue;
            }
            let Some((exit, computed)) = rotation_shape(&ctx, function) else {
                continue;
            };
            for condition in inside.iter().filter(|n| kind(**n) == "binary_expression") {
                if (condition.start_byte(), condition.end_byte()) != exit
                    || condition.field("operator").and_then(|n| text(n, source)) != Some("===")
                    || condition.field("right").and_then(|n| text(n, source)) != Some(local)
                {
                    continue;
                }
                let Some(check_name) = condition.field("left").and_then(|n| text(n, source)) else {
                    continue;
                };
                let Some(&checksum) = declared.get(check_name) else {
                    continue;
                };
                if (checksum.start_byte(), checksum.end_byte()) != computed {
                    continue;
                }
                let Some(region) =
                    table_reference_region(&ctx, &nodes, (call.start_byte(), call.end_byte()))
                else {
                    continue;
                };
                let rotations = ctx.tables.get(table_index).map_or(0, |t| t.strings.len());
                for rotation in 0..rotations {
                    ctx.rotation = rotation;
                    // JavaScript stops at the first rotation whose checksum is
                    // `=== target`. One this reducer cannot evaluate may be
                    // that one, so the search ends there rather than proving
                    // a later, wrong rotation.
                    let Some(checksum) = ctx.eval(checksum, &[], 0) else {
                        break;
                    };
                    #[expect(clippy::float_cmp, reason = "JavaScript === compares numbers exactly")]
                    let proved = matches!(checksum.value, Value::Number(n) if n == target);
                    if proved {
                        // The proof spent its own budget; rendering gets one.
                        ctx.fuel.set(MAX_FUEL);
                        add_literal_objects(&mut ctx, &nodes.declarators);
                        let mut replacements = Vec::new();
                        let mut end = 0;
                        let mut added = 0usize;
                        for &n in &nodes.expressions {
                            if n.start_byte() < end
                                || !region.allows(&ctx.scopes.parents, n)
                                || covers(
                                    (function.start_byte(), function.end_byte()),
                                    n.start_byte(),
                                )
                                || !matches!(
                                    kind(n),
                                    "call_expression"
                                        | "binary_expression"
                                        | "member_expression"
                                        | "subscript_expression"
                                )
                            {
                                continue;
                            }
                            if let Some(value) = render_reduced(&ctx, n, 0) {
                                end = n.end_byte();
                                // Repeated lookups of one long string would
                                // otherwise multiply it without bound.
                                added += value.len();
                                if added > MAX_SOURCE {
                                    return None;
                                }
                                replacements.push((n.byte_range(), value));
                            }
                        }
                        if replacements.len() < 3 {
                            return None;
                        }
                        // Ranges ascend and never overlap: splice front to
                        // back, as one replace per edit would be quadratic.
                        let mut out = String::with_capacity(source.len() + added);
                        let mut at = 0;
                        for (range, value) in replacements {
                            out.push_str(source.get(at..range.start)?);
                            out.push_str(&value);
                            at = range.end;
                        }
                        out.push_str(source.get(at..)?);
                        return Some(out);
                    }
                }
            }
        }
    }
    None
}

#[cfg(test)]
#[allow(
    clippy::expect_used,
    reason = "failed fixture reductions should fail the test"
)]
mod tests;

#[cfg(test)]
mod cost_tests {
    use super::decode;

    /// A reducible source with `rotator` at the start of its rotation loop's
    /// function and `rest` at the end.
    fn reduce(rotator: &str, rest: &str) -> Option<String> {
        let entries: String = (0..17).map(|i| format!(", 'x{i}'")).collect();
        let source = format!(
            "function table() {{ const values = ['11a', '22b', 'Chrome'{entries}];
  table = function() {{ return values; }}; return table(); }}
function decode(i) {{ i = i - 16; const values = table(); let value = values[i]; return value; }}
(function(t, expected) {{ {rotator} const values = t();
  while (!![]) {{ try {{ const result = parseInt(decode(16)); if (result === expected) break;
  else values.push(values.shift()); }} catch (e) {{ values.push(values.shift()); }} }}
}})(table, 22);
console.log(decode(17), decode(18), decode(19)); {rest}"
        );
        decode(&source, &crate::script::javascript(&source)?)
    }

    #[test]
    fn long_literals_and_reused_names_cost_what_they_read() {
        // Doubling proxies over one long literal, which each leaf decodes.
        let mut proxies = format!(
            "function p0(){{return parseInt('{}')}}",
            "\\x41".repeat(5000)
        );
        for i in 1..20 {
            let below = i - 1;
            proxies += &format!("function p{i}(){{return parseInt(p{below}()+p{below}())}}");
        }
        let out = reduce("", &proxies).unwrap();
        assert!(out.contains("console.log(\"Chrome\", \"x0\", \"x1\")"));
        // Proxies and writes that share a name but not a scope.
        let same = "{function p(){return decode(17)}let q=p();q=1}".repeat(1000);
        assert!(reduce("", &same).is_some_and(|out| out.contains("let q=\"Chrome\"")));
    }

    #[test]
    fn the_rotation_loop_is_read_once_per_function() {
        // Comparisons inside a proxied object, each like the loop's own.
        let fields: String = (0..400)
            .map(|i| format!("const o{i} = {{ a: 1 }};"))
            .collect();
        assert!(reduce(&fields, "").is_some());
        let decoys = format!(
            "{fields} const values2 = () => {{ {} }};",
            "result === expected;".repeat(1000)
        );
        assert!(reduce(&decoys, "").is_none());
    }

    #[test]
    fn nested_readers_are_not_searched_whole() {
        let depth = 2000;
        let nested = format!(
            "var u = 'decodeURIComponent'; {}'{}'{}",
            "function a(b) { c; d; ".repeat(depth),
            super::ALPHABET,
            "}".repeat(depth)
        );
        assert!(reduce("", &nested).is_some());
    }
}
