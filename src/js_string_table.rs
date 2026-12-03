//! Bounded reduction of checksum-rotated JavaScript literal tables.
//!
//! This recognizes the table decoder, proves its rotation checksum, and reduces
//! only constant calls through side-effect-free numeric proxies. It never runs
//! JavaScript, follows imports, or substitutes dynamic call arguments. The host
//! remains analyzed separately; the result is an additional decoded source view.
use base64::{Engine as _, engine::general_purpose::STANDARD_NO_PAD};
use std::{cell::Cell, collections::HashMap};
use tree_sitter::{Node, Tree};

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
    fn numeric(&self) -> f64 {
        match &self.value {
            Value::Number(n) => *n,
            Value::String(s) => {
                let s = s.trim();
                if s.is_empty() {
                    return 0.;
                }
                for (prefixes, radix) in [(["0x", "0X"], 16), (["0o", "0O"], 8), (["0b", "0B"], 2)]
                {
                    if prefixes.iter().any(|prefix| s.starts_with(prefix)) {
                        return u64::from_str_radix(&s[2..], radix).map_or(f64::NAN, |n| n as f64);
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
    fn text(&self) -> String {
        match &self.value {
            Value::String(s) => s.clone(),
            Value::Number(n) => n.to_string(),
        }
    }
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
    name: String,
    scope: Span,
    parameters: Vec<String>,
    result: Node<'a>,
}
#[derive(Clone)]
struct Decoder {
    binding: usize,
    visible: Span,
    function: Span,
    producer_call: Span,
    name: String,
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
    references: HashMap<String, Vec<Node<'a>>>,
    bindings: HashMap<String, Vec<Binding>>,
    tables: Vec<Table>,
    objects: Vec<Object>,
    proxies: Vec<Proxy<'a>>,
    decoders: Vec<Decoder>,
    /// Positions in `proxies` and `decoders`, by name.
    proxy_names: HashMap<String, Vec<usize>>,
    decoder_names: HashMap<String, Vec<usize>>,
    active: usize,
    rotation: usize,
    fuel: Cell<usize>,
}
fn text<'a>(n: Node<'_>, s: &'a str) -> Option<&'a str> {
    s.get(n.byte_range())
}
fn children(n: Node<'_>) -> Vec<Node<'_>> {
    let mut c = n.walk();
    n.named_children(&mut c)
        .filter(|n| n.kind() != "comment")
        .collect()
}
fn scope_function(n: Node<'_>) -> bool {
    matches!(
        n.kind(),
        "function_declaration"
            | "function_expression"
            | "arrow_function"
            | "generator_function"
            | "generator_function_declaration"
    )
}
fn scope(mut n: Node<'_>) -> Span {
    while let Some(p) = n.parent() {
        n = p;
        if scope_function(n) || n.kind() == "program" {
            return (n.start_byte(), n.end_byte());
        }
    }
    (0, usize::MAX)
}
fn covers(span: Span, at: usize) -> bool {
    span.0 <= at && at < span.1
}
fn raw_string(n: Node<'_>, source: &str) -> Option<String> {
    if !matches!(n.kind(), "string" | "string_literal") {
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
    if n.kind() == "member_expression" {
        Some((
            n.child_by_field_name("object")?,
            text(n.child_by_field_name("property")?, source)?.to_owned(),
        ))
    } else if n.kind() == "subscript_expression" {
        Some((
            n.child_by_field_name("object")?,
            raw_string(n.child_by_field_name("index")?, source)?,
        ))
    } else {
        None
    }
}
// Numeric proxy constants must not escape or be assigned through aliases.
fn immutable_object(
    object: &Object,
    references: &HashMap<String, Vec<Node<'_>>>,
    bindings: &HashMap<String, Vec<Binding>>,
    source: &str,
) -> bool {
    references
        .get(&object.name)
        .into_iter()
        .flatten()
        .filter(|n| {
            covers(object.scope, n.start_byte())
                && matches!(n.kind(), "identifier" | "shorthand_property_identifier")
                && text(**n, source) == Some(object.name.as_str())
                && may_resolve_at(bindings, &object.name, n.start_byte(), object.declaration)
        })
        .all(|n| {
            if shadowed_parameter(*n, object, source) {
                return true;
            }
            if n.start_byte() == object.declaration {
                return true;
            }
            let Some(parent) = n.parent() else {
                return false;
            };
            if !matches!(parent.kind(), "member_expression" | "subscript_expression")
                || parent
                    .child_by_field_name("object")
                    .is_none_or(|o| o.byte_range() != n.byte_range())
            {
                return false;
            }
            let mut ancestor = parent;
            while let Some(next) = ancestor.parent() {
                if next.start_byte() < object.scope.0 || next.end_byte() > object.scope.1 {
                    break;
                }
                let target = if matches!(
                    next.kind(),
                    "assignment_expression" | "augmented_assignment_expression"
                ) {
                    next.child_by_field_name("left")
                } else if next.kind() == "update_expression"
                    || (next.kind() == "unary_expression"
                        && next
                            .child_by_field_name("operator")
                            .and_then(|n| text(n, source))
                            == Some("delete"))
                {
                    next.child_by_field_name("argument")
                        .or_else(|| next.named_child(0))
                } else {
                    None
                };
                if target.is_some_and(|mut target| {
                    while matches!(
                        target.kind(),
                        "member_expression" | "subscript_expression" | "parenthesized_expression"
                    ) {
                        let Some(child) = target.child_by_field_name("object").or_else(|| {
                            (target.kind() == "parenthesized_expression")
                                .then(|| target.named_child(0))
                                .flatten()
                        }) else {
                            break;
                        };
                        target = child;
                    }
                    text(target, source) == Some(object.name.as_str())
                }) {
                    return false;
                }
                if next.kind().ends_with("statement") {
                    break;
                }
                ancestor = next;
            }
            true
        })
}

fn shadowed_parameter(mut n: Node<'_>, object: &Object, source: &str) -> bool {
    while let Some(p) = n.parent() {
        n = p;
        if (n.start_byte(), n.end_byte()) == object.scope {
            return false;
        }
        if (is_function(n) || n.kind() == "arrow_function")
            && n.child_by_field_name("parameters").is_some_and(|p| {
                children(p)
                    .iter()
                    .any(|n| text(*n, source) == Some(object.name.as_str()))
            })
        {
            return true;
        }
    }
    false
}
fn forward_arity(n: Node<'_>, source: &str) -> Option<usize> {
    if text(n, source)?.trim_start().starts_with("async") {
        return None;
    }
    if !is_function(n) && n.kind() != "arrow_function" {
        return None;
    }
    let parameters = children(n.child_by_field_name("parameters")?);
    if parameters.is_empty() || parameters.iter().any(|p| p.kind() != "identifier") {
        return None;
    }
    let names: std::collections::HashSet<_> =
        parameters.iter().filter_map(|n| text(*n, source)).collect();
    if names.len() != parameters.len() {
        return None;
    }
    let &[statement] = children(n.child_by_field_name("body")?).as_slice() else {
        return None;
    };
    if statement.kind() != "return_statement" {
        return None;
    }
    let call = statement.named_child(0)?;
    let (target, forwarded) = parameters.split_first()?;
    if call.kind() != "call_expression"
        || call
            .child_by_field_name("function")
            .and_then(|n| text(n, source))
            != text(*target, source)
    {
        return None;
    }
    let arguments = children(call.child_by_field_name("arguments")?);
    if arguments.len() != forwarded.len()
        || !arguments
            .iter()
            .zip(forwarded)
            .all(|(a, p)| a.kind() == "identifier" && text(*a, source) == text(*p, source))
    {
        return None;
    }
    Some(parameters.len())
}
fn add_literal_objects<'a>(ctx: &mut Context<'a>, all: &[Node<'a>]) {
    for &n in all {
        let Some((name, value)) = declaration(n) else {
            continue;
        };
        if value.kind() != "object"
            || ctx
                .objects
                .iter()
                .any(|o| o.declaration == name.start_byte())
        {
            continue;
        }
        let Some(name_text) = text(name, ctx.source) else {
            continue;
        };
        let mut object = Object {
            visible: visible_scope(n),
            declaration: name.start_byte(),
            name: name_text.to_owned(),
            scope: scope(n),
            fields: HashMap::new(),
            forwards: HashMap::new(),
        };
        for pair in children(value) {
            let (Some(key), Some(value)) = (
                pair.child_by_field_name("key"),
                pair.child_by_field_name("value"),
            ) else {
                continue;
            };
            let key =
                raw_string(key, ctx.source).or_else(|| text(key, ctx.source).map(str::to_owned));
            let Some(key) = key else {
                continue;
            };
            object.fields.remove(&key);
            object.forwards.remove(&key);
            if key == "__proto__" {
                continue;
            }
            if let Some(arity) = forward_arity(value, ctx.source) {
                object.forwards.insert(key, arity);
            } else if let Some(value) = ctx.eval(value, &HashMap::new(), 0) {
                object.fields.insert(key, value);
            }
        }
        if (!object.fields.is_empty() || !object.forwards.is_empty())
            && immutable_object(&object, &ctx.references, &ctx.bindings, ctx.source)
        {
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
    if let Some(value) = ctx.eval(n, &HashMap::new(), 0)
        && (value.decoded
            || matches!(
                n.kind(),
                "member_expression" | "subscript_expression" | "binary_expression"
            ))
        && let Value::String(value) = value.value
    {
        return serde_json::to_string(&value).ok();
    }
    if n.kind() == "call_expression" {
        let function = n.child_by_field_name("function")?;
        let (receiver, key) = ctx.member_value(function, &HashMap::new(), 0)?;
        let object = ctx
            .objects
            .iter()
            .filter(|o| {
                Some(o.name.as_str()) == text(receiver, ctx.source)
                    && covers(o.visible, n.start_byte())
                    && ctx.resolves(&o.name, n.start_byte(), o.declaration)
            })
            .min_by_key(|o| o.visible.1 - o.visible.0)?;
        let arity = *object.forwards.get(&key)?;
        let arguments = children(n.child_by_field_name("arguments")?);
        let (&callee, rest) = arguments.split_first()?;
        if arguments.len() != arity
            || callee.kind() != "identifier"
            || text(callee, ctx.source) == Some("eval")
            || arguments.iter().any(|n| n.kind() == "spread_element")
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
    let mut out = text(n, ctx.source)?.to_owned();
    for child in children(n).into_iter().rev() {
        let value = render_children(ctx, child, depth + 1)?;
        if Some(value.as_str()) != text(child, ctx.source) {
            out.replace_range(
                child.start_byte() - n.start_byte()..child.end_byte() - n.start_byte(),
                &value,
            );
        }
    }
    Some(out)
}

fn unwrap(mut n: Node<'_>) -> Node<'_> {
    loop {
        if !matches!(
            n.kind(),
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
    let Some(name) = f.child_by_field_name("name").and_then(|n| text(n, source)) else {
        return false;
    };
    let Some(body) = f.child_by_field_name("body").map(children) else {
        return false;
    };
    let &[declaration, assignment, result] = body.as_slice() else {
        return false;
    };
    if !matches!(children(declaration).as_slice(), &[declarator]
        if declarator
            .child_by_field_name("name")
            .is_some_and(|n| n.byte_range() == binding.byte_range()))
    {
        return false;
    }
    let assigned = unwrap(assignment);
    if assigned.kind() != "assignment_expression"
        || assigned
            .child_by_field_name("left")
            .and_then(|n| text(n, source))
            != Some(name)
    {
        return false;
    }
    let Some(cache) = assigned.child_by_field_name("right") else {
        return false;
    };
    if !is_function(cache) {
        return false;
    }
    let Some(cache_body) = cache.child_by_field_name("body").map(children) else {
        return false;
    };
    if !matches!(cache_body.as_slice(), &[cached]
        if cached.kind() == "return_statement"
            && cached.named_child(0).and_then(|n| text(n, source)) == text(binding, source))
    {
        return false;
    }
    if result.kind() != "return_statement" {
        return false;
    }
    let Some(call) = result.named_child(0) else {
        return false;
    };
    call.kind() == "call_expression"
        && call
            .child_by_field_name("function")
            .and_then(|n| text(n, source))
            == Some(name)
        && call
            .child_by_field_name("arguments")
            .is_some_and(|n| children(n).is_empty())
}
fn rotate_call(n: Node<'_>, array: &str, source: &str) -> bool {
    let n = unwrap(n);
    if n.kind() != "call_expression" {
        return false;
    }
    let Some((object, key)) = n
        .child_by_field_name("function")
        .and_then(|n| member(n, source))
    else {
        return false;
    };
    if text(object, source) != Some(array) || key != "push" {
        return false;
    }
    let Some(args) = n.child_by_field_name("arguments").map(children) else {
        return false;
    };
    let &[inner] = args.as_slice() else {
        return false;
    };
    inner.kind() == "call_expression"
        && inner
            .child_by_field_name("function")
            .and_then(|n| member(n, source))
            .is_some_and(|(object, key)| text(object, source) == Some(array) && key == "shift")
        && inner
            .child_by_field_name("arguments")
            .is_some_and(|n| children(n).is_empty())
}
fn rotation_shape(
    ctx: &Context<'_>,
    function: Node<'_>,
    condition: Node<'_>,
    checksum: Node<'_>,
) -> bool {
    let source = ctx.source;
    let Some(parameters) = function.child_by_field_name("parameters").map(children) else {
        return false;
    };
    let Some(body) = function.child_by_field_name("body").map(children) else {
        return false;
    };
    let mut array = None;
    let mut loop_node = None;
    for statement in body {
        match statement.kind() {
            "function_declaration" => {
                if !ctx.proxies.iter().any(|p| {
                    p.scope == (function.start_byte(), function.end_byte())
                        && Some(p.name.as_str())
                            == statement
                                .child_by_field_name("name")
                                .and_then(|n| text(n, source))
                }) {
                    return false;
                }
            }
            "lexical_declaration" | "variable_declaration" => {
                for var in children(statement) {
                    let Some((name, value)) = declaration(var) else {
                        return false;
                    };
                    if value.kind() == "object"
                        && ctx
                            .objects
                            .iter()
                            .any(|o| o.declaration == name.start_byte())
                    {
                        continue;
                    }
                    if ctx.decoders.iter().any(|d| {
                        d.binding == name.start_byte()
                            && d.alias_value == Some((value.start_byte(), value.end_byte()))
                    }) {
                        continue;
                    }
                    if value.kind() == "call_expression"
                        && value
                            .child_by_field_name("function")
                            .and_then(|n| text(n, source))
                            == parameters.first().and_then(|p| text(*p, source))
                        && value
                            .child_by_field_name("arguments")
                            .is_some_and(|n| children(n).is_empty())
                        && array.is_none()
                    {
                        array = text(name, source);
                    } else {
                        return false;
                    }
                }
            }
            "while_statement" => {
                if loop_node.replace(statement).is_some() {
                    return false;
                }
            }
            _ => return false,
        }
    }
    let (Some(array), Some(loop_node)) = (array, loop_node) else {
        return false;
    };
    let Some(test) = loop_node
        .child_by_field_name("condition")
        .and_then(|n| text(n, source))
    else {
        return false;
    };
    if !matches!(
        test.chars()
            .filter(|c| !c.is_whitespace())
            .collect::<String>()
            .as_str(),
        "(!![])" | "!![]"
    ) {
        return false;
    }
    let Some(loop_body) = loop_node.child_by_field_name("body").map(children) else {
        return false;
    };
    let &[trial] = loop_body.as_slice() else {
        return false;
    };
    if trial.kind() != "try_statement" {
        return false;
    }
    let Some(try_body) = trial.child_by_field_name("body").map(children) else {
        return false;
    };
    let &[computation, branch] = try_body.as_slice() else {
        return false;
    };
    if !matches!(children(computation).as_slice(), &[declarator]
        if declarator
            .child_by_field_name("value")
            .is_some_and(|n| n.byte_range() == checksum.byte_range()))
    {
        return false;
    }
    if branch.kind() != "if_statement"
        || branch
            .child_by_field_name("condition")
            .is_none_or(|n| unwrap(n).byte_range() != condition.byte_range())
        || branch
            .child_by_field_name("consequence")
            .is_none_or(|n| unwrap(n).kind() != "break_statement")
        || branch
            .child_by_field_name("alternative")
            .is_none_or(|n| !rotate_call(n, array, source))
    {
        return false;
    }
    let Some(catch) = children(trial)
        .into_iter()
        .find(|n| n.kind() == "catch_clause")
    else {
        return false;
    };
    let Some(catch_body) = catch.child_by_field_name("body").map(children) else {
        return false;
    };
    matches!(catch_body.as_slice(), &[only] if rotate_call(only, array, source))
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
    fn allows(self, node: Node<'_>) -> bool {
        match self {
            Self::Whole => true,
            Self::ImmediatePrefix {
                owner,
                after,
                before,
            } => node.start_byte() >= after && node.end_byte() <= before && scope(node) == owner,
        }
    }
}
fn table_reference_region(
    ctx: &Context<'_>,
    all: &[Node<'_>],
    rotator: Span,
) -> Option<ReductionRegion> {
    let d = ctx.decoders.get(ctx.active)?;
    let table = ctx.tables.get(d.table)?;
    // References to a shadowing parameter are not escapes of the decoder.
    // Audit every decoder sharing this table, not just the first checksum leg,
    // in one pass over the references.
    let mut sharing: HashMap<&str, Vec<&Decoder>> = HashMap::new();
    let mut alias_values = std::collections::HashSet::new();
    for decoder in ctx.decoders.iter().filter(|other| other.table == d.table) {
        sharing
            .entry(decoder.name.as_str())
            .or_default()
            .push(decoder);
        alias_values.extend(decoder.alias_value);
    }
    for &n in all {
        if n.kind() != "identifier" {
            continue;
        }
        let Some(decoders) = text(n, ctx.source).and_then(|name| sharing.get(name)) else {
            continue;
        };
        let called = || {
            n.parent().is_some_and(|p| {
                p.kind() == "call_expression"
                    && p.child_by_field_name("function")
                        .is_some_and(|f| f.byte_range() == n.byte_range())
            })
        };
        let escapes = decoders.iter().any(|decoder| {
            covers(decoder.visible, n.start_byte())
                && ctx.resolves(&decoder.name, n.start_byte(), decoder.binding)
                && !(covers(decoder.function, n.start_byte())
                    || n.start_byte() == decoder.binding
                    || alias_values.contains(&(n.start_byte(), n.end_byte()))
                    || called())
        });
        if escapes {
            return None;
        }
    }
    let unsafe_refs: Vec<_> = all
        .iter()
        .copied()
        .filter(|n| {
            n.kind() == "identifier"
                && covers(table.scope, n.start_byte())
                && text(*n, ctx.source) == Some(table.name.as_str())
        })
        .filter(|n| {
            // A simple parameter declaration is not an array escape. A direct body
            // function declaration with the same name shadows it; normal binding
            // resolution still controls every reduced call in the body.
            let owner_parameter = n.parent().is_some_and(|p| {
                p.kind() == "formal_parameters"
                    && p.parent()
                        .is_some_and(|f| (f.start_byte(), f.end_byte()) == table.scope)
            });
            !owner_parameter
                && !covers(table.function, n.start_byte())
                && !ctx.decoders.iter().any(|other| {
                    other.table == d.table && covers(other.producer_call, n.start_byte())
                })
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
    let owner = all
        .iter()
        .copied()
        .find(|n| is_function(*n) && (n.start_byte(), n.end_byte()) == table.scope)?;
    let body = owner.child_by_field_name("body")?;
    let returned = children(body)
        .into_iter()
        .rfind(|n| n.kind() != "comment")?;
    if returned.kind() != "return_statement"
        || !unsafe_refs
            .iter()
            .all(|n| returned.start_byte() <= n.start_byte() && n.end_byte() <= returned.end_byte())
    {
        return None;
    }
    let mut rotation_call = all
        .iter()
        .copied()
        .find(|n| (n.start_byte(), n.end_byte()) == rotator && n.kind() == "call_expression")?;
    while let Some(parent) = rotation_call
        .parent()
        .filter(|n| n.kind() == "parenthesized_expression")
    {
        rotation_call = parent;
    }
    let statement = rotation_call.parent()?;
    if statement.kind() != "expression_statement"
        || statement.parent() != Some(body)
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
fn visible_scope(mut node: Node<'_>) -> Span {
    let is_var = node.kind() == "variable_declarator"
        && node
            .parent()
            .is_some_and(|p| p.kind() == "variable_declaration");
    while let Some(parent) = node.parent() {
        node = parent;
        if (is_var && scope_function(node))
            || (!is_var && matches!(node.kind(), "statement_block" | "program"))
        {
            return (node.start_byte(), node.end_byte());
        }
    }
    (0, usize::MAX)
}
/// Assignments, updates and `for ... in/of` heads, by the names they write.
type Writes<'a> = HashMap<&'a str, Vec<Node<'a>>>;
fn identifier_writes(
    writes: &Writes<'_>,
    name: &str,
    visible: Span,
    expected: usize,
    bindings: &HashMap<String, Vec<Binding>>,
    allowed: Option<usize>,
) -> bool {
    writes.get(name).into_iter().flatten().any(|n| {
        Some(n.start_byte()) != allowed
            && covers(visible, n.start_byte())
            && resolves_at(bindings, name, n.start_byte(), expected)
    })
}
/// Every identifier write, keyed by name, for [`identifier_writes`].
/// Destructuring writes each bound name; property targets write none.
fn write_nodes<'a>(all: &[Node<'a>], source: &'a str) -> Option<Writes<'a>> {
    let mut out: Writes<'a> = HashMap::new();
    for &n in all {
        if !matches!(
            n.kind(),
            "assignment_expression"
                | "augmented_assignment_expression"
                | "update_expression"
                | "for_in_statement"
        ) {
            continue;
        }
        let Some(target) = n
            .child_by_field_name("left")
            .or_else(|| n.child_by_field_name("argument"))
            .map(unwrap)
        else {
            continue;
        };
        let names = if matches!(target.kind(), "array_pattern" | "object_pattern") {
            pattern_bindings(target)?
        } else {
            vec![target]
        };
        for name in names {
            if let Some(name) = text(name, source) {
                out.entry(name).or_default().push(n);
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
            return u64::from_str_radix(v, radix).ok().map(|n| n as f64);
        }
    }
    s.parse().ok()
}
fn parse_int(s: &str) -> Option<f64> {
    if !s.is_ascii() {
        return None;
    }
    let s = s.trim_start();
    let (sign, s) = if let Some(s) = s.strip_prefix('-') {
        (-1., s)
    } else {
        (1., s.strip_prefix('+').unwrap_or(s))
    };
    let (radix, s) = if s.starts_with("0x") || s.starts_with("0X") {
        (16, &s[2..])
    } else {
        (10, s)
    };
    let digits: String = s.chars().take_while(|c| c.is_digit(radix)).collect();
    u64::from_str_radix(&digits, radix)
        .ok()
        .map(|v| sign * v as f64)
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
// Keep ambiguous references in the immutability audit, while ignoring a
// definite inner binding with the same spelling.
fn may_resolve_at(
    bindings: &HashMap<String, Vec<Binding>>,
    name: &str,
    at: usize,
    declaration: usize,
) -> bool {
    let Some(bindings) = bindings.get(name) else {
        return false;
    };
    let selected: Vec<_> = bindings.iter().filter(|b| covers(b.scope, at)).collect();
    let Some(width) = selected.iter().map(|b| b.scope.1 - b.scope.0).min() else {
        return false;
    };
    selected
        .iter()
        .filter(|b| b.scope.1 - b.scope.0 == width)
        .any(|b| b.declaration == declaration)
}
fn resolves_at(
    bindings: &HashMap<String, Vec<Binding>>,
    name: &str,
    at: usize,
    declaration: usize,
) -> bool {
    let Some(bindings) = bindings.get(name) else {
        return false;
    };
    let selected: Vec<_> = bindings.iter().filter(|b| covers(b.scope, at)).collect();
    let Some(width) = selected.iter().map(|b| b.scope.1 - b.scope.0).min() else {
        return false;
    };
    selected
        .iter()
        .filter(|b| b.scope.1 - b.scope.0 == width)
        .all(|b| b.declaration == declaration)
}
/// The `items` called `name`, in order, through a position index.
fn named<'s, T>(
    names: &'s HashMap<String, Vec<usize>>,
    name: &str,
    items: &'s [T],
) -> impl Iterator<Item = &'s T> {
    names
        .get(name)
        .into_iter()
        .flatten()
        .filter_map(|&i| items.get(i))
}
impl<'a> Context<'a> {
    fn index(&mut self) {
        self.proxy_names.clear();
        for (i, p) in self.proxies.iter().enumerate() {
            self.proxy_names.entry(p.name.clone()).or_default().push(i);
        }
        self.decoder_names.clear();
        for (i, d) in self.decoders.iter().enumerate() {
            self.decoder_names
                .entry(d.name.clone())
                .or_default()
                .push(i);
        }
    }
    fn resolves(&self, name: &str, at: usize, declaration: usize) -> bool {
        resolves_at(&self.bindings, name, at, declaration)
    }

    fn member_value(
        &self,
        n: Node<'a>,
        env: &HashMap<String, Val>,
        depth: usize,
    ) -> Option<(Node<'a>, String)> {
        if let Some(value) = member(n, self.source) {
            return Some(value);
        }
        if n.kind() == "subscript_expression" {
            let key = self.eval(n.child_by_field_name("index")?, env, depth + 1)?;
            if let Value::String(key) = key.value {
                return Some((n.child_by_field_name("object")?, key));
            }
        }
        None
    }

    fn eval(&self, n: Node<'a>, env: &HashMap<String, Val>, depth: usize) -> Option<Val> {
        if depth > 48 || self.fuel.get() == 0 {
            return None;
        }
        self.fuel.set(self.fuel.get() - 1);
        let raw = text(n, self.source)?;
        match n.kind() {
            "number" => Some(Val::number(parse_number(raw)?)),
            "string" | "string_literal" => Some(Val::string(raw_string(n, self.source)?)),
            "identifier" => env.get(raw).cloned(),
            "parenthesized_expression" => self.eval(n.named_child(0)?, env, depth + 1),
            "unary_expression" => {
                let arg = self.eval(n.child_by_field_name("argument")?, env, depth + 1)?;
                let op = text(n.child_by_field_name("operator")?, self.source)?;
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
                let a = self.eval(n.child_by_field_name("left")?, env, depth + 1)?;
                let b = self.eval(n.child_by_field_name("right")?, env, depth + 1)?;
                let op = text(n.child_by_field_name("operator")?, self.source)?;
                let decoded = a.decoded || b.decoded;
                if op == "+"
                    && (matches!(a.value, Value::String(_)) || matches!(b.value, Value::String(_)))
                {
                    let s = a.text() + &b.text();
                    return (s.len() <= MAX_SOURCE).then_some(Val {
                        value: Value::String(s),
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
                if env.contains_key(name) {
                    return None;
                }
                self.objects
                    .iter()
                    .filter(|o| {
                        o.name == name
                            && covers(o.visible, n.start_byte())
                            && self.resolves(name, n.start_byte(), o.declaration)
                    })
                    .min_by_key(|o| o.visible.1 - o.visible.0)?
                    .fields
                    .get(&key)
                    .cloned()
            }
            "call_expression" => {
                let function = n.child_by_field_name("function")?;
                if function.kind() != "identifier" {
                    return None;
                }
                let name = text(function, self.source)?;
                if env.contains_key(name) {
                    return None;
                }
                let mut args = Vec::new();
                for a in children(n.child_by_field_name("arguments")?) {
                    args.push(self.eval(a, env, depth + 1)?);
                }
                // A checksum can mix plain Base64 and RC4 lookups into the
                // same rotated table. Resolve the actual callee while keeping
                // the selected table and all lexical-binding checks.
                let active_table = self.decoders.get(self.active).map(|d| d.table);
                let d = named(&self.decoder_names, name, &self.decoders).find(|d| {
                    Some(d.table) == active_table
                        && d.name == name
                        && covers(d.visible, n.start_byte())
                        && n.start_byte() >= d.available_at
                        && self.resolves(name, n.start_byte(), d.binding)
                });
                if d.is_some() {
                    let d = d?;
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
                    if args.len() != 1
                        || self
                            .bindings
                            .get(name)
                            .is_some_and(|bs| bs.iter().any(|b| covers(b.scope, n.start_byte())))
                    {
                        return None;
                    }
                    let a = args.first()?;
                    return Some(Val {
                        value: Value::Number(parse_int(&a.text())?),
                        decoded: a.decoded,
                    });
                }
                let p = named(&self.proxy_names, name, &self.proxies)
                    .filter(|p| {
                        p.name == name
                            && covers(p.visible, n.start_byte())
                            && self.resolves(name, n.start_byte(), p.binding)
                    })
                    .min_by_key(|p| p.visible.1 - p.visible.0)?;
                if args.len() != p.parameters.len() {
                    return None;
                }
                let env = p.parameters.iter().cloned().zip(args).collect();
                self.eval(p.result, &env, depth + 1)
            }
            _ => None,
        }
    }
}
fn nodes(root: Node<'_>) -> Option<Vec<Node<'_>>> {
    let mut out = Vec::new();
    let mut cursor = root.walk();
    loop {
        out.push(cursor.node());
        if out.len() > MAX_NODES {
            return None;
        }
        if cursor.goto_first_child() {
            continue;
        }
        if cursor.goto_next_sibling() {
            continue;
        }
        loop {
            if !cursor.goto_parent() {
                return Some(out);
            }
            if cursor.goto_next_sibling() {
                break;
            }
        }
    }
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
        match n.kind() {
            "identifier" | "shorthand_property_identifier_pattern" => out.push(n),
            "assignment_pattern" | "object_assignment_pattern" => {
                pending.extend(n.child_by_field_name("left"));
            }
            "pair_pattern" => pending.extend(n.child_by_field_name("value")),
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
    if n.kind() != "variable_declarator" {
        return None;
    }
    Some((
        n.child_by_field_name("name")?,
        n.child_by_field_name("value")?,
    ))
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
    if !matches!(read.kind(), "lexical_declaration" | "variable_declaration")
        || result.kind() != "return_statement"
        || parameters.is_empty()
    {
        return None;
    }
    let sequence = unwrap(result.named_child(0)?);
    if sequence.kind() != "sequence_expression" {
        return None;
    }
    let &[assignment, call] = children(sequence).as_slice() else {
        return None;
    };
    let (assignment, call) = (unwrap(assignment), unwrap(call));
    let reader = unwrap(assignment.child_by_field_name("right")?);
    if assignment.kind() != "assignment_expression"
        || text(assignment.child_by_field_name("left")?, source) != Some(name)
        || reader.kind() != "function_expression"
        || reader.child_by_field_name("name").is_some()
        || text(reader, source)?.trim_start().starts_with("async")
        || call.kind() != "call_expression"
        || text(call.child_by_field_name("function")?, source) != Some(name)
    {
        return None;
    }
    let forwarded = children(call.child_by_field_name("arguments")?);
    if forwarded.len() != parameters.len()
        || !forwarded
            .iter()
            .zip(parameters)
            .all(|(a, p)| a.kind() == "identifier" && text(*a, source) == Some(p.as_str()))
    {
        return None;
    }
    Some((read, reader, assignment.start_byte()))
}
fn is_function(n: Node<'_>) -> bool {
    matches!(n.kind(), "function_declaration" | "function_expression")
}
fn function_name(n: Node<'_>, source: &str) -> Option<String> {
    Some(text(n.child_by_field_name("name")?, source)?.to_owned())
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
fn tables(root: Node<'_>, source: &str) -> Vec<Table> {
    let array = root.language().id_for_node_kind("array", true);
    let mut out = Vec::new();
    let mut cursor = root.walk();
    let mut visited = 0usize;
    loop {
        let value = cursor.node();
        visited += 1;
        if visited > MAX_NODES || out.len() > 8 {
            return Vec::new();
        }
        if !(cursor.goto_first_child() || cursor.goto_next_sibling()) {
            while !cursor.goto_next_sibling() {
                if !cursor.goto_parent() {
                    return out;
                }
            }
        }
        if value.kind_id() != array || value.named_child_count() < 20 {
            continue;
        }
        let Some((name, value)) = value.parent().and_then(declaration) else {
            continue;
        };
        let entries = children(value);
        if !(20..=MAX_TABLE).contains(&entries.len()) {
            continue;
        }
        let Some(f) = value
            .parent()
            .and_then(|n| n.parent())
            .and_then(|n| n.parent())
            .and_then(|n| n.parent())
            .filter(|f| is_function(*f))
        else {
            continue;
        };
        let (Some(fn_name), Some(binding)) =
            (function_name(f, source), f.child_by_field_name("name"))
        else {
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
                visible: visible_scope(f),
                function: (f.start_byte(), f.end_byte()),
                name: fn_name,
                scope: scope(f),
                strings,
                base64_strings,
            });
        }
    }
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
    // The table producer is the structural gate: everything after it costs
    // as much as the parse, so ordinary sources stop here.
    let tables = tables(tree.root_node(), source);
    if tables.is_empty() || tables.len() > 8 {
        return None;
    }
    let all = nodes(tree.root_node())?;
    let mut ctx = Context {
        source,
        references: HashMap::new(),
        bindings: HashMap::new(),
        tables,
        objects: Vec::new(),
        proxies: Vec::new(),
        proxy_names: HashMap::new(),
        decoder_names: HashMap::new(),
        decoders: Vec::new(),
        active: 0,
        rotation: 0,
        fuel: Cell::new(MAX_FUEL),
    };
    for &n in &all {
        if matches!(
            n.kind(),
            "identifier"
                | "shorthand_property_identifier"
                | "shorthand_property_identifier_pattern"
        ) && let Some(name) = text(n, source)
        {
            ctx.references.entry(name.to_owned()).or_default().push(n);
        }
    }
    for &n in &all {
        if matches!(n.kind(), "variable_declarator" | "function_declaration")
            && let Some(name) = n.child_by_field_name("name")
        {
            for binding in &pattern_bindings(name)? {
                if let Some(name) = text(*binding, source) {
                    ctx.bindings
                        .entry(name.to_owned())
                        .or_default()
                        .push(Binding {
                            scope: visible_scope(n),
                            declaration: binding.start_byte(),
                        });
                }
            }
        }
        if scope_function(n)
            && let Some(parameters) = n
                .child_by_field_name("parameters")
                .or_else(|| n.child_by_field_name("parameter"))
        {
            for binding in &pattern_bindings(parameters)? {
                if let Some(name) = text(*binding, source) {
                    ctx.bindings
                        .entry(name.to_owned())
                        .or_default()
                        .push(Binding {
                            scope: (n.start_byte(), n.end_byte()),
                            declaration: binding.start_byte(),
                        });
                }
            }
        }
    }
    for &n in &all {
        if let Some((name, value)) = declaration(n) {
            if value.kind() == "object" {
                let fields = children(value);
                if fields.is_empty() || fields.len() > 512 {
                    continue;
                }
                let mut out = HashMap::new();
                let mut valid = true;
                for p in fields {
                    let Some(k) = p.child_by_field_name("key") else {
                        valid = false;
                        break;
                    };
                    let Some(v) = p
                        .child_by_field_name("value")
                        .and_then(|v| ctx.eval(v, &HashMap::new(), 0))
                    else {
                        valid = false;
                        break;
                    };
                    let key = raw_string(k, source).or_else(|| text(k, source).map(str::to_owned));
                    let Some(key) = key else {
                        valid = false;
                        break;
                    };
                    out.insert(key, v);
                }
                if valid && let Some(name) = text(name, source) {
                    ctx.objects.push(Object {
                        visible: visible_scope(n),
                        declaration: n
                            .child_by_field_name("name")
                            .map_or(n.start_byte(), |name| name.start_byte()),
                        name: name.to_owned(),
                        scope: scope(n),
                        fields: out,
                        forwards: HashMap::new(),
                    });
                }
            }
        }
    }
    ctx.objects
        .retain(|o| immutable_object(o, &ctx.references, &ctx.bindings, source));
    if ctx.objects.len() > 4096 {
        return None;
    }
    for &f in all.iter().filter(|n| is_function(**n)) {
        let Some(name) = function_name(f, source) else {
            continue;
        };
        let Some(body) = f.child_by_field_name("body") else {
            continue;
        };
        let statements = children(body);
        let parameters: Vec<_> = f
            .child_by_field_name("parameters")
            .map(children)
            .unwrap_or_default()
            .into_iter()
            .filter_map(|p| {
                (p.kind() == "identifier")
                    .then(|| text(p, source).map(str::to_owned))
                    .flatten()
            })
            .collect();
        if statements.len() <= 2
            && let Some(last) = statements.last()
            && last.kind() == "return_statement"
            && let Some(result) = last.named_child(0)
            && result.kind() == "call_expression"
        {
            let declarations = statements.split_last().map_or(&[][..], |(_, rest)| rest);
            let safe = declarations.iter().all(|d| {
                children(*d).into_iter().all(|v| {
                    declaration(v).is_some_and(|(name, value)| {
                        value.kind() == "object"
                            && ctx.objects.iter().any(|o| {
                                Some(o.name.as_str()) == text(name, source)
                                    && o.scope == (f.start_byte(), f.end_byte())
                            })
                    })
                })
            });
            if safe {
                ctx.proxy_names
                    .entry(name.clone())
                    .or_default()
                    .push(ctx.proxies.len());
                ctx.proxies.push(Proxy {
                    binding: f.child_by_field_name("name")?.start_byte(),
                    visible: visible_scope(f),
                    name: name.clone(),
                    scope: scope(f),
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
                    .child_by_field_name("parameters")
                    .map(children)
                    .unwrap_or_default()
                    .into_iter()
                    .filter_map(|p| {
                        (p.kind() == "identifier")
                            .then(|| text(p, source).map(str::to_owned))
                            .flatten()
                    })
                    .collect(),
                *read,
                reader
                    .child_by_field_name("body")
                    .map(children)
                    .unwrap_or_default(),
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
        let Some(raw) = text(f, source) else {
            continue;
        };
        let encoded = source.contains("decodeURIComponent")
            && raw.contains(ALPHABET)
            && raw.contains("fromCharCode")
            && raw.contains("indexOf")
            && raw.contains("charAt");
        let Some(assignment) = adjust.named_child(0) else {
            continue;
        };
        if assignment.kind() != "assignment_expression" {
            continue;
        }
        let Some(left) = assignment.child_by_field_name("left") else {
            continue;
        };
        if text(left, source) != Some(index_name.as_str()) {
            continue;
        }
        let Some(right) = assignment.child_by_field_name("right") else {
            continue;
        };
        if right.kind() != "binary_expression"
            || right
                .child_by_field_name("operator")
                .and_then(|n| text(n, source))
                != Some("-")
            || right
                .child_by_field_name("left")
                .and_then(|n| text(n, source))
                != Some(index_name.as_str())
        {
            continue;
        }
        let Some(offset) = right
            .child_by_field_name("right")
            .and_then(|n| ctx.eval(n, &HashMap::new(), 0))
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
        if table_call.kind() != "call_expression" {
            continue;
        }
        let Some(table_fn) = table_call
            .child_by_field_name("function")
            .and_then(|n| text(n, source))
        else {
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
        if lookup.kind() != "subscript_expression"
            || lookup
                .child_by_field_name("object")
                .and_then(|n| text(n, source))
                != text(table_binding, source)
            || lookup
                .child_by_field_name("index")
                .and_then(|n| text(n, source))
                != Some(index_name.as_str())
        {
            continue;
        }
        // Plain table readers must consist solely of the index adjustment,
        // table read, lookup, and return. This rules out arbitrary transforms.
        let plain = !encoded;
        if plain
            && !(matches!(tail, &[result]
                if result.kind() == "return_statement"
                    && result.named_child(0).and_then(|n| text(n, source))
                        == lookup_statement
                            .named_child(0)
                            .and_then(declaration)
                            .and_then(|(name, _)| text(name, source)))
                && children(read).len() == 1
                && children(lookup_statement).len() == 1
                && table_call
                    .child_by_field_name("arguments")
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
        if !immutable_object(&table_object, &ctx.references, &ctx.bindings, source)
            || all.iter().any(|n| {
                covers(table_object.scope, n.start_byte())
                    && n.kind() == "call_expression"
                    && n.child_by_field_name("function")
                        .and_then(|n| member(n, source))
                        .is_some_and(|(receiver, _)| {
                            text(receiver, source) == Some(table_object.name.as_str())
                                && may_resolve_at(
                                    &ctx.bindings,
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
            && all.iter().any(|n| {
                covers((f.start_byte(), f.end_byte()), n.start_byte())
                    && n.kind() == "binary_expression"
                    && n.child_by_field_name("operator")
                        .and_then(|op| text(op, source))
                        == Some("%")
                    && n.child_by_field_name("right")
                        .and_then(|right| ctx.eval(right, &HashMap::new(), 0))
                        .is_some_and(|v| (v.numeric() - 256.).abs() < f64::EPSILON)
            });
        if !rc4 || reader_parameters.len() >= 2 {
            ctx.decoder_names
                .entry(name.clone())
                .or_default()
                .push(ctx.decoders.len());
            ctx.decoders.push(Decoder {
                binding: f.child_by_field_name("name")?.start_byte(),
                visible: visible_scope(f),
                function: (f.start_byte(), f.end_byte()),
                producer_call: (table_call.start_byte(), table_call.end_byte()),
                name,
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
    let writes = write_nodes(&all, source)?;
    ctx.proxies.retain(|p| {
        !identifier_writes(&writes, &p.name, p.visible, p.binding, &ctx.bindings, None)
    });
    ctx.decoders.retain(|d| {
        !identifier_writes(
            &writes,
            &d.name,
            d.visible,
            d.binding,
            &ctx.bindings,
            d.self_write,
        )
    });
    if ctx.decoders.len() > 8 || ctx.proxies.len() > 4096 {
        return None;
    }
    ctx.index();
    // Follow `const` and never-written `var` aliases, each from its own
    // declaration on. Each alias is audited below as another decoder: passing
    // it to unknown code is still an escape.
    let mut declared: std::collections::HashSet<usize> =
        ctx.decoders.iter().map(|d| d.binding).collect();
    let candidates: Vec<_> = all
        .iter()
        .copied()
        .filter(|n| declaration(*n).is_some_and(|(_, value)| value.kind() == "identifier"))
        .collect();
    for _ in 0..8 {
        let mut changed = false;
        for &node in &candidates {
            let Some((name, value)) = declaration(node) else {
                continue;
            };
            if !node.parent().is_some_and(|p| {
                p.kind() == "variable_declaration"
                    || (p.kind() == "lexical_declaration"
                        && text(p, source).is_some_and(|s| s.trim_start().starts_with("const ")))
            }) || declared.contains(&name.start_byte())
            {
                continue;
            }
            let Some(target_name) = text(value, source) else {
                continue;
            };
            let target = ctx.decoders.iter().find(|d| {
                d.name == target_name
                    && covers(d.visible, value.start_byte())
                    && value.start_byte() >= d.available_at
                    && ctx.resolves(target_name, value.start_byte(), d.binding)
            });
            if let Some(target) = target.cloned() {
                let Some(alias_name) = text(name, source) else {
                    continue;
                };
                let mut alias = target;
                alias_name.clone_into(&mut alias.name);
                alias.binding = name.start_byte();
                alias.visible = visible_scope(node);
                alias.alias_value = Some((value.start_byte(), value.end_byte()));
                alias.available_at = node.end_byte();
                alias.self_write = None;
                if !identifier_writes(
                    &writes,
                    &alias.name,
                    alias.visible,
                    alias.binding,
                    &ctx.bindings,
                    None,
                ) {
                    declared.insert(alias.binding);
                    ctx.decoder_names
                        .entry(alias.name.clone())
                        .or_default()
                        .push(ctx.decoders.len());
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
        for &call in all.iter().filter(|n| n.kind() == "call_expression") {
            let Some(function) = call.child_by_field_name("function") else {
                continue;
            };
            let mut function = function;
            while function.kind() == "parenthesized_expression" {
                let Some(n) = function.named_child(0) else {
                    break;
                };
                function = n;
            }
            if !is_function(function) {
                continue;
            }
            let Some(args) = call.child_by_field_name("arguments").map(children) else {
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
            let Some(target) = ctx
                .eval(target_arg, &HashMap::new(), 0)
                .map(|v| v.numeric())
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
            let Some(parameters) = function.child_by_field_name("parameters").map(children) else {
                continue;
            };
            let &[_, local] = parameters.as_slice() else {
                continue;
            };
            let Some(local) = text(local, source) else {
                continue;
            };
            let Some(body) = function.child_by_field_name("body") else {
                continue;
            };
            let inside: Vec<_> = all
                .iter()
                .copied()
                .filter(|n| n.start_byte() >= body.start_byte() && n.end_byte() <= body.end_byte())
                .collect();
            // Require the characteristic array rotation, rather than finding an
            // arbitrary checksum coincidence elsewhere in the program.
            let rotates = inside.iter().any(|n| {
                n.kind() == "call_expression"
                    && n.child_by_field_name("function")
                        .and_then(|f| member(f, source))
                        .is_some_and(|(receiver, key)| {
                            key == "push"
                                && n.child_by_field_name("arguments")
                                    .and_then(|a| a.named_child(0))
                                    .is_some_and(|a| {
                                        a.kind() == "call_expression"
                                            && a.child_by_field_name("function")
                                                .and_then(|f| member(f, source))
                                                .is_some_and(|(r, k)| {
                                                    k == "shift"
                                                        && text(r, source) == text(receiver, source)
                                                })
                                    })
                        })
            });
            if !rotates || !inside.iter().any(|n| n.kind() == "while_statement") {
                continue;
            }
            for condition in inside.iter().filter(|n| n.kind() == "binary_expression") {
                if condition
                    .child_by_field_name("operator")
                    .and_then(|n| text(n, source))
                    != Some("===")
                    || condition
                        .child_by_field_name("right")
                        .and_then(|n| text(n, source))
                        != Some(local)
                {
                    continue;
                }
                let Some(check_name) = condition
                    .child_by_field_name("left")
                    .and_then(|n| text(n, source))
                else {
                    continue;
                };
                let Some(checksum) = inside.iter().find_map(|n| {
                    declaration(*n).and_then(|(name, value)| {
                        (text(name, source) == Some(check_name)).then_some(value)
                    })
                }) else {
                    continue;
                };
                if !rotation_shape(&ctx, function, *condition, checksum) {
                    continue;
                }
                let Some(region) =
                    table_reference_region(&ctx, &all, (call.start_byte(), call.end_byte()))
                else {
                    continue;
                };
                let rotations = ctx.tables.get(table_index).map_or(0, |t| t.strings.len());
                for rotation in 0..rotations {
                    if ctx.fuel.get() == 0 {
                        return None;
                    }
                    ctx.rotation = rotation;
                    if ctx
                        .eval(checksum, &HashMap::new(), 0)
                        .is_some_and(|v| (v.numeric() - target).abs() < 0.000001)
                    {
                        // The proof spent its own budget; rendering gets one.
                        ctx.fuel.set(MAX_FUEL);
                        add_literal_objects(&mut ctx, &all);
                        let mut replacements = Vec::new();
                        let mut end = 0;
                        for &n in &all {
                            if n.start_byte() < end
                                || !region.allows(n)
                                || covers(
                                    (function.start_byte(), function.end_byte()),
                                    n.start_byte(),
                                )
                                || !matches!(
                                    n.kind(),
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
                                replacements.push((n.byte_range(), value));
                            }
                        }
                        if replacements.len() < 3 {
                            return None;
                        }
                        let mut out = source.to_owned();
                        for (range, value) in replacements.into_iter().rev() {
                            out.replace_range(range, &value);
                        }
                        return (out.len() <= MAX_SOURCE * 2).then_some(out);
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
