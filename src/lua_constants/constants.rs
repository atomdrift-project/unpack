//! Bounded syntax-only Lua constants. Only data operations are modelled.
//! Unknown calls, mutable captures and unknown branch outcomes are not executed.
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fmt::Write as _;
use std::rc::Rc;
use tree_sitter::Node;

mod pure;
mod table;
use table::Table;

use super::prometheus::{Cipher, Discovery};
use super::whole;
const MAX_STEPS: usize = 8_000_000;
const MAX_DEPTH: usize = 96;
const MAX_BYTES: usize = 1024 * 1024;
const MAX_LOOP: usize = 100_000;
const MAX_TABLE: usize = 10_000;
/// Rendered replacements kept before recovery gives up. Edits nest, so their
/// sum may exceed the output cap; without a bound, every reference to a
/// megabyte string queued another rendered copy of it.
const MAX_EDIT_BYTES: usize = 16 * MAX_BYTES;
/// Bytes a value may hold per budget step it is charged when copied.
const BYTES_PER_STEP: usize = 64;

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Key {
    Number(i64),
    Bytes(Vec<u8>),
}
#[derive(Clone)]
enum Value<'t> {
    Unknown,
    Nil,
    Number(f64),
    Bytes(Vec<u8>),
    Bool(bool),
    Table(Rc<Table<'t>>),
    Function(Node<'t>, Rc<Env<'t>>),
    Native(String),
    Affine { symbol: String, mul: f64, add: f64 },
    Decoded(Vec<u8>),
}
type Env<'t> = HashMap<String, Value<'t>>;
#[derive(Default)]
struct BlockTrace {
    seed45: bool,
    seed255: bool,
    bytes: BTreeSet<u8>,
}
pub(super) struct Recovery {
    pub source: String,
    pub discovery: Discovery,
    pub decoded_strings: usize,
    pub decoded_bytes: usize,
    pub printable_bytes: usize,
}
struct Folder<'s> {
    source: &'s str,
    steps: usize,
    edits: BTreeMap<(usize, usize), String>,
    edit_bytes: usize,
    discovery: Discovery,
    cipher: Option<Cipher>,
    decoded_strings: usize,
    decoded_bytes: usize,
    printable_bytes: usize,
    folded_strings: usize,
    exhausted: bool,
    /// Memoized `(assigned names, max relative subtree depth)` for control-flow
    /// and block nodes so nested `if`/`else` dispatchers visit every AST node
    /// once instead of `O(N * depth)`.
    assigned_cache: HashMap<usize, (Rc<Vec<&'s str>>, usize)>,
    /// Undo log of keys newly inserted into `env` during `pure_statements` so
    /// lexical blocks can mutate `env` in-place instead of cloning it on every
    /// `if`/`else`/`for`/`while` entry.
    pure_inserted: Vec<String>,
}
fn children(n: Node<'_>) -> Vec<Node<'_>> {
    let mut c = n.walk();
    n.named_children(&mut c).collect()
}
fn child<'t>(n: Node<'t>, kind: &str) -> Option<Node<'t>> {
    let mut cursor = n.walk();
    n.named_children(&mut cursor).find(|n| n.kind() == kind)
}
fn text<'s>(n: Node<'_>, s: &'s str) -> &'s str {
    s.get(n.byte_range()).unwrap_or("")
}
fn key(v: &Value<'_>) -> Option<Key> {
    match v {
        Value::Number(n) => whole(*n).map(Key::Number),
        Value::Bytes(b) => Some(Key::Bytes(b.clone())),
        _ => None,
    }
}
fn number(v: &Value<'_>) -> Option<f64> {
    if let Value::Number(n) = v {
        Some(*n)
    } else {
        None
    }
}
enum Flow<'t> {
    Continue,
    Break,
    Return(Value<'t>),
}
fn truth(v: &Value<'_>) -> Option<bool> {
    match v {
        Value::Unknown | Value::Affine { .. } | Value::Decoded(_) => None,
        Value::Nil => Some(false),
        Value::Bool(b) => Some(*b),
        _ => Some(true),
    }
}
fn replace_aliases<'t>(env: &mut Env<'t>, old: &Rc<Table<'t>>, new: &Rc<Table<'t>>) {
    for value in env.values_mut() {
        if matches!(value,Value::Table(t) if Rc::ptr_eq(t,old)) {
            *value = Value::Table(new.clone());
        } else if let Value::Function(_, captured) = value {
            replace_aliases(Rc::make_mut(captured), old, new);
        }
    }
}
fn bounded_data(v: &Value<'_>) -> bool {
    let mut stack = vec![(v, 0)];
    let mut visited = 0;
    while let Some((v, depth)) = stack.pop() {
        visited += 1;
        if depth > MAX_DEPTH || visited > MAX_TABLE {
            return false;
        }
        if let Value::Table(t) = v {
            stack.extend(t.values().map(|v| (v, depth + 1)));
        }
    }
    true
}
fn invalidate_native(env: &mut Env<'_>, library: &str) {
    let prefix = format!("{library}.");
    for value in env.values_mut() {
        if matches!(value,Value::Native(n) if n==library || n.starts_with(&prefix)) {
            *value = Value::Unknown;
        }
    }
}
fn table_ids<'t>(root: &Rc<Table<'t>>) -> BTreeSet<usize> {
    let mut ids = BTreeSet::new();
    let mut pending = vec![root];
    while let Some(t) = pending.pop() {
        if !ids.insert(Rc::as_ptr(t) as usize) {
            continue;
        }
        if ids.len() > MAX_TABLE {
            break;
        }
        pending.extend(t.values().filter_map(|v| {
            if let Value::Table(t) = v {
                Some(t)
            } else {
                None
            }
        }));
    }
    ids
}
fn invalidate_table<'t>(env: &mut Env<'t>, old: &Rc<Table<'t>>) {
    let targets = table_ids(old);
    invalidate_tables(env, &targets);
}
fn invalidate_tables(env: &mut Env<'_>, targets: &BTreeSet<usize>) {
    for value in env.values_mut() {
        if let Value::Table(t) = value {
            if !table_ids(t).is_disjoint(targets) {
                *value = Value::Unknown;
            }
        } else if let Value::Function(_, captured) = value {
            invalidate_tables(Rc::make_mut(captured), targets);
        }
    }
}
// Only table captures are supported. Scalar captures can be reassigned across
// scopes; without lexical binding cells those must remain unknown.
fn captures<'t>(function: Node<'t>, env: &Env<'t>, source: &str) -> Rc<Env<'t>> {
    let table_count = env
        .values()
        .filter(|v| matches!(v, Value::Table(_)))
        .count();
    if table_count == 0 {
        return Rc::new(Env::new());
    }
    let mut params: BTreeSet<&str> = BTreeSet::new();
    if let Some(param_list) = function.child_by_field_name("parameters") {
        let mut pc = param_list.walk();
        for p in param_list.named_children(&mut pc) {
            params.insert(text(p, source));
        }
    }
    let mut captured = Env::new();
    let mut cursor = function.walk();
    let mut visited = 0usize;
    loop {
        let node = cursor.node();
        visited += 1;
        if visited > 100_000 {
            return Rc::new(Env::new());
        }
        if node.kind() == "identifier" {
            let ident = text(node, source);
            if !params.contains(ident)
                && !captured.contains_key(ident)
                && let Some(v @ Value::Table(_)) = env.get(ident)
            {
                captured.insert(ident.to_owned(), v.clone());
                if captured.len() == table_count {
                    break;
                }
            }
        }
        if cursor.goto_first_child() {
            continue;
        }
        while !cursor.goto_next_sibling() {
            if !cursor.goto_parent() || cursor.node().id() == function.id() {
                return Rc::new(captured);
            }
        }
    }
    Rc::new(captured)
}

fn quote(bytes: &[u8]) -> String {
    let mut s = String::from("\"");
    for b in bytes {
        match b {
            b'"' | b'\\' => {
                s.push('\\');
                s.push(char::from(*b));
            }
            32..=126 => s.push(char::from(*b)),
            _ => {
                let _ = write!(s, "\\{b:03}");
            }
        }
    }
    s.push('"');
    s
}
fn string(raw: &str) -> Option<Vec<u8>> {
    let b = raw.as_bytes();
    if b.first() == Some(&b'[') {
        let start = raw.find('[')?;
        let rest = raw.get(start + 1..)?;
        let end = rest.find('[')?;
        let eq = rest.get(..end)?;
        if !eq.bytes().all(|c| c == b'=') {
            return None;
        }
        let tail = format!("]{eq}]");
        let body = rest.get(end + 1..)?.strip_suffix(&tail)?;
        return Some(body.strip_prefix('\n').unwrap_or(body).as_bytes().to_vec());
    }
    let (&quote_byte, rest) = b.split_first()?;
    if !matches!(quote_byte, b'\'' | b'"') {
        return None;
    }
    let (&tail_byte, inner) = rest.split_last()?;
    if tail_byte != quote_byte {
        return None;
    }
    let mut out = Vec::new();
    let mut i = 0;
    while let Some(&byte) = inner.get(i) {
        if byte != b'\\' {
            out.push(byte);
            i += 1;
            continue;
        }
        i += 1;
        let c = *inner.get(i)?;
        i += 1;
        match c {
            b'0'..=b'9' => {
                let mut n = u16::from(c - b'0');
                for _ in 0..2 {
                    if let Some(&digit) = inner.get(i)
                        && digit.is_ascii_digit()
                    {
                        n = n * 10 + u16::from(digit - b'0');
                        i += 1;
                    } else {
                        break;
                    }
                }
                out.push(u8::try_from(n).ok()?);
            }
            b'x' => {
                let end = i.checked_add(2)?;
                let hex = std::str::from_utf8(inner.get(i..end)?).ok()?;
                out.push(u8::from_str_radix(hex, 16).ok()?);
                i = end;
            }
            b'n' | b'\n' => out.push(b'\n'),
            b'r' => out.push(b'\r'),
            b't' => out.push(b'\t'),
            b'a' => out.push(7),
            b'b' => out.push(8),
            b'f' => out.push(12),
            b'v' => out.push(11),
            b'z' => {
                while inner.get(i).is_some_and(u8::is_ascii_whitespace) {
                    i += 1;
                }
            }
            b'\r' => {
                if inner.get(i) == Some(&b'\n') {
                    i += 1;
                }
                out.push(b'\n');
            }
            b'\\' | b'"' | b'\'' => out.push(c),
            _ => return None,
        }
    }
    Some(out)
}
impl<'s> Folder<'s> {
    /// Whether evaluation may go on. Once any limit trips, recovery returns
    /// the source unchanged, so all remaining work is skipped.
    fn budget(&mut self, depth: usize) -> bool {
        self.steps += 1;
        let ok = !self.exhausted && self.steps <= MAX_STEPS && depth <= MAX_DEPTH;
        self.exhausted |= !ok;
        ok
    }
    fn edit(&mut self, n: Node<'_>, replacement: String) {
        self.edit_bytes += replacement.len();
        if self.edit_bytes > MAX_EDIT_BYTES {
            self.exhausted = true;
            return;
        }
        self.edits
            .insert((n.start_byte(), n.end_byte()), replacement);
    }
    fn patch(&mut self, n: Node<'_>, v: &Value<'_>, pure: bool) {
        if pure {
            return;
        }
        let rendered = match v {
            Value::Bytes(b) => {
                self.folded_strings += 1;
                Some(quote(b))
            }
            Value::Number(x) if x.is_finite() && x.abs() < 1e20 => Some(format!("({x})")),
            _ => None,
        };
        if let Some(s) = rendered {
            self.edit(n, s);
        }
    }
    fn eval<'t>(
        &mut self,
        n: Node<'t>,
        env: &mut Env<'t>,
        depth: usize,
        pure: bool,
        trace: &mut BlockTrace,
    ) -> Value<'t> {
        if !self.budget(depth) {
            return Value::Unknown;
        }
        let mut v = match n.kind() {
            "number" => text(n, self.source)
                .parse::<f64>()
                .ok()
                .filter(|n| n.is_finite())
                .map_or(Value::Unknown, Value::Number),
            "string" => string(text(n, self.source)).map_or(Value::Unknown, Value::Bytes),
            "nil" => Value::Nil,
            "true" => Value::Bool(true),
            "false" => Value::Bool(false),
            "identifier" => env
                .get(text(n, self.source))
                .filter(|v| pure || !matches!(v, Value::Unknown))
                .cloned()
                .unwrap_or_else(|| {
                    if pure {
                        Value::Unknown
                    } else {
                        Value::Affine {
                            symbol: text(n, self.source).to_string(),
                            mul: 1.,
                            add: 0.,
                        }
                    }
                }),
            "parenthesized_expression" => n.named_child(0).map_or(Value::Unknown, |c| {
                self.eval(c, env, depth + 1, pure, trace)
            }),
            "function_definition" => Value::Function(n, captures(n, env, self.source)),
            "table_constructor" => self.eval_table(n, env, depth, pure, trace),
            "dot_index_expression" | "bracket_index_expression" => {
                self.eval_index(n, env, depth, pure, trace)
            }
            "unary_expression" => {
                let Some(a) = n.child_by_field_name("operand") else {
                    return Value::Unknown;
                };
                let a = self.eval(a, env, depth + 1, pure, trace);
                match (
                    n.child_by_field_name("operator")
                        .map(|x| text(x, self.source)),
                    a,
                ) {
                    (Some("-"), Value::Number(n)) => Value::Number(-n),
                    (Some("#"), Value::Bytes(b)) => Value::Number(b.len() as f64),
                    (Some("#"), Value::Table(t)) => Value::Number(t.sequence_len() as f64),
                    (Some("not"), v) => truth(&v).map_or(Value::Unknown, |v| Value::Bool(!v)),
                    _ => Value::Unknown,
                }
            }
            "binary_expression" => {
                let Some(l) = n.child_by_field_name("left") else {
                    return Value::Unknown;
                };
                let Some(r) = n.child_by_field_name("right") else {
                    return Value::Unknown;
                };
                let op = n
                    .child_by_field_name("operator")
                    .map(|n| text(n, self.source))
                    .unwrap_or("");
                let a = self.eval(l, env, depth + 1, pure, trace);
                let b = self.eval(r, env, depth + 1, pure, trace);
                self.binary(op, a, b, trace)
            }
            "function_call" => self.eval_call(n, env, depth, pure, trace),
            _ => Value::Unknown,
        };
        if let Value::Number(x) = v
            && (!x.is_finite() || x.abs() > 1e20)
        {
            v = Value::Unknown
        }
        // A string costs in proportion to its size: each identifier that
        // names one copies it, and one step per reference let a few hundred
        // references to a megabyte string run for minutes.
        if let Value::Bytes(b) = &v {
            self.steps += b.len() / BYTES_PER_STEP;
        }
        if matches!(
            n.kind(),
            "binary_expression" | "unary_expression" | "function_call" | "identifier"
        ) {
            self.patch(n, &v, pure)
        }
        v
    }
    /// A table constructor's fields, numbered or keyed. An unknown key, an
    /// oversized value or too many fields gives up.
    fn eval_table<'t>(
        &mut self,
        n: Node<'t>,
        env: &mut Env<'t>,
        depth: usize,
        pure: bool,
        trace: &mut BlockTrace,
    ) -> Value<'t> {
        let mut map = Table::default();
        let mut ix = 1;
        for f in children(n) {
            let Some(value) = f.child_by_field_name("value") else {
                continue;
            };
            let v = self.eval(value, env, depth + 1, pure, trace);
            let k = if let Some(name) = f.child_by_field_name("name") {
                if name.kind() == "identifier" && !text(f, self.source).starts_with('[') {
                    Some(Key::Bytes(text(name, self.source).as_bytes().to_vec()))
                } else {
                    key(&self.eval(name, env, depth + 1, pure, trace))
                }
            } else {
                let k = Some(Key::Number(ix));
                ix += 1;
                k
            };
            let Some(k) = k else { return Value::Unknown };
            if !bounded_data(&v) {
                return Value::Unknown;
            }
            map.insert(k, v);
            if map.len() > MAX_TABLE {
                return Value::Unknown;
            }
        }
        Value::Table(Rc::new(map))
    }
    /// `t.f` or `t[k]`: a library member, a table field, or a decoded string that
    /// replaces the expression in the output.
    fn eval_index<'t>(
        &mut self,
        n: Node<'t>,
        env: &mut Env<'t>,
        depth: usize,
        pure: bool,
        trace: &mut BlockTrace,
    ) -> Value<'t> {
        let Some(base) = n.child_by_field_name("table") else {
            return Value::Unknown;
        };
        let Some(field) = n.child_by_field_name("field") else {
            return Value::Unknown;
        };
        let b = self.eval(base, env, depth + 1, pure, trace);
        let f = if n.kind() == "dot_index_expression" {
            Value::Bytes(text(field, self.source).as_bytes().to_vec())
        } else {
            self.eval(field, env, depth + 1, pure, trace)
        };
        match (b, f) {
            (Value::Native(lib), Value::Bytes(k)) => {
                Value::Native(format!("{lib}.{}", String::from_utf8_lossy(&k)))
            }
            (_, Value::Decoded(b)) if !pure => {
                self.decoded_strings += 1;
                self.decoded_bytes += b.len();
                self.printable_bytes += b
                    .iter()
                    .filter(|b| b.is_ascii_graphic() || matches!(**b, b' ' | b'\r' | b'\n' | b'\t'))
                    .count();
                self.edit(n, quote(&b));
                Value::Bytes(b)
            }
            (Value::Table(t), f) => {
                key(&f).map_or(Value::Unknown, |k| t.get(&k).cloned().unwrap_or(Value::Nil))
            }
            _ if !pure => Value::Affine {
                symbol: text(n, self.source).to_string(),
                mul: 1.,
                add: 0.,
            },
            _ => Value::Unknown,
        }
    }
    /// A call to a known helper or library function; an unknown call clobbers the
    /// tables it receives, unless it is the obfuscator's string decryptor.
    fn eval_call<'t>(
        &mut self,
        n: Node<'t>,
        env: &mut Env<'t>,
        depth: usize,
        pure: bool,
        trace: &mut BlockTrace,
    ) -> Value<'t> {
        let Some(name) = n.child_by_field_name("name") else {
            return Value::Unknown;
        };
        let Some(args) = n.child_by_field_name("arguments") else {
            return Value::Unknown;
        };
        let fnv = self.eval(name, env, depth + 1, pure, trace);
        let mut args_vec = Vec::with_capacity(args.named_child_count());
        let mut arg_cursor = args.walk();
        for a in args.named_children(&mut arg_cursor) {
            args_vec.push(self.eval(a, env, depth + 1, pure, trace));
        }
        let args = args_vec;
        match fnv {
            Value::Function(f, captured) => {
                let result = self.helper(f, &args, &captured, depth + 1);
                if matches!(result, Value::Unknown) {
                    for v in captured.values().chain(args.iter()) {
                        if let Value::Table(t) = v {
                            invalidate_table(env, t);
                        }
                    }
                }
                result
            }
            Value::Native(name) => Self::native(&name, &args),
            _ => {
                // An unknown call can mutate any table it receives.
                for a in &args {
                    if let Value::Table(t) = a {
                        invalidate_table(env, t);
                    }
                    if let Value::Native(lib) = a
                        && matches!(lib.as_str(), "math" | "string" | "table")
                    {
                        invalidate_native(env, lib);
                    }
                }
                if !pure
                    && let [Value::Bytes(cipher), Value::Number(seed)] = args.as_slice()
                    && seed.fract() == 0.
                    && *seed >= 0.
                    && *seed < super::prometheus::MOD45
                    && let Some(parameters) = self.cipher
                {
                    Value::Decoded(parameters.decrypt(cipher, *seed))
                } else {
                    Value::Unknown
                }
            }
        }
    }
    #[expect(
        clippy::float_cmp,
        reason = "Lua numbers are IEEE-754 f64; exact comparisons match Lua == / ~= and exact integer moduli"
    )]
    fn binary<'t>(
        &mut self,
        op: &str,
        a: Value<'t>,
        b: Value<'t>,
        trace: &mut BlockTrace,
    ) -> Value<'t> {
        self.discovery.operation(
            op,
            number(&a),
            number(&b),
            matches!(&b, Value::Affine { .. }),
        );
        if let (Value::Bytes(a), Value::Bytes(b)) = (&a, &b) {
            return match op {
                ".." if a.len() + b.len() <= MAX_BYTES => {
                    Value::Bytes([a.as_slice(), b.as_slice()].concat())
                }
                "==" => Value::Bool(a == b),
                "~=" => Value::Bool(a != b),
                _ => Value::Unknown,
            };
        }
        if let (Value::Number(a), Value::Number(b)) = (&a, &b) {
            return match op {
                "+" => Value::Number(a + b),
                "-" => Value::Number(a - b),
                "*" => Value::Number(a * b),
                "/" if *b != 0. => Value::Number(a / b),
                "%" if *b != 0. => Value::Number(a - (a / b).floor() * b),
                "^" if b.abs() < 64. => Value::Number(a.powf(*b)),
                "<" => Value::Bool(a < b),
                "<=" => Value::Bool(a <= b),
                ">" => Value::Bool(a > b),
                ">=" => Value::Bool(a >= b),
                "==" => Value::Bool(a == b),
                "~=" => Value::Bool(a != b),
                _ => Value::Unknown,
            };
        }
        if (op == "and" || op == "or")
            && let Some(t) = truth(&a)
        {
            return if (op == "and" && t) || (op == "or" && !t) {
                b
            } else {
                a
            };
        }
        if matches!(a, Value::Nil) || matches!(b, Value::Nil) {
            if matches!(a, Value::Unknown | Value::Affine { .. })
                || matches!(b, Value::Unknown | Value::Affine { .. })
            {
                return Value::Unknown;
            }
            return match op {
                "==" => Value::Bool(matches!(a, Value::Nil) && matches!(b, Value::Nil)),
                "~=" => Value::Bool(!(matches!(a, Value::Nil) && matches!(b, Value::Nil))),
                _ => Value::Unknown,
            };
        }
        if let (Value::Bool(a), Value::Bool(b)) = (&a, &b) {
            return match op {
                "and" => Value::Bool(*a && *b),
                "or" => Value::Bool(*a || *b),
                _ => Value::Unknown,
            };
        }
        let affine = |v: &Value<'t>| match v {
            Value::Number(n) => Some((String::new(), 0., *n)),
            Value::Affine { symbol, mul, add } => Some((symbol.clone(), *mul, *add)),
            _ => None,
        };
        let (Some((sa, ma, aa)), Some((sb, mb, ab))) = (affine(&a), affine(&b)) else {
            return Value::Unknown;
        };
        let sym = if sa.is_empty() {
            sb.clone()
        } else {
            sa.clone()
        };
        if !sa.is_empty() && !sb.is_empty() && sa != sb {
            return Value::Unknown;
        }
        if op == "%" && mb == 0. {
            if ab == super::prometheus::MOD45 {
                if ma == 1. && aa == 0. {
                    trace.seed45 = true
                } else {
                    self.discovery.lcg45(ma, aa)
                }
            }
            if ab == 255. && ma == 1. && aa == 0. {
                trace.seed255 = true
            }
            if ab == 257. && aa == 0. {
                self.discovery.lcg8(ma)
            }
            return Value::Unknown;
        }
        let (mul, add) = match op {
            "+" => (ma + mb, aa + ab),
            "-" => (ma - mb, aa - ab),
            "*" if ma == 0. => (aa * mb, aa * ab),
            "*" if mb == 0. => (ab * ma, ab * aa),
            _ => return Value::Unknown,
        };
        Value::Affine {
            symbol: sym,
            mul,
            add,
        }
    }
    fn native<'t>(name: &str, a: &[Value<'t>]) -> Value<'t> {
        match (name, a) {
            ("math.floor", [Value::Number(n)]) => Value::Number(n.floor()),
            ("string.len", [Value::Bytes(b)]) => Value::Number(b.len() as f64),
            ("string.char", _) => {
                let mut b = Vec::new();
                for v in a {
                    let Some(byte) = number(v).and_then(whole).and_then(|n| u8::try_from(n).ok())
                    else {
                        return Value::Unknown;
                    };
                    b.push(byte)
                }
                Value::Bytes(b)
            }
            ("string.sub", [Value::Bytes(b), Value::Number(start), Value::Number(end)]) => {
                // Negative indices count from the end; both ends clamp to
                // 1..=len+1. Non-integer indices are not folded.
                let len = b.len() as f64;
                let norm = |x: f64| {
                    let x = if x < 0. { len + x + 1. } else { x };
                    whole(x.clamp(1., len + 1.)).and_then(|n| usize::try_from(n).ok())
                };
                let (Some(l), Some(r)) = (norm(*start), norm(*end)) else {
                    return Value::Unknown;
                };
                Value::Bytes(b.get(l - 1..r.min(b.len())).unwrap_or_default().to_vec())
            }
            ("type", [Value::Bytes(_)]) => Value::Bytes(b"string".to_vec()),
            ("type", [Value::Table(_)]) => Value::Bytes(b"table".to_vec()),
            ("type", [Value::Number(_)]) => Value::Bytes(b"number".to_vec()),
            ("type", [Value::Nil]) => Value::Bytes(b"nil".to_vec()),
            ("table.concat", [Value::Table(t)]) => {
                let mut out = Vec::new();
                for v in t.values() {
                    let Value::Bytes(b) = v else {
                        return Value::Unknown;
                    };
                    if out.len() + b.len() > MAX_BYTES {
                        return Value::Unknown;
                    }
                    out.extend_from_slice(b)
                }
                Value::Bytes(out)
            }
            _ => Value::Unknown,
        }
    }
    fn assign<'t>(
        &mut self,
        n: Node<'t>,
        env: &mut Env<'t>,
        depth: usize,
        pure: bool,
        trace: &mut BlockTrace,
    ) -> bool {
        let Some(vars) = child(n, "variable_list") else {
            return false;
        };
        let expr_list = child(n, "expression_list");
        // Fast path for single-target assignments (the dominant case in loops):
        // avoids allocating three temporary Vecs per statement.
        if vars.named_child_count() == 1
            && expr_list.is_none_or(|e| e.named_child_count() <= 1)
            && let Some(v) = vars.named_child(0)
        {
            let value = expr_list
                .and_then(|e| e.named_child(0))
                .map_or(Value::Nil, |e| self.eval(e, env, depth + 1, pure, trace));
            return self.assign_one(v, value, env, depth, pure, trace);
        }
        let values = expr_list.map(children).unwrap_or_default();
        let evaluated: Vec<_> = values
            .iter()
            .map(|n| self.eval(*n, env, depth + 1, pure, trace))
            .collect();
        for (i, v) in children(vars).iter().enumerate() {
            let value = evaluated.get(i).cloned().unwrap_or(Value::Nil);
            if !self.assign_one(*v, value, env, depth, pure, trace) {
                return false;
            }
        }
        true
    }
    fn assign_one<'t>(
        &mut self,
        v: Node<'t>,
        value: Value<'t>,
        env: &mut Env<'t>,
        depth: usize,
        pure: bool,
        trace: &mut BlockTrace,
    ) -> bool {
        if pure
            && matches!(
                value,
                Value::Unknown | Value::Affine { .. } | Value::Decoded(_)
            )
        {
            return false;
        }
        if let Value::Number(n) = value
            && let Some(byte) = whole(n).and_then(|n| u8::try_from(n).ok())
            && (3..255).contains(&byte)
        {
            trace.bytes.insert(byte);
        }
        match v.kind() {
            "identifier" => {
                let name = text(v, self.source);
                if let Some(Value::Table(old)) = env.get(name).cloned() {
                    for binding in env.values_mut() {
                        if let Value::Function(_, captured) = binding {
                            for v in Rc::make_mut(captured).values_mut() {
                                if matches!(v,Value::Table(t) if Rc::ptr_eq(t,&old)) {
                                    *v = Value::Unknown;
                                }
                            }
                        }
                    }
                }
                if let Some(slot) = env.get_mut(name) {
                    *slot = value;
                } else {
                    let owned = name.to_string();
                    if pure {
                        self.pure_inserted.push(owned.clone());
                    }
                    env.insert(owned, value);
                }
            }
            "dot_index_expression" | "bracket_index_expression" => {
                let Some(base) = v.child_by_field_name("table") else {
                    return false;
                };
                if base.kind() != "identifier" {
                    return false;
                }
                if let Some(Value::Native(lib)) = env.get(text(base, self.source)).cloned() {
                    invalidate_native(env, &lib);
                    return false;
                }
                let Some(ix) = v.child_by_field_name("field") else {
                    return false;
                };
                let ix = if v.kind() == "dot_index_expression" {
                    Value::Bytes(text(ix, self.source).as_bytes().to_vec())
                } else {
                    self.eval(ix, env, depth + 1, pure, trace)
                };
                let Some(k) = key(&ix) else {
                    return false;
                };
                if !bounded_data(&value) {
                    return false;
                }
                let Some(Value::Table(t)) = env.get(text(base, self.source)).cloned() else {
                    return false;
                };
                if t.len() >= MAX_TABLE && !t.contains_key(&k) {
                    return false;
                }
                let mut updated = (*t).clone();
                if matches!(value, Value::Nil) {
                    updated.remove(&k);
                } else {
                    updated.insert(k, value);
                }
                replace_aliases(env, &t, &Rc::new(updated));
            }
            _ => return false,
        }
        true
    }
    fn walk<'t>(&mut self, n: Node<'t>, env: &mut Env<'t>, depth: usize) {
        if !self.budget(depth) {
            return;
        }
        match n.kind() {
            "return_statement" => {
                let mut trace = BlockTrace::default();
                if let Some(expressions) = child(n, "expression_list") {
                    for expression in children(expressions) {
                        self.eval(expression, env, depth + 1, false, &mut trace);
                    }
                }
            }
            "chunk" | "block" => {
                let mut trace = BlockTrace::default();
                for st in children(n) {
                    let inspect_shallow_fns = match st.kind() {
                        "variable_declaration" => {
                            if let Some(a) = child(st, "assignment_statement") {
                                self.assign(a, env, depth + 1, false, &mut trace);
                                true
                            } else if let Some(f) = child(st, "function_declaration") {
                                self.walk(f, env, depth + 1);
                                false
                            } else {
                                if let Some(vl) = child(st, "variable_list") {
                                    let mut vc = vl.walk();
                                    for v in vl.named_children(&mut vc) {
                                        env.insert(
                                            text(v, self.source).to_string(),
                                            Value::Unknown,
                                        );
                                    }
                                }
                                false
                            }
                        }
                        "assignment_statement" => {
                            self.assign(st, env, depth + 1, false, &mut trace);
                            true
                        }
                        "if_statement"
                        | "elseif_statement"
                        | "else_statement"
                        | "while_statement"
                        | "for_statement"
                        | "do_statement"
                        | "function_declaration" => {
                            self.walk(st, env, depth + 1);
                            false
                        }
                        _ => {
                            self.walk(st, env, depth + 1);
                            true
                        }
                    };
                    // Function bodies inside expression statements / assignments
                    // are inspected independently, never called. Control-flow
                    // and function declarations are already walked above.
                    if inspect_shallow_fns {
                        self.walk_shallow_functions(st, env, depth);
                    }
                }
                if trace.seed45
                    && trace.seed255
                    && trace.bytes.len() == 1
                    && let Some(key) = trace.bytes.first()
                {
                    self.discovery.key(*key)
                }
            }
            "function_definition" | "function_declaration" => {
                let mut local = env.clone();
                if let Some(p) = n.child_by_field_name("parameters") {
                    let mut pc = p.walk();
                    for p in p.named_children(&mut pc) {
                        local.remove(text(p, self.source));
                    }
                }
                if let Some(body) = n.child_by_field_name("body") {
                    self.walk(body, &mut local, depth + 1)
                }
                if n.kind() == "function_declaration"
                    && let Some(name) = n.child_by_field_name("name")
                {
                    env.insert(
                        text(name, self.source).to_string(),
                        Value::Function(n, captures(n, env, self.source)),
                    );
                }
            }
            "if_statement" | "elseif_statement" | "else_statement" | "while_statement"
            | "for_statement" | "do_statement" => {
                let mut candidate = env.clone();
                let inserted_mark = self.pure_inserted.len();
                let pure_ok = self
                    .pure_statements(&[n], &mut candidate, depth + 1)
                    .is_some();
                self.pure_inserted.truncate(inserted_mark);
                if pure_ok {
                    *env = candidate;
                    self.walk_shallow_functions_deep(n, env, depth);
                    return;
                }
                let written = self.assigned_names_cached(n);
                for &name in written.iter() {
                    if let Some(Value::Table(table)) = env.get(name).cloned() {
                        invalidate_table(env, &table);
                    }
                    if !matches!(env.get(name), Some(Value::Unknown)) {
                        env.insert(name.to_owned(), Value::Unknown);
                    }
                }
                for c in children(n) {
                    let mut local = env.clone();
                    self.walk(c, &mut local, depth + 1)
                } // Do not carry branch-dependent values beyond the branch.
            }
            _ => {
                let mut trace = BlockTrace::default();
                self.eval(n, env, depth + 1, false, &mut trace);
                for c in children(n) {
                    if matches!(
                        c.kind(),
                        "block" | "function_definition" | "function_declaration"
                    ) {
                        self.walk(c, env, depth + 1)
                    } else {
                        self.walk_shallow_functions(c, env, depth);
                    }
                }
            }
        }
    }

    fn walk_shallow_functions<'t>(&mut self, root: Node<'t>, env: &Env<'t>, depth: usize) {
        self.walk_shallow_functions_inner(root, env, depth, false);
    }

    fn walk_shallow_functions_deep<'t>(&mut self, root: Node<'t>, env: &Env<'t>, depth: usize) {
        self.walk_shallow_functions_inner(root, env, depth, true);
    }

    fn walk_shallow_functions_inner<'t>(
        &mut self,
        root: Node<'t>,
        env: &Env<'t>,
        depth: usize,
        descend_control_flow: bool,
    ) {
        let mut cursor = root.walk();
        if !cursor.goto_first_child() {
            return;
        }
        loop {
            let node = cursor.node();
            let descend = if node.is_named() {
                match node.kind() {
                    "function_definition" | "function_declaration" => {
                        let mut local = env.clone();
                        if let Some(params) = node.child_by_field_name("parameters") {
                            let mut pc = params.walk();
                            for p in params.named_children(&mut pc) {
                                local.remove(text(p, self.source));
                            }
                        }
                        if let Some(body) = node.child_by_field_name("body") {
                            self.walk(body, &mut local, depth + 1);
                        }
                        false
                    }
                    "block" | "chunk" | "if_statement" | "elseif_statement" | "else_statement"
                    | "while_statement" | "for_statement" | "do_statement" => descend_control_flow,
                    _ => true,
                }
            } else {
                false
            };
            if descend && cursor.goto_first_child() {
                continue;
            }
            while !cursor.goto_next_sibling() {
                if !cursor.goto_parent() || cursor.node().id() == root.id() {
                    return;
                }
            }
        }
    }

    fn assigned_names_cached(&mut self, root: Node<'_>) -> Rc<Vec<&'s str>> {
        if let Some((cached, _)) = self.assigned_cache.get(&root.id()) {
            return Rc::clone(cached);
        }
        let mut out = BTreeSet::new();
        let (max_depth, truncated) = self.collect_assigned_names(root, 0, &mut out);
        let names: Rc<Vec<&'s str>> = Rc::new(out.into_iter().collect());
        if !truncated {
            self.assigned_cache
                .insert(root.id(), (Rc::clone(&names), max_depth));
        }
        names
    }

    fn collect_assigned_names(
        &mut self,
        node: Node<'_>,
        depth: usize,
        out: &mut BTreeSet<&'s str>,
    ) -> (usize, bool) {
        if depth > MAX_DEPTH {
            return (0, true);
        }
        if matches!(node.kind(), "function_definition" | "function_declaration") {
            return (0, false);
        }
        if node.kind() == "assignment_statement"
            && let Some(vl) = child(node, "variable_list")
        {
            let mut vc = vl.walk();
            for v in vl.named_children(&mut vc) {
                if v.kind() == "identifier" {
                    out.insert(text(v, self.source));
                } else if matches!(
                    v.kind(),
                    "bracket_index_expression" | "dot_index_expression"
                ) && let Some(base) = v.child_by_field_name("table")
                    && base.kind() == "identifier"
                {
                    out.insert(text(base, self.source));
                }
            }
        }
        let mut max_child_depth = 0usize;
        let mut truncated = false;
        let mut cursor = node.walk();
        for c in node.named_children(&mut cursor) {
            let cacheable = matches!(
                c.kind(),
                "block"
                    | "if_statement"
                    | "elseif_statement"
                    | "else_statement"
                    | "while_statement"
                    | "for_statement"
                    | "do_statement"
            );
            if cacheable
                && let Some((cached, height)) = self.assigned_cache.get(&c.id())
                && depth + 1 + *height <= MAX_DEPTH
            {
                out.extend(cached.iter().copied());
                max_child_depth = max_child_depth.max(*height + 1);
                continue;
            }
            if cacheable {
                let mut sub = BTreeSet::new();
                let (h, sub_trunc) = self.collect_assigned_names(c, depth + 1, &mut sub);
                out.extend(sub.iter().copied());
                if !sub_trunc {
                    self.assigned_cache
                        .insert(c.id(), (Rc::new(sub.into_iter().collect()), h));
                }
                max_child_depth = max_child_depth.max(h + 1);
                truncated |= sub_trunc;
            } else {
                let (h, sub_trunc) = self.collect_assigned_names(c, depth + 1, out);
                max_child_depth = max_child_depth.max(h + 1);
                truncated |= sub_trunc;
            }
        }
        (max_child_depth, truncated)
    }
}
pub(super) fn recover(tree: &tree_sitter::Tree, source: &str, cipher: Option<Cipher>) -> Recovery {
    let mut f = Folder {
        source,
        steps: 0,
        edits: BTreeMap::new(),
        edit_bytes: 0,
        discovery: Discovery::default(),
        cipher,
        decoded_strings: 0,
        decoded_bytes: 0,
        printable_bytes: 0,
        folded_strings: 0,
        exhausted: false,
        assigned_cache: HashMap::new(),
        pure_inserted: Vec::new(),
    };
    let mut env = Env::new();
    for name in ["math", "string", "table", "type", "ipairs"] {
        env.insert(name.to_string(), Value::Native(name.to_string()));
    }
    f.walk(tree.root_node(), &mut env, 0);
    let mut result = String::with_capacity(source.len());
    let mut offset = 0;
    let mut edits: Vec<_> = f.edits.iter().collect();
    edits.sort_unstable_by_key(|((start, end), _)| (*start, std::cmp::Reverse(*end)));
    for ((start, end), replacement) in edits {
        if *start < offset {
            continue;
        }
        result.push_str(&source[offset..*start]);
        result.push_str(replacement);
        offset = *end;
        if result.len() > MAX_BYTES {
            f.exhausted = true;
            break;
        }
    }
    result.push_str(&source[offset..]);
    if result.len() > MAX_BYTES || f.exhausted {
        return Recovery {
            source: source.to_owned(),
            discovery: Discovery::default(),
            decoded_strings: 0,
            decoded_bytes: 0,
            printable_bytes: 0,
        };
    }
    Recovery {
        source: result,
        discovery: f.discovery,
        decoded_strings: f.decoded_strings,
        decoded_bytes: f.decoded_bytes,
        printable_bytes: f.printable_bytes,
    }
}
