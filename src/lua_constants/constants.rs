//! Bounded syntax-only Lua constants. Only data operations are modelled.
//! Unknown calls, mutable captures and unknown branch outcomes are not executed.
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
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
/// Syntax nodes, bindings or tables handled per budget step. The rates keep
/// a step's cost roughly even, so the step limit bounds the running time.
const ITEMS_PER_STEP: usize = 8;
/// Values only looked at per budget step.
const SCANNED_PER_STEP: usize = 64;
/// Longest library member name kept; every one [`Folder::native`] knows is
/// shorter.
const MAX_NATIVE: usize = 64;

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
    Bytes(Rc<[u8]>),
    Bool(bool),
    Table(Rc<Table<'t>>),
    Function(Node<'t>, Rc<Env<'t>>),
    Native(Rc<str>),
    Affine { symbol: &'t str, mul: f64, add: f64 },
    Decoded(Rc<[u8]>),
}
/// Bindings by name, which is always a slice of the source.
type Env<'t> = HashMap<&'t str, Value<'t>>;
/// A block's statements and the sorted names it declares.
struct Scope<'t> {
    statements: Vec<Node<'t>>,
    locals: Vec<&'t str>,
}
/// The distinct names a function's body mentions, in source order, without
/// its parameters.
struct Mentions<'t> {
    names: Vec<&'t str>,
    /// The body was too large to read in full.
    truncated: bool,
}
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
    pure_inserted: Vec<&'s str>,
    /// What each block, function and helper body holds, by node id: a loop
    /// evaluates the same ones many times over.
    scopes: HashMap<usize, Rc<Scope<'s>>>,
    mentions: HashMap<usize, Rc<Mentions<'s>>>,
    pure_shapes: HashMap<usize, bool>,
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
        Value::Bytes(b) => Some(Key::Bytes(b.to_vec())),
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
/// Point every binding of `old`, in `env` and the closures in it, at `new`.
/// Returns the values looked at.
fn replace_aliases<'t>(env: &mut Env<'t>, old: &Rc<Table<'t>>, new: &Value<'t>) -> usize {
    let is_old = |v: &Value<'t>| matches!(v, Value::Table(t) if Rc::ptr_eq(t, old));
    let mut scanned = env.len();
    for value in env.values_mut() {
        if is_old(value) {
            *value = new.clone();
        } else if let Value::Function(_, captured) = value {
            scanned += captured.len();
            // Other snapshots may share the captures: copy them only to
            // change them. A closure captures tables, never closures.
            if captured.values().any(is_old) {
                for v in Rc::make_mut(captured).values_mut().filter(|v| is_old(v)) {
                    *v = new.clone();
                }
            }
        }
    }
    scanned
}
/// Whether `v` nests few enough tables and values to store, and how many
/// values that took to decide.
fn bounded_data(v: &Value<'_>) -> (bool, usize) {
    let mut stack = vec![(v, 0)];
    let mut visited = 0;
    while let Some((v, depth)) = stack.pop() {
        visited += 1;
        if depth > MAX_DEPTH || visited > MAX_TABLE {
            return (false, visited);
        }
        if let Value::Table(t) = v {
            stack.extend(t.values().map(|v| (v, depth + 1)));
        }
    }
    (true, visited)
}
/// Forget `library` and its members. Returns the values looked at.
fn invalidate_native(env: &mut Env<'_>, library: &str) -> usize {
    let prefix = format!("{library}.");
    for value in env.values_mut() {
        if matches!(value,Value::Native(n) if **n==*library || n.starts_with(&prefix)) {
            *value = Value::Unknown;
        }
    }
    env.len()
}
/// The tables reachable from `root`, by address, and the budget steps spent
/// finding them.
fn table_ids(root: &Rc<Table<'_>>) -> (HashSet<usize>, usize) {
    let mut ids = HashSet::new();
    let mut scanned = 0;
    let mut pending = vec![root];
    while let Some(t) = pending.pop() {
        if !ids.insert(Rc::as_ptr(t) as usize) {
            continue;
        }
        if ids.len() > MAX_TABLE {
            break;
        }
        scanned += t.len();
        pending.extend(t.values().filter_map(|v| {
            if let Value::Table(t) = v {
                Some(t)
            } else {
                None
            }
        }));
    }
    let steps = ids.len() / ITEMS_PER_STEP + scanned / SCANNED_PER_STEP;
    (ids, steps)
}
/// Forget every binding from which `old`, or a table it reaches, can be
/// reached. Returns the budget steps spent.
fn invalidate_table<'t>(env: &mut Env<'t>, old: &Rc<Table<'t>>) -> usize {
    let (targets, mut steps) = table_ids(old);
    // Aliases of one table share its answer.
    let mut known = HashMap::new();
    let mut reaches = |v: &Value<'t>| {
        let Value::Table(t) = v else { return false };
        *known.entry(Rc::as_ptr(t)).or_insert_with(|| {
            let (ids, spent) = table_ids(t);
            steps += spent;
            !ids.is_disjoint(&targets)
        })
    };
    let mut scanned = env.len();
    for value in env.values_mut() {
        if reaches(value) {
            *value = Value::Unknown;
        } else if let Value::Function(_, captured) = value {
            scanned += captured.len();
            let stale: Vec<_> = captured
                .iter()
                .filter(|(_, v)| reaches(v))
                .map(|(name, _)| *name)
                .collect();
            if !stale.is_empty() {
                let captured = Rc::make_mut(captured);
                for name in stale {
                    captured.insert(name, Value::Unknown);
                }
            }
        }
    }
    steps + scanned / SCANNED_PER_STEP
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
    /// Spend `steps` on work done inside one evaluation step.
    fn charge(&mut self, steps: usize) {
        self.steps = self.steps.saturating_add(steps);
        self.exhausted |= self.steps > MAX_STEPS;
    }
    /// A copy of `env` for a scope of its own.
    fn snapshot(&mut self, env: &Env<'s>) -> Env<'s> {
        self.charge(env.len() / ITEMS_PER_STEP);
        env.clone()
    }
    /// The named children of `n`, charged for: comments may outnumber the
    /// children that get evaluated.
    fn children(&mut self, n: Node<'s>) -> Vec<Node<'s>> {
        self.charge(n.named_child_count() / ITEMS_PER_STEP);
        children(n)
    }
    fn child(&mut self, n: Node<'s>, kind: &str) -> Option<Node<'s>> {
        self.charge(n.named_child_count() / ITEMS_PER_STEP);
        child(n, kind)
    }
    fn bounded_data(&mut self, v: &Value<'s>) -> bool {
        let (bounded, visited) = bounded_data(v);
        self.charge(visited / SCANNED_PER_STEP);
        bounded
    }
    fn invalidate_table(&mut self, env: &mut Env<'s>, old: &Rc<Table<'s>>) {
        let steps = invalidate_table(env, old);
        self.charge(steps);
    }
    fn invalidate_native(&mut self, env: &mut Env<'s>, library: &str) {
        let scanned = invalidate_native(env, library);
        self.charge(scanned / SCANNED_PER_STEP);
    }
    /// Apply `change` to `table`, bound to `name`, as every alias sees it.
    fn write_table(
        &mut self,
        env: &mut Env<'s>,
        name: &str,
        table: Rc<Table<'s>>,
        change: impl FnOnce(&mut Table<'s>),
    ) {
        if let Some(Value::Table(bound)) = env.get_mut(name)
            && Rc::ptr_eq(bound, &table)
        {
            drop(table);
            // Nothing else holds the table, so no copy is needed. Loops that
            // shuffle a table write to it thousands of times.
            if let Some(owned) = Rc::get_mut(bound) {
                change(owned);
                return;
            }
            let table = Rc::clone(bound);
            self.copy_table(env, &table, change);
        } else {
            self.copy_table(env, &table, change);
        }
    }
    /// Apply `change` to a copy of `table` that replaces it in `env`.
    /// Snapshots elsewhere keep the original.
    fn copy_table(
        &mut self,
        env: &mut Env<'s>,
        table: &Rc<Table<'s>>,
        change: impl FnOnce(&mut Table<'s>),
    ) {
        self.charge(table.copy_steps());
        let mut updated = (**table).clone();
        change(&mut updated);
        let scanned = replace_aliases(env, table, &Value::Table(Rc::new(updated)));
        self.charge(scanned / SCANNED_PER_STEP);
    }
    /// The names `function` mentions, read from its body once.
    fn mentions(&mut self, function: Node<'s>) -> Rc<Mentions<'s>> {
        if let Some(known) = self.mentions.get(&function.id()) {
            return Rc::clone(known);
        }
        // Parameters start out seen, so they are never listed.
        let mut seen: HashSet<&str> = function
            .child_by_field_name("parameters")
            .map(children)
            .unwrap_or_default()
            .into_iter()
            .map(|p| text(p, self.source))
            .collect();
        let mut mentions = Mentions {
            names: Vec::new(),
            truncated: false,
        };
        let mut cursor = function.walk();
        let mut visited = 0usize;
        'walk: loop {
            let node = cursor.node();
            visited += 1;
            if visited > 100_000 {
                mentions.truncated = true;
                break;
            }
            if node.kind() == "identifier" {
                let name = text(node, self.source);
                if seen.insert(name) {
                    mentions.names.push(name);
                }
            }
            if cursor.goto_first_child() {
                continue;
            }
            while !cursor.goto_next_sibling() {
                if !cursor.goto_parent() || cursor.node().id() == function.id() {
                    break 'walk;
                }
            }
        }
        self.charge(visited / ITEMS_PER_STEP);
        let mentions = Rc::new(mentions);
        self.mentions.insert(function.id(), Rc::clone(&mentions));
        mentions
    }
    /// The tables in `env` that `function` captures. Scalar captures can be
    /// reassigned across scopes; without lexical binding cells those must
    /// remain unknown.
    fn captures(&mut self, function: Node<'s>, env: &Env<'s>) -> Rc<Env<'s>> {
        self.charge(env.len() / SCANNED_PER_STEP);
        let table_count = env
            .values()
            .filter(|v| matches!(v, Value::Table(_)))
            .count();
        let mut captured = Env::new();
        if table_count == 0 {
            return Rc::new(captured);
        }
        let mentions = self.mentions(function);
        self.charge(mentions.names.len() / ITEMS_PER_STEP);
        for &name in &mentions.names {
            if let Some(v @ Value::Table(_)) = env.get(name) {
                captured.insert(name, v.clone());
                if captured.len() == table_count {
                    return Rc::new(captured);
                }
            }
        }
        if mentions.truncated {
            // A capture past the end of what was read would be missing.
            captured.clear();
        }
        Rc::new(captured)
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
    fn eval(
        &mut self,
        n: Node<'s>,
        env: &mut Env<'s>,
        depth: usize,
        pure: bool,
        trace: &mut BlockTrace,
    ) -> Value<'s> {
        if !self.budget(depth) {
            return Value::Unknown;
        }
        self.charge(n.named_child_count() / ITEMS_PER_STEP);
        if matches!(n.kind(), "number" | "string") {
            self.charge(n.byte_range().len() / BYTES_PER_STEP);
        }
        let mut v = match n.kind() {
            "number" => text(n, self.source)
                .parse::<f64>()
                .ok()
                .filter(|n| n.is_finite())
                .map_or(Value::Unknown, Value::Number),
            "string" => {
                string(text(n, self.source)).map_or(Value::Unknown, |b| Value::Bytes(b.into()))
            }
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
                            symbol: text(n, self.source),
                            mul: 1.,
                            add: 0.,
                        }
                    }
                }),
            "parenthesized_expression" => n.named_child(0).map_or(Value::Unknown, |c| {
                self.eval(c, env, depth + 1, pure, trace)
            }),
            "function_definition" => Value::Function(n, self.captures(n, env)),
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
        // A string costs in proportion to its size: whatever uses it reads
        // it, and one step per reference let a few hundred references to a
        // megabyte string run for minutes.
        if let Value::Bytes(b) = &v {
            self.charge(b.len() / BYTES_PER_STEP);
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
    fn eval_table(
        &mut self,
        n: Node<'s>,
        env: &mut Env<'s>,
        depth: usize,
        pure: bool,
        trace: &mut BlockTrace,
    ) -> Value<'s> {
        let mut map = Table::default();
        let mut ix = 1;
        // Finding a field's parts takes several lookups, comments included.
        self.charge(n.named_child_count() / 2);
        for f in children(n) {
            self.charge(f.named_child_count() / ITEMS_PER_STEP);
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
            if !self.bounded_data(&v) {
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
    fn eval_index(
        &mut self,
        n: Node<'s>,
        env: &mut Env<'s>,
        depth: usize,
        pure: bool,
        trace: &mut BlockTrace,
    ) -> Value<'s> {
        let Some(base) = n.child_by_field_name("table") else {
            return Value::Unknown;
        };
        let Some(field) = n.child_by_field_name("field") else {
            return Value::Unknown;
        };
        let b = self.eval(base, env, depth + 1, pure, trace);
        let f = if n.kind() == "dot_index_expression" {
            let name = text(field, self.source);
            self.charge(name.len() / BYTES_PER_STEP);
            Value::Bytes(name.as_bytes().into())
        } else {
            self.eval(field, env, depth + 1, pure, trace)
        };
        match (b, f) {
            // Names past the limit match nothing, and a loop could grow one
            // without end.
            (Value::Native(lib), Value::Bytes(k)) if lib.len() + k.len() < MAX_NATIVE => {
                Value::Native(format!("{lib}.{}", String::from_utf8_lossy(&k)).into())
            }
            (Value::Native(_), Value::Bytes(_)) => Value::Unknown,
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
                symbol: text(n, self.source),
                mul: 1.,
                add: 0.,
            },
            _ => Value::Unknown,
        }
    }
    /// A call to a known helper or library function; an unknown call clobbers the
    /// tables it receives, unless it is the obfuscator's string decryptor.
    fn eval_call(
        &mut self,
        n: Node<'s>,
        env: &mut Env<'s>,
        depth: usize,
        pure: bool,
        trace: &mut BlockTrace,
    ) -> Value<'s> {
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
                            self.invalidate_table(env, t);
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
                        self.invalidate_table(env, t);
                    }
                    if let Value::Native(lib) = a
                        && matches!(&**lib, "math" | "string" | "table")
                    {
                        self.invalidate_native(env, lib);
                    }
                }
                if !pure
                    && let [Value::Bytes(cipher), Value::Number(seed)] = args.as_slice()
                    && seed.fract() == 0.
                    && *seed >= 0.
                    && *seed < super::prometheus::MOD45
                    && let Some(parameters) = self.cipher
                {
                    Value::Decoded(parameters.decrypt(cipher, *seed).into())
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
    fn binary(
        &mut self,
        op: &str,
        a: Value<'s>,
        b: Value<'s>,
        trace: &mut BlockTrace,
    ) -> Value<'s> {
        self.discovery.operation(
            op,
            number(&a),
            number(&b),
            matches!(&b, Value::Affine { .. }),
        );
        if let (Value::Bytes(a), Value::Bytes(b)) = (&a, &b) {
            return match op {
                ".." if a.len() + b.len() <= MAX_BYTES => {
                    Value::Bytes([&**a, &**b].concat().into())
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
        let affine = |v: &Value<'s>| match v {
            Value::Number(n) => Some(("", 0., *n)),
            Value::Affine { symbol, mul, add } => Some((*symbol, *mul, *add)),
            _ => None,
        };
        let (Some((sa, ma, aa)), Some((sb, mb, ab))) = (affine(&a), affine(&b)) else {
            return Value::Unknown;
        };
        let sym = if sa.is_empty() { sb } else { sa };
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
    fn native(name: &str, a: &[Value<'s>]) -> Value<'s> {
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
                Value::Bytes(b.into())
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
                Value::Bytes(b.get(l - 1..r.min(b.len())).unwrap_or_default().into())
            }
            ("type", [Value::Bytes(_)]) => Value::Bytes(b"string"[..].into()),
            ("type", [Value::Table(_)]) => Value::Bytes(b"table"[..].into()),
            ("type", [Value::Number(_)]) => Value::Bytes(b"number"[..].into()),
            ("type", [Value::Nil]) => Value::Bytes(b"nil"[..].into()),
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
                Value::Bytes(out.into())
            }
            _ => Value::Unknown,
        }
    }
    fn assign(
        &mut self,
        n: Node<'s>,
        env: &mut Env<'s>,
        depth: usize,
        pure: bool,
        trace: &mut BlockTrace,
    ) -> bool {
        let Some(vars) = self.child(n, "variable_list") else {
            return false;
        };
        let expr_list = self.child(n, "expression_list");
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
        let values = expr_list.map(|e| self.children(e)).unwrap_or_default();
        let evaluated: Vec<_> = values
            .iter()
            .map(|n| self.eval(*n, env, depth + 1, pure, trace))
            .collect();
        for (i, v) in self.children(vars).iter().enumerate() {
            let value = evaluated.get(i).cloned().unwrap_or(Value::Nil);
            if !self.assign_one(*v, value, env, depth, pure, trace) {
                return false;
            }
        }
        true
    }
    fn assign_one(
        &mut self,
        v: Node<'s>,
        value: Value<'s>,
        env: &mut Env<'s>,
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
                    // A closure that captured the old table now sees whatever
                    // this name holds; other names keep the table.
                    let mut scanned = env.len();
                    for binding in env.values_mut() {
                        if let Value::Function(_, captured) = binding {
                            scanned += captured.len();
                            let is_old =
                                |v: &Value<'s>| matches!(v, Value::Table(t) if Rc::ptr_eq(t, &old));
                            if captured.values().any(is_old) {
                                for v in Rc::make_mut(captured).values_mut().filter(|v| is_old(v)) {
                                    *v = Value::Unknown;
                                }
                            }
                        }
                    }
                    self.charge(scanned / SCANNED_PER_STEP);
                }
                if let Some(slot) = env.get_mut(name) {
                    *slot = value;
                } else {
                    if pure {
                        self.pure_inserted.push(name);
                    }
                    env.insert(name, value);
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
                    self.invalidate_native(env, &lib);
                    return false;
                }
                let Some(ix) = v.child_by_field_name("field") else {
                    return false;
                };
                self.charge(v.named_child_count() / ITEMS_PER_STEP);
                let ix = if v.kind() == "dot_index_expression" {
                    let name = text(ix, self.source);
                    self.charge(name.len() / BYTES_PER_STEP);
                    Value::Bytes(name.as_bytes().into())
                } else {
                    self.eval(ix, env, depth + 1, pure, trace)
                };
                let Some(k) = key(&ix) else {
                    return false;
                };
                if !self.bounded_data(&value) {
                    return false;
                }
                let name = text(base, self.source);
                let Some(Value::Table(t)) = env.get(name).cloned() else {
                    return false;
                };
                if t.len() >= MAX_TABLE && !t.contains_key(&k) {
                    return false;
                }
                self.write_table(env, name, t, |table| {
                    if matches!(value, Value::Nil) {
                        table.remove(&k);
                    } else {
                        table.insert(k, value);
                    }
                });
            }
            _ => return false,
        }
        true
    }
    fn walk(&mut self, n: Node<'s>, env: &mut Env<'s>, depth: usize) {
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
                                        env.insert(text(v, self.source), Value::Unknown);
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
                        "return_statement" => {
                            self.walk(st, env, depth + 1);
                            true
                        }
                        // The walk inspects the functions in any other
                        // statement; repeating that here would double the work
                        // at each level of nested callbacks.
                        _ => {
                            self.walk(st, env, depth + 1);
                            false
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
                let mut local = self.snapshot(env);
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
                    let function = Value::Function(n, self.captures(n, env));
                    env.insert(text(name, self.source), function);
                }
            }
            "if_statement" | "elseif_statement" | "else_statement" | "while_statement"
            | "for_statement" | "do_statement" => {
                let mut candidate = self.snapshot(env);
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
                // Nested blocks each hold a snapshot; keep only the one in use.
                drop(candidate);
                let written = self.assigned_names_cached(n);
                self.charge(written.len() / ITEMS_PER_STEP);
                for &name in written.iter() {
                    if self.exhausted {
                        return;
                    }
                    if let Some(Value::Table(table)) = env.get(name).cloned() {
                        self.invalidate_table(env, &table);
                    }
                    if !matches!(env.get(name), Some(Value::Unknown)) {
                        env.insert(name, Value::Unknown);
                    }
                }
                for c in children(n) {
                    let mut local = self.snapshot(env);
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

    fn walk_shallow_functions(&mut self, root: Node<'s>, env: &Env<'s>, depth: usize) {
        self.walk_shallow_functions_inner(root, env, depth, false);
    }

    fn walk_shallow_functions_deep(&mut self, root: Node<'s>, env: &Env<'s>, depth: usize) {
        self.walk_shallow_functions_inner(root, env, depth, true);
    }

    fn walk_shallow_functions_inner(
        &mut self,
        root: Node<'s>,
        env: &Env<'s>,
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
                        if self.exhausted {
                            return;
                        }
                        let mut local = self.snapshot(env);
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
        scopes: HashMap::new(),
        mentions: HashMap::new(),
        pure_shapes: HashMap::new(),
    };
    let mut env = Env::new();
    for name in ["math", "string", "table", "type", "ipairs"] {
        env.insert(name, Value::Native(name.into()));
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
        tracing::debug!(
            steps = f.steps,
            edit_bytes = f.edit_bytes,
            output = result.len(),
            "Lua constant folding abandoned at its work limit"
        );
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
