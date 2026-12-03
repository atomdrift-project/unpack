//! Rewrite a js-confuser output with its concealed constants put back.
//!
//! js-confuser moves every literal out of the code: "duplicate literals
//! removal" hoists them into arrays (`T[0x1f]`), optionally rotated by a
//! `push(shift())` helper; index accessors (`function A(p){return
//! T[p<-72?p- -83:p-37]}`) hide the index arithmetic; String Concealing
//! stores each string basE91-encoded under a shuffled alphabet behind a
//! cached accessor (`S(0x12)`); String Compression joins them into one LZW or
//! LZString blob; and String Splitting cuts each string into pieces joined
//! with `+`. This module finds those pieces by shape rather than by name, so
//! renamed and minified variants reduce the same way, and replaces each
//! constant call or index with the literal it produces, then folds adjacent
//! string literals. The decoders themselves run natively; every other
//! function is evaluated by a small interpreter that knows literals,
//! arithmetic, comparisons, `if`/`return`, object and array literals, and
//! nothing else: no loops, no globals, no I/O. A function it cannot evaluate
//! keeps its call. Nothing is executed and every step is bounded.
use super::lex::{Kind, Lexed, lex};
use std::cell::RefCell;
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

/// Most tokens lexed; 12 MiB of minified output is ~3.5M.
pub(super) const MAX_TOKENS: usize = 8_000_000;
/// Deepest scope chain followed.
const MAX_SCOPE_DEPTH: usize = 4096;
/// Largest function body (in tokens) the interpreter will run.
const MAX_BODY: usize = 4096;
/// Interpreter steps per top-level site and in total.
const SITE_FUEL: usize = 200_000;
const TOTAL_FUEL: usize = 200_000_000;
/// Nested interpreted calls.
const MAX_CALL_DEPTH: usize = 12;
/// Calls a function may fail before it is no longer tried.
const MAX_FAILURES: u32 = 24;
const MAX_TABLE: usize = 1 << 20;
const MAX_OBJECT: usize = 1 << 16;
/// Characters a decoder may produce in total.
const MAX_DECODED: usize = 64 * 1024 * 1024;
/// Largest rewritten source.
const MAX_OUTPUT: usize = 48 * 1024 * 1024;
const BASE91_LEN: usize = 91;
/// Concealed strings decoded before a reduction is worth reporting.
const MIN_DECODED: usize = 8;
/// Or table strings substituted, for outputs without String Concealing.
const MIN_TABLE_STRINGS: usize = 64;

/// A reduced source and what went into it.
pub(super) struct Reduction {
    pub(super) source: String,
    /// Concealed strings put back (basE91, LZW or LZString), readable or not.
    pub(super) decoded: usize,
    /// Every string a decoder produced, in the order they were first made.
    pub(super) strings: Vec<String>,
}

#[derive(Clone, Debug)]
enum Value {
    Undefined,
    Null,
    Bool(bool),
    Num(f64),
    Str(Rc<str>),
    Obj(Rc<RefCell<Object>>),
    Func(Callee),
    /// A value the interpreter skipped over (an unevaluated branch, or a
    /// function expression): any use of it fails.
    Opaque,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Callee {
    User(usize),
    Base91(usize),
    Lzw,
    Rotate,
    LzString,
}

#[derive(Debug, Default)]
struct Object {
    array: bool,
    items: Vec<Value>,
    props: Vec<(Rc<str>, Value)>,
}

impl Object {
    fn array(items: Vec<Value>) -> Self {
        Self {
            array: true,
            items,
            props: Vec::new(),
        }
    }

    fn get(&self, key: &str) -> Value {
        if let Some(index) = array_index(key)
            && let Some(v) = self.items.get(index)
        {
            return v.clone();
        }
        if self.array && key == "length" {
            return Value::Num(usize_f64(self.items.len()));
        }
        self.props
            .iter()
            .find(|(k, _)| &**k == key)
            .map_or(Value::Undefined, |(_, v)| v.clone())
    }

    fn has(&self, key: &str) -> bool {
        array_index(key).is_some_and(|i| i < self.items.len())
            || (self.array && key == "length")
            || self.props.iter().any(|(k, _)| &**k == key)
    }

    fn set(&mut self, key: &str, value: Value) -> Option<()> {
        if let Some(index) = array_index(key) {
            if let Some(slot) = self.items.get_mut(index) {
                *slot = value;
                return Some(());
            }
            if index == self.items.len() && index < MAX_OBJECT {
                self.items.push(value);
                return Some(());
            }
        }
        if self.array && key == "length" {
            // `args.length = n` in a masked function: no observable effect
            // on the slots the interpreter reads.
            return Some(());
        }
        if let Some(slot) = self.props.iter_mut().find(|(k, _)| &**k == key) {
            slot.1 = value;
        } else {
            if self.props.len() >= MAX_OBJECT {
                return None;
            }
            self.props.push((key.into(), value));
        }
        Some(())
    }
}

fn array_index(key: &str) -> Option<usize> {
    if key.is_empty() || key.len() > 9 || (key.len() > 1 && key.starts_with('0')) {
        return None;
    }
    key.bytes()
        .all(|b| b.is_ascii_digit())
        .then(|| key.parse().ok())
        .flatten()
}

#[expect(clippy::cast_precision_loss, reason = "indices are far below 2^53")]
fn usize_f64(n: usize) -> f64 {
    n as f64
}

/// A finite integral `f64` as an index, if it is one.
#[expect(
    clippy::cast_possible_truncation,
    clippy::cast_sign_loss,
    reason = "range and integrality are checked first"
)]
fn f64_index(n: f64) -> Option<usize> {
    (n.is_finite() && n >= 0.0 && n.fract() == 0.0 && n < 4_294_967_295.0).then_some(n as usize)
}

/// JavaScript `ToInt32`.
#[expect(
    clippy::cast_possible_truncation,
    clippy::cast_sign_loss,
    reason = "the value is reduced modulo 2^32 first, so it is non-negative and fits"
)]
fn to_i32(n: f64) -> i32 {
    if !n.is_finite() {
        return 0;
    }
    let m = n.trunc().rem_euclid(4_294_967_296.0);
    (m as u32).cast_signed()
}

fn to_u32(n: f64) -> u32 {
    to_i32(n).cast_unsigned()
}

/// JavaScript `Number::toString` for the values these outputs use.
fn number_text(n: f64) -> String {
    if n.is_nan() {
        "NaN".into()
    } else if n.is_infinite() {
        if n > 0.0 { "Infinity" } else { "-Infinity" }.into()
    } else if n.fract() == 0.0 && n.abs() < 1e21 {
        if n == 0.0 {
            "0".into()
        } else {
            format!("{n:.0}")
        }
    } else {
        format!("{n}")
    }
}

/// A JavaScript numeric literal's value.
pub(super) fn parse_number(text: &str) -> Option<f64> {
    let text = text.replace('_', "");
    let lower = text.to_ascii_lowercase();
    for (prefix, radix) in [("0x", 16), ("0o", 8), ("0b", 2)] {
        if let Some(digits) = lower.strip_prefix(prefix) {
            return u64::from_str_radix(digits, radix).ok().map(|n| {
                #[expect(clippy::cast_precision_loss, reason = "JavaScript numbers are f64")]
                let f = n as f64;
                f
            });
        }
    }
    if lower.ends_with('n') {
        return None;
    }
    // Legacy octal (`017`) never appears in generated output; read decimal.
    lower.parse().ok()
}

impl Value {
    fn str(s: &str) -> Self {
        Self::Str(s.into())
    }

    fn truthy(&self) -> Option<bool> {
        Some(match self {
            Self::Undefined | Self::Null => false,
            Self::Bool(b) => *b,
            Self::Num(n) => *n != 0.0 && !n.is_nan(),
            Self::Str(s) => !s.is_empty(),
            Self::Obj(_) | Self::Func(_) => true,
            Self::Opaque => return None,
        })
    }

    fn number(&self) -> Option<f64> {
        Some(match self {
            Self::Undefined => f64::NAN,
            Self::Null => 0.0,
            Self::Bool(b) => f64::from(u8::from(*b)),
            Self::Num(n) => *n,
            Self::Str(s) => {
                let t = s.trim();
                if t.is_empty() {
                    0.0
                } else {
                    parse_number(t).unwrap_or(f64::NAN)
                }
            }
            Self::Obj(_) | Self::Func(_) | Self::Opaque => return None,
        })
    }

    fn text(&self) -> Option<String> {
        Some(match self {
            Self::Undefined => "undefined".into(),
            Self::Null => "null".into(),
            Self::Bool(b) => b.to_string(),
            Self::Num(n) => number_text(*n),
            Self::Str(s) => s.to_string(),
            Self::Obj(_) | Self::Func(_) | Self::Opaque => return None,
        })
    }

    fn type_name(&self) -> Option<&'static str> {
        Some(match self {
            Self::Undefined => "undefined",
            Self::Null | Self::Obj(_) => "object",
            Self::Bool(_) => "boolean",
            Self::Num(_) => "number",
            Self::Str(_) => "string",
            Self::Func(_) => "function",
            Self::Opaque => return None,
        })
    }

    /// The source literal for a primitive value.
    fn literal(&self) -> Option<String> {
        Some(match self {
            Self::Undefined => "undefined".into(),
            Self::Null => "null".into(),
            Self::Bool(b) => b.to_string(),
            Self::Num(n) => {
                let text = number_text(*n);
                if text.starts_with('-') {
                    format!("({text})")
                } else {
                    text
                }
            }
            Self::Str(s) => serde_json::to_string(&**s).ok()?,
            Self::Obj(_) | Self::Func(_) | Self::Opaque => return None,
        })
    }
}

fn strict_equal(a: &Value, b: &Value) -> Option<bool> {
    Some(match (a, b) {
        (Value::Opaque, _) | (_, Value::Opaque) => return None,
        (Value::Undefined, Value::Undefined) | (Value::Null, Value::Null) => true,
        (Value::Bool(x), Value::Bool(y)) => x == y,
        #[expect(clippy::float_cmp, reason = "JavaScript equality is exact")]
        (Value::Num(x), Value::Num(y)) => x == y,
        (Value::Str(x), Value::Str(y)) => x == y,
        (Value::Obj(x), Value::Obj(y)) => Rc::ptr_eq(x, y),
        (Value::Func(x), Value::Func(y)) => x == y,
        _ => false,
    })
}

fn loose_equal(a: &Value, b: &Value) -> Option<bool> {
    match (a, b) {
        (Value::Undefined | Value::Null, Value::Undefined | Value::Null) => Some(true),
        (Value::Undefined | Value::Null, _) | (_, Value::Undefined | Value::Null) => {
            strict_equal(a, b)
        }
        (Value::Obj(_) | Value::Func(_), _) | (_, Value::Obj(_) | Value::Func(_)) => {
            strict_equal(a, b)
        }
        (Value::Str(_), Value::Str(_)) => strict_equal(a, b),
        #[expect(clippy::float_cmp, reason = "JavaScript equality is exact")]
        _ => Some(a.number()? == b.number()?),
    }
}

type Binding<'a> = (u32, &'a str);

struct Function {
    params: Vec<usize>,
    rest: bool,
    /// A destructuring parameter: the interpreter does not bind those.
    patterned: bool,
    /// Token range strictly inside the body braces.
    body: (usize, usize),
    scope: u32,
}

struct Program<'a> {
    lexed: Lexed<'a>,
    parent: Vec<u32>,
    scope_at: Vec<u32>,
    declared: HashSet<Binding<'a>>,
    /// Identifier tokens by name, property names excluded.
    occurrences: HashMap<&'a str, Vec<u32>>,
    /// Tokens that name a variable in a `var`/`let`/`const` list.
    declaration_tokens: HashSet<usize>,
    /// The function whose body scope each scope is.
    scope_function: HashMap<u32, usize>,
    functions: HashMap<Binding<'a>, usize>,
    defs: Vec<Function>,
    natives: HashMap<Binding<'a>, Callee>,
    tables: HashMap<Binding<'a>, usize>,
    table_values: Vec<Rc<Vec<Value>>>,
    /// Whether each table came out of a decompressor or decoder.
    table_decoded: Vec<bool>,
    /// Strings decoders produced while tables were built.
    table_strings: Vec<String>,
    caches: HashSet<Binding<'a>>,
    /// Undeclared names (properties of a `with` scope) that hold the one
    /// decompressed string table: `obj.T = blob.split("|")`.
    named_tables: HashMap<&'a str, usize>,
    alphabets: Vec<[u8; 128]>,
}

/// Rewrite `source`, or `None` when it has no js-confuser constants to put
/// back.
pub(super) fn reduce(source: &str) -> Option<Reduction> {
    let lexed = lex(source, MAX_TOKENS)?;
    let mut program = Program::new(lexed)?;
    program.find_natives();
    program.find_caches();
    program.find_split_tables();
    program.find_tables();
    program.find_alphabets_in_tables();
    let has_alphabet = !program.alphabets.is_empty();
    let has_lzw = program.natives.values().any(|c| *c == Callee::Lzw);
    if program.tables.is_empty()
        && program.named_tables.is_empty()
        && !has_alphabet
        && !has_lzw
    {
        return None;
    }
    let mut run = Run::new(&program);
    for text in &program.table_strings {
        run.record(&text.as_str().into());
    }
    let rewritten = run.rewrite()?;
    let source = fold_concatenation(&rewritten).unwrap_or(rewritten);
    let readable = run
        .strings
        .iter()
        .filter(|s| super::readable_text(s))
        .count();
    if readable < MIN_DECODED && run.table_strings < MIN_TABLE_STRINGS {
        return None;
    }
    Some(Reduction {
        source,
        decoded: run.decoded,
        strings: run.strings,
    })
}

impl<'a> Program<'a> {
    fn new(lexed: Lexed<'a>) -> Option<Self> {
        let n = lexed.tokens.len();
        let mut program = Self {
            lexed,
            parent: vec![0],
            scope_at: vec![0; n],
            declared: HashSet::new(),
            occurrences: HashMap::new(),
            declaration_tokens: HashSet::new(),
            scope_function: HashMap::new(),
            functions: HashMap::new(),
            defs: Vec::new(),
            natives: HashMap::new(),
            tables: HashMap::new(),
            table_values: Vec::new(),
            table_decoded: Vec::new(),
            table_strings: Vec::new(),
            caches: HashSet::new(),
            named_tables: HashMap::new(),
            alphabets: Vec::new(),
        };
        program.build_scopes()?;
        program.index_names();
        program.declare();
        Some(program)
    }

    fn word(&self, i: usize) -> &'a str {
        self.lexed.text(i)
    }

    /// The parameter tokens in the group `(open, close)`, and whether the
    /// last is a rest parameter.
    fn params(&self, open: usize, close: usize) -> (Vec<usize>, bool) {
        let mut out = Vec::new();
        let mut rest = false;
        let mut i = open + 1;
        while i < close {
            if let Some(p) = self.lexed.partner(i)
                && p > i
            {
                i = p + 1;
                continue;
            }
            if self.lexed.kind(i) == Some(Kind::Ident)
                && (i == open + 1 || self.lexed.is(i - 1, ",") || self.lexed.is(i - 1, "..."))
            {
                rest = self.lexed.is(i - 1, "...");
                out.push(i);
            }
            i += 1;
        }
        (out, rest)
    }

    /// Every name a parameter list or destructuring pattern `(open, close)`
    /// binds, nested patterns included: an identifier that starts an element
    /// (after `(`, `[`, `{`, `,`, `...` or a `key:`) and is not itself a key.
    fn pattern_names(&self, open: usize, close: usize) -> Vec<usize> {
        let mut out = Vec::new();
        let mut i = open + 1;
        while i < close {
            if self.lexed.kind(i) == Some(Kind::Ident) {
                let starts = ["(", "[", "{", ",", "...", ":"]
                    .iter()
                    .any(|p| self.lexed.is(i - 1, p));
                let ends = [",", "]", "}", ")", "="].iter().any(|p| self.lexed.is(i + 1, p));
                // `= default` values are expressions: skip to the element end.
                if starts && ends {
                    out.push(i);
                }
                if self.lexed.is(i + 1, "=") {
                    i = self.expression_end(i + 2, close);
                    continue;
                }
            }
            i += 1;
        }
        out
    }

    /// Function scopes: a `{` after a parameter list or `=>`, and the
    /// extent of an expression-bodied arrow function.
    fn build_scopes(&mut self) -> Option<()> {
        let n = self.lexed.tokens.len();
        // (start, end, params) per scope, in start order.
        let mut spans: Vec<(usize, usize, Vec<usize>)> = Vec::new();
        for i in 0..n {
            if self.lexed.is(i, "{") && i > 0 {
                let close = self.lexed.partner(i)?;
                if self.lexed.is(i - 1, ")") {
                    let open = self.lexed.partner(i - 1)?;
                    let before = open.checked_sub(1);
                    let control = before.is_some_and(|b| {
                        ["if", "for", "while", "switch", "with"]
                            .iter()
                            .any(|w| self.lexed.is_word(b, w))
                    });
                    if !control {
                        spans.push((i, close, self.pattern_names(open, i - 1)));
                    }
                } else if self.lexed.is(i - 1, "=>") {
                    spans.push((i, close, self.arrow_params(i - 1)));
                }
            } else if self.lexed.is(i, "=>") && !self.lexed.is(i + 1, "{") {
                let end = self.expression_end(i + 1, n);
                spans.push((i, end, self.arrow_params(i)));
            }
        }
        spans.sort_by_key(|s| s.0);
        let mut stack: Vec<(u32, usize)> = vec![(0, n)];
        let mut next = spans.iter().peekable();
        for i in 0..n {
            while stack.last().is_some_and(|&(_, end)| end < i) {
                stack.pop();
            }
            while let Some((start, end, params)) = next.next_if(|s| s.0 == i) {
                let id = u32::try_from(self.parent.len()).ok()?;
                let parent = stack.last().map_or(0, |s| s.0);
                self.parent.push(parent);
                if stack.len() > MAX_SCOPE_DEPTH {
                    return None;
                }
                stack.push((id, *end));
                for &p in params {
                    let name = self.word(p);
                    self.declared.insert((id, name));
                }
                let _ = start;
            }
            if let Some(slot) = self.scope_at.get_mut(i) {
                *slot = stack.last().map_or(0, |s| s.0);
            }
        }
        // Parameter tokens belong to the scope they declare into.
        for (start, end, params) in &spans {
            let _ = end;
            let scope = self.scope_at.get(*start).copied().unwrap_or(0);
            for &p in params {
                if let Some(slot) = self.scope_at.get_mut(p) {
                    *slot = scope;
                }
            }
        }
        Some(())
    }

    fn arrow_params(&self, arrow: usize) -> Vec<usize> {
        let Some(before) = arrow.checked_sub(1) else {
            return Vec::new();
        };
        if self.lexed.is(before, ")")
            && let Some(open) = self.lexed.partner(before)
        {
            return self.pattern_names(open, before);
        }
        if self.lexed.kind(before) == Some(Kind::Ident) {
            return vec![before];
        }
        Vec::new()
    }

    /// The end of the expression starting at `i`: the first `,` or `;` at
    /// its own depth, or the bracket that closes around it.
    fn expression_end(&self, mut i: usize, limit: usize) -> usize {
        while i < limit {
            if let Some(p) = self.lexed.partner(i) {
                if p < i {
                    return i;
                }
                i = p + 1;
                continue;
            }
            if self.lexed.is(i, ",") || self.lexed.is(i, ";") {
                return i;
            }
            i += 1;
        }
        limit
    }

    fn declare(&mut self) {
        let n = self.lexed.tokens.len();
        let mut expressions = Vec::new();
        let mut i = 0;
        while i < n {
            let word = self.word(i);
            if self.lexed.kind(i) != Some(Kind::Ident) {
                i += 1;
                continue;
            }
            match word {
                "function" => {
                    let generator = self.lexed.is(i + 1, "*");
                    let j = if generator { i + 2 } else { i + 1 };
                    let named =
                        self.lexed.kind(j) == Some(Kind::Ident) && self.lexed.is(j + 1, "(");
                    let open = if named { j + 1 } else { j };
                    let scope = self.scope_at.get(i).copied().unwrap_or(0);
                    if named {
                        self.declared.insert((scope, self.word(j)));
                    }
                    if self.lexed.is(open, "(")
                        && let Some(close) = self.lexed.partner(open)
                        && self.lexed.is(close + 1, "{")
                        && let Some(end) = self.lexed.partner(close + 1)
                    {
                        let (params, rest) = self.params(open, close);
                        let patterned = (open + 1..close).any(|t| {
                            (self.lexed.is(t, "[") || self.lexed.is(t, "{"))
                                && !self.lexed.is(t - 1, "=")
                        });
                        let def = self.defs.len();
                        let body_scope = self.scope_at.get(close + 1).copied().unwrap_or(0);
                        self.defs.push(Function {
                            params,
                            rest,
                            patterned,
                            body: (close + 2, end),
                            scope: body_scope,
                        });
                        self.scope_function.insert(body_scope, def);
                        if generator {
                        } else if named && !self.expression_position(i) {
                            self.functions.insert((scope, self.word(j)), def);
                        } else {
                            expressions.push((i, def));
                        }
                    }
                }
                "var" | "let" | "const" => {
                    let scope = self.scope_at.get(i).copied().unwrap_or(0);
                    let mut j = i + 1;
                    loop {
                        if (self.lexed.is(j, "[") || self.lexed.is(j, "{"))
                            && let Some(close) = self.lexed.partner(j)
                        {
                            for name in self.pattern_names(j, close) {
                                self.declared.insert((scope, self.word(name)));
                                self.declaration_tokens.insert(name);
                            }
                            j = close + 1;
                        } else if self.lexed.kind(j) == Some(Kind::Ident) {
                            self.declared.insert((scope, self.word(j)));
                            self.declaration_tokens.insert(j);
                            j += 1;
                        } else {
                            break;
                        }
                        if self.lexed.is(j, "=") {
                            j = self.expression_end(j + 1, n);
                        }
                        if !self.lexed.is(j, ",") {
                            break;
                        }
                        j += 1;
                    }
                }
                "catch" if self.lexed.is(i + 1, "(") => {
                    if let Some(close) = self.lexed.partner(i + 1)
                        && self.lexed.is(close + 1, "{")
                    {
                        let scope = self.scope_at.get(close + 1).copied().unwrap_or(0);
                        for p in self.pattern_names(i + 1, close) {
                            self.declared.insert((scope, self.word(p)));
                        }
                    }
                }
                _ => {}
            }
            i += 1;
        }
        for (function, def) in expressions {
            self.bind_expression(function, def);
        }
    }

    /// Whether the `function` keyword at `i` starts an expression rather
    /// than a declaration.
    fn expression_position(&self, i: usize) -> bool {
        let Some(prev) = i.checked_sub(1) else {
            return false;
        };
        match self.lexed.kind(prev) {
            Some(Kind::Punct) => !matches!(self.word(prev), ";" | "{" | "}"),
            Some(Kind::Ident) => matches!(self.word(prev), "return" | "typeof" | "void" | "new"),
            _ => false,
        }
    }

    /// `NAME = function(...){...}`, or `NAME = wrap(function(...){...}, n)`
    /// where `wrap` sets the function's length and returns it.
    fn bind_expression(&mut self, function: usize, def: usize) {
        let mut at = function;
        if at >= 4
            && self.lexed.is(at - 1, "(")
            && self.lexed.kind(at - 2) == Some(Kind::Ident)
            && self.lexed.is(at - 3, "=")
            && self.returns_first_parameter(self.resolve(self.word(at - 2), at - 2))
        {
            at -= 2;
        }
        if at >= 2 && self.lexed.is(at - 1, "=") && self.lexed.kind(at - 2) == Some(Kind::Ident) {
            let name_at = at - 2;
            if name_at > 0 && (self.lexed.is(name_at - 1, ".") || self.lexed.is(name_at - 1, "?."))
            {
                return;
            }
            let binding = self.resolve(self.word(name_at), name_at);
            if !self.functions.contains_key(&binding) && self.single_assignment(binding) {
                self.functions.insert(binding, def);
            }
        }
    }

    /// A helper ending in `return <its first parameter>`.
    fn returns_first_parameter(&self, binding: Binding<'a>) -> bool {
        let Some(f) = self.functions.get(&binding).and_then(|&d| self.defs.get(d)) else {
            return false;
        };
        let Some(&first) = f.params.first() else {
            return false;
        };
        let mut last = f.body.1;
        if last > f.body.0 && self.lexed.is(last - 1, ";") {
            last -= 1;
        }
        last >= f.body.0 + 2
            && self.lexed.is_word(last - 2, "return")
            && self.word(last - 1) == self.word(first)
    }

    fn resolve(&self, name: &'a str, at: usize) -> Binding<'a> {
        let mut scope = self.scope_at.get(at).copied().unwrap_or(0);
        for _ in 0..MAX_SCOPE_DEPTH {
            if self.declared.contains(&(scope, name)) || scope == 0 {
                return (scope, name);
            }
            scope = self.parent.get(scope as usize).copied().unwrap_or(0);
        }
        (0, name)
    }

    fn index_names(&mut self) {
        let lx = &self.lexed;
        for i in 0..lx.tokens.len() {
            if lx.kind(i) != Some(Kind::Ident) {
                continue;
            }
            if i > 0 && (lx.is(i - 1, ".") || lx.is(i - 1, "?.")) {
                continue;
            }
            // An object literal key: `{name: v}` or `, name: v`.
            if lx.is(i + 1, ":") && i > 0 && (lx.is(i - 1, "{") || lx.is(i - 1, ",")) {
                continue;
            }
            if let Ok(at) = u32::try_from(i) {
                self.occurrences.entry(lx.text(i)).or_default().push(at);
            }
        }
    }

    /// Identifier tokens that refer to `binding`, declarations included.
    fn uses(&self, binding: Binding<'a>) -> impl Iterator<Item = usize> + '_ {
        self.occurrences
            .get(binding.1)
            .into_iter()
            .flatten()
            .map(|&i| i as usize)
            .filter(move |&i| self.resolve(binding.1, i) == binding)
    }

    /// Whether every use of `binding` other than its assignments and
    /// declarations indexes it, and it is assigned exactly once.
    fn indexed_once(&self, binding: Binding<'a>, writable: bool) -> bool {
        let mut assignments = 0;
        for u in self.uses(binding) {
            if self.assignment_at(u) {
                assignments += 1;
                if assignments > 1 {
                    return false;
                }
            } else if self.declaration_tokens.contains(&u) {
            } else if !(self.lexed.is(u + 1, "[")
                && self
                    .lexed
                    .partner(u + 1)
                    .is_some_and(|close| writable || !self.writes_at(close + 1)))
            {
                return false;
            }
        }
        assignments == 1
    }

    /// An assignment to the identifier at `i`, other than a reset to
    /// `undefined` (js-confuser clears a variable before its real value).
    fn assignment_at(&self, i: usize) -> bool {
        self.lexed.is(i + 1, "=")
            && !(i > 0 && self.lexed.is(i - 1, "."))
            && !(self.lexed.is_word(i + 2, "void") && self.lexed.kind(i + 3) == Some(Kind::Number))
            && !self.lexed.is_word(i + 2, "undefined")
    }

    fn single_assignment(&self, binding: Binding<'a>) -> bool {
        self.uses(binding)
            .filter(|&i| self.assignment_at(i))
            .count()
            <= 1
    }

    /// The binding a function definition is known by.
    fn def_bindings(&self) -> HashMap<usize, Binding<'a>> {
        self.functions.iter().map(|(&b, &d)| (d, b)).collect()
    }

    fn find_natives(&mut self) {
        let mut found = Vec::new();
        for (&binding, &def) in &self.functions {
            let Some(f) = self.defs.get(def) else {
                continue;
            };
            let (start, end) = f.body;
            if end - start > 400 {
                continue;
            }
            let arity = f.params.len();
            let words: HashSet<&str> = (start..end)
                .filter(|&i| self.lexed.kind(i) == Some(Kind::Ident))
                .map(|i| self.word(i))
                .collect();
            let strings: Vec<String> = (start..end).filter_map(|i| self.lexed.string(i)).collect();
            let has = |w: &str| words.contains(w) || strings.iter().any(|s| s == w);
            if arity >= 2 && end - start <= 80 && has("push") && has("shift") {
                found.push((binding, Callee::Rotate));
            } else if arity == 1
                && has("charCodeAt")
                && has("split")
                && has("join")
                && strings.iter().any(String::is_empty)
                && strings.iter().any(|s| s == "|")
            {
                found.push((binding, Callee::Lzw));
            }
        }
        found.sort_by(|a, b| a.0.cmp(&b.0));
        self.natives.extend(found);
        let literals: Vec<(usize, [u8; 128])> = (0..self.lexed.tokens.len())
            .filter(|&i| {
                self.lexed.kind(i) == Some(Kind::Str)
                    && self
                        .lexed
                        .tokens
                        .get(i)
                        .is_some_and(|t| t.end - t.start >= 93)
            })
            .filter_map(|i| Some((i, alphabet_index(&self.lexed.string(i)?)?)))
            .take(256)
            .collect();
        self.bind_decoders(literals);
    }

    /// Make the innermost one-argument function around each alphabet a
    /// basE91 decoder.
    fn bind_decoders(&mut self, alphabets: Vec<(usize, [u8; 128])>) {
        let bindings = self.def_bindings();
        for (at, alphabet) in alphabets {
            let mut scope = self.scope_at.get(at).copied().unwrap_or(0);
            for _ in 0..MAX_SCOPE_DEPTH {
                if scope == 0 {
                    break;
                }
                if let Some(&def) = self.scope_function.get(&scope)
                    && let Some(&binding) = bindings.get(&def)
                    && let Some(f) = self.defs.get(def)
                    && (f.params.len() == 1 || f.rest)
                    && f.body.1 - f.body.0 <= MAX_BODY * 4
                {
                    if !self.natives.contains_key(&binding) {
                        let index = self.alphabets.len();
                        self.alphabets.push(alphabet);
                        self.natives.insert(binding, Callee::Base91(index));
                    }
                    break;
                }
                scope = self.parent.get(scope as usize).copied().unwrap_or(0);
            }
        }
    }

    /// `NAME = {}` assigned once, and only ever indexed: a decode cache.
    fn find_caches(&mut self) {
        let n = self.lexed.tokens.len();
        let mut found = Vec::new();
        for i in 1..n {
            if self.lexed.is(i, "=")
                && self.lexed.is(i + 1, "{")
                && self.lexed.is(i + 2, "}")
                && self.lexed.kind(i - 1) == Some(Kind::Ident)
                && !(i >= 2 && self.lexed.is(i - 2, "."))
            {
                let binding = self.resolve(self.word(i - 1), i - 1);
                if self.indexed_once(binding, true) {
                    found.push(binding);
                }
            }
        }
        self.caches.extend(found);
    }

    /// Bindings assigned once with an array the interpreter can build: a
    /// literal array, a rotated one, one returned by a function, or a
    /// decompressed string table. Every other use must index it.
    fn find_tables(&mut self) {
        let n = self.lexed.tokens.len();
        let mut candidates = Vec::new();
        let mut seen = HashSet::new();
        for i in 1..n {
            if !self.lexed.is(i, "=") || self.lexed.kind(i - 1) != Some(Kind::Ident) {
                continue;
            }
            if i >= 2 && (self.lexed.is(i - 2, ".") || self.lexed.is(i - 2, "?.")) {
                continue;
            }
            let start = i + 1;
            let end = self.expression_end(start, n);
            if !self.table_initializer(start, end) {
                continue;
            }
            let binding = self.resolve(self.word(i - 1), i - 1);
            if self.natives.contains_key(&binding)
                || !seen.insert(binding)
                || !self.indexed_once(binding, false)
            {
                continue;
            }
            candidates.push((binding, start, end));
        }
        // A table may be built from another (a blob function reading the
        // literal table), so evaluate in rounds until nothing new appears.
        for _ in 0..3 {
            let mut values = Vec::new();
            let strings = {
                let mut run = Run::new(self);
                run.body_limit = MAX_TABLE * 2;
                for &(binding, start, end) in &candidates {
                    if self.tables.contains_key(&binding) {
                        continue;
                    }
                    run.site_decodes = 0;
                    if let Some(table) = run.table_value(start, end) {
                        values.push((binding, table, run.site_decodes > 0));
                    }
                }
                run.strings
            };
            self.table_strings.extend(strings);
            if values.is_empty() {
                break;
            }
            for (binding, table, decoded) in values {
                let index = self.table_values.len();
                self.table_values.push(Rc::new(table));
                self.table_decoded.push(decoded);
                self.tables.insert(binding, index);
            }
        }
    }

    /// js-confuser's String Compression under control-flow flattening: the
    /// table is a property of a `with` scope object, split from the one
    /// LZString blob in the file, so no declaration names it. With exactly
    /// one blob, every `NAME = x.split("|")` names that table.
    fn find_split_tables(&mut self) {
        if !self.lexed.source.contains("decompressFromUTF16") {
            return;
        }
        let n = self.lexed.tokens.len();
        let mut budget = MAX_DECODED;
        let mut blobs = Vec::new();
        for i in 0..n {
            if self.lexed.kind(i) == Some(Kind::Str)
                && self.lexed.tokens.get(i).is_some_and(|t| t.end - t.start > 64)
                && let Some(text) = self.lexed.string(i)
                && super::looks_utf16_compressed(&text)
                && let Some(decoded) = super::decompress_utf16(&text, &mut budget)
            {
                blobs.push(decoded);
                if blobs.len() > 1 {
                    return;
                }
            }
        }
        let Some(blob) = blobs.pop() else {
            return;
        };
        let mut names = Vec::new();
        for i in 0..n.saturating_sub(6) {
            if self.lexed.kind(i) == Some(Kind::Ident)
                && self.lexed.is(i + 1, "=")
                && self.lexed.kind(i + 2) == Some(Kind::Ident)
                && self.lexed.is(i + 3, ".")
                && self.lexed.is_word(i + 4, "split")
                && self.lexed.is(i + 5, "(")
                && self.lexed.string(i + 6).as_deref() == Some("|")
                && self.lexed.is(i + 7, ")")
                && !self.declared.contains(&self.resolve(self.word(i), i))
            {
                names.push(self.word(i));
            }
        }
        if names.is_empty() {
            return;
        }
        let index = self.table_values.len();
        self.table_values
            .push(Rc::new(blob.split('|').map(Value::str).collect()));
        self.table_decoded.push(true);
        for piece in blob.split('|') {
            self.table_strings.push(piece.to_string());
        }
        for name in names {
            self.named_tables.insert(name, index);
        }
    }

    fn writes_at(&self, i: usize) -> bool {
        self.lexed.kind(i) == Some(Kind::Punct)
            && matches!(
                self.word(i),
                "=" | "+="
                    | "-="
                    | "*="
                    | "/="
                    | "%="
                    | "|="
                    | "&="
                    | "^="
                    | "<<="
                    | ">>="
                    | ">>>="
                    | "**="
                    | "&&="
                    | "||="
                    | "??="
                    | "++"
                    | "--"
            )
    }

    fn table_initializer(&self, start: usize, end: usize) -> bool {
        if self.lexed.is(start, "[") {
            return self.lexed.partner(start) == Some(end - 1) && end - start > 2;
        }
        let called = self.lexed.is(start + 1, "(")
            || (self.lexed.is(start + 1, "[")
                && self.lexed.string(start + 2).as_deref() == Some("call")
                && self.lexed.is(start + 3, "]"))
            || (self.lexed.is(start + 1, ".") && self.lexed.is_word(start + 2, "call"));
        if self.lexed.kind(start) == Some(Kind::Ident) && called {
            let binding = self.resolve(self.word(start), start);
            if matches!(self.natives.get(&binding), Some(Callee::Rotate))
                || self
                    .functions
                    .get(&binding)
                    .and_then(|&d| self.defs.get(d))
                    .is_some_and(|f| f.params.is_empty())
            {
                return true;
            }
        }
        // A decompressed table: LZString's UTF-16 decompressor near the
        // start, or an LZW decompressor called last (`L(B())`, or glue
        // handed `(B, L)`).
        let lz = |i: usize| {
            (self.lexed.kind(i) == Some(Kind::Ident) && self.word(i) == "decompressFromUTF16")
                || self.lexed.string(i).as_deref() == Some("decompressFromUTF16")
        };
        let lzw = |i: usize| {
            self.lexed.kind(i) == Some(Kind::Ident)
                && matches!(
                    self.natives.get(&self.resolve(self.word(i), i)),
                    Some(Callee::Lzw)
                )
        };
        if (start..end.min(start + 16)).any(lz) {
            return true;
        }
        let last = end - 1;
        if !self.lexed.is(last, ")") {
            return false;
        }
        let Some(open) = self.lexed.partner(last) else {
            return false;
        };
        (open.saturating_sub(1)..last.min(open + 64)).any(lzw)
    }

    /// Decoders whose alphabet sits in a table rather than a literal.
    fn find_alphabets_in_tables(&mut self) {
        let any = self.table_values.iter().any(|t| {
            t.iter()
                .any(|v| matches!(v, Value::Str(s) if alphabet_index(s).is_some()))
        });
        if !any {
            return;
        }
        let mut found = Vec::new();
        for i in 0..self.lexed.tokens.len() {
            if self.lexed.kind(i) == Some(Kind::Ident)
                && self.lexed.is(i + 1, "[")
                && self.lexed.kind(i + 2) == Some(Kind::Number)
                && self.lexed.is(i + 3, "]")
                && let Some(&t) = self.tables.get(&self.resolve(self.word(i), i))
                && let Some(index) = parse_number(self.word(i + 2)).and_then(f64_index)
                && let Some(Value::Str(s)) = self.table_values.get(t).and_then(|v| v.get(index))
                && let Some(alphabet) = alphabet_index(s)
            {
                found.push((i, alphabet));
                if found.len() >= 256 {
                    break;
                }
            }
        }
        self.bind_decoders(found);
    }
}

/// The index of each character of a basE91 alphabet: 91 distinct printable
/// ASCII characters.
fn alphabet_index(text: &str) -> Option<[u8; 128]> {
    if text.len() != BASE91_LEN {
        return None;
    }
    let mut index = [u8::MAX; 128];
    let mut seen = 0u128;
    for (position, byte) in text.bytes().enumerate() {
        if !(0x20..0x7f).contains(&byte) || seen & (1 << byte) != 0 {
            return None;
        }
        seen |= 1 << byte;
        *index.get_mut(usize::from(byte))? = u8::try_from(position).ok()?;
    }
    Some(index)
}

/// LZW decompression as js-confuser's runtime does it: UTF-16 code units,
/// codes from 256, an unknown code meaning "previous phrase plus its first
/// unit". Dictionary entries are spans of the output, so memory is linear.
fn lzw(text: &str, budget: &mut usize) -> Option<String> {
    let units: Vec<u16> = text.encode_utf16().collect();
    let (&first, rest) = units.split_first()?;
    let mut out: Vec<u16> = vec![first];
    let mut dict: Vec<(usize, usize)> = Vec::new();
    let mut old = (0usize, 1usize);
    for &unit in rest {
        let start = out.len();
        if unit < 256 {
            out.push(unit);
        } else if let Some(&(s, l)) = dict.get(usize::from(unit) - 256) {
            *budget = budget.checked_sub(l)?;
            out.extend_from_within(s..s + l);
        } else {
            *budget = budget.checked_sub(old.1 + 1)?;
            out.extend_from_within(old.0..old.0 + old.1);
            out.push(*out.get(old.0)?);
        }
        // oldPhrase + first unit of this phrase: contiguous in the output.
        dict.push((old.0, old.1 + 1));
        old = (start, out.len() - start);
    }
    Some(String::from_utf16_lossy(&out))
}

/// basE91 decoding under `index`, then UTF-8.
fn base91(text: &str, index: &[u8; 128]) -> Option<String> {
    let mut out = Vec::with_capacity(text.len());
    let (mut bits, mut count, mut value): (u32, u32, Option<u32>) = (0, 0, None);
    for byte in text.bytes() {
        let Some(&digit) = index.get(usize::from(byte)) else {
            continue;
        };
        if digit == u8::MAX {
            continue;
        }
        let digit = u32::from(digit);
        match value.take() {
            None => value = Some(digit),
            Some(low) => {
                let v = low + digit * 91;
                bits |= v << count;
                count += if v & 8191 > 88 { 13 } else { 14 };
                loop {
                    out.push(bits.to_le_bytes()[0]);
                    bits >>= 8;
                    count -= 8;
                    if count <= 7 {
                        break;
                    }
                }
            }
        }
    }
    if let Some(low) = value {
        out.push((bits | low << count).to_le_bytes()[0]);
    }
    String::from_utf8(out).ok()
}

/// Control flow out of a statement.
enum Flow {
    Normal,
    Return(Value),
}

/// An assignable place an expression denotes.
#[derive(Clone)]
enum Place<'a> {
    None,
    Local(&'a str),
    Member(Rc<RefCell<Object>>, Rc<str>),
}

struct Frame<'a> {
    /// The function scope whose locals live here; `None` at top level.
    scope: Option<u32>,
    locals: HashMap<&'a str, Value>,
}

struct Run<'p, 'a> {
    p: &'p Program<'a>,
    fuel: usize,
    total: usize,
    depth: usize,
    failures: Vec<u32>,
    successes: Vec<u32>,
    memo: HashMap<usize, Option<(Value, usize)>>,
    body_limit: usize,
    /// Decoder calls made while evaluating the current site.
    site_decodes: usize,
    decoded_budget: usize,
    decoded: usize,
    table_strings: usize,
    strings: Vec<String>,
    seen: HashSet<Rc<str>>,
}

impl<'p, 'a> Run<'p, 'a> {
    fn new(p: &'p Program<'a>) -> Self {
        Self {
            p,
            fuel: SITE_FUEL,
            total: TOTAL_FUEL,
            depth: 0,
            failures: vec![0; p.defs.len()],
            successes: vec![0; p.defs.len()],
            memo: HashMap::new(),
            body_limit: MAX_BODY,
            site_decodes: 0,
            decoded_budget: MAX_DECODED,
            decoded: 0,
            table_strings: 0,
            strings: Vec::new(),
            seen: HashSet::new(),
        }
    }

    fn tick(&mut self) -> Option<()> {
        self.fuel = self.fuel.checked_sub(1)?;
        self.total = self.total.checked_sub(1)?;
        Some(())
    }

    fn lx(&self) -> &'p Lexed<'a> {
        &self.p.lexed
    }

    fn record(&mut self, text: &Rc<str>) {
        if self.seen.insert(text.clone()) {
            self.strings.push(text.to_string());
        }
    }

    /// Evaluate a table initializer `[start, end)` to its array.
    fn table_value(&mut self, start: usize, end: usize) -> Option<Vec<Value>> {
        self.fuel = SITE_FUEL * 4;
        let mut frame = Frame {
            scope: None,
            locals: HashMap::new(),
        };
        let value = match self.expr(&mut frame, start, end, 2, true) {
            Some((value, next, _)) if next == end => value,
            _ => self.decompressed_table(start, end)?,
        };
        let Value::Obj(object) = value else {
            return None;
        };
        let object = object.borrow();
        if !object.array || object.items.len() > MAX_TABLE || object.items.is_empty() {
            return None;
        }
        object
            .items
            .iter()
            .all(|v| !matches!(v, Value::Obj(_) | Value::Func(_) | Value::Opaque))
            .then(|| object.items.clone())
    }

    /// An initializer that hands a blob function and an LZW decompressor to
    /// glue the interpreter cannot follow: `L(B())` directly.
    fn decompressed_table(&mut self, start: usize, end: usize) -> Option<Value> {
        let p = self.p;
        let mut lzw = None;
        let mut blobs = Vec::new();
        let last = end.checked_sub(1)?;
        let open = p.lexed.partner(last).filter(|&o| o < last && o >= start)?;
        for i in open.saturating_sub(1)..last.min(open + 64) {
            if p.lexed.kind(i) != Some(Kind::Ident) || (i > 0 && p.lexed.is(i - 1, ".")) {
                continue;
            }
            let binding = p.resolve(p.word(i), i);
            if let Some(Callee::Lzw) = p.natives.get(&binding) {
                lzw = Some(Callee::Lzw);
            } else if let Some(&def) = p.functions.get(&binding)
                && p.defs
                    .get(def)
                    .is_some_and(|f| f.params.is_empty() || (f.rest && f.params.len() == 1))
            {
                blobs.push(def);
            }
        }
        let lzw = lzw?;
        for def in blobs.into_iter().take(4) {
            self.fuel = SITE_FUEL * 4;
            if let Some(Value::Str(blob)) = self.call(Callee::User(def), Vec::new())
                && let Some(table) = self.call(lzw, vec![Value::Str(blob)])
            {
                return Some(table);
            }
        }
        None
    }

    /// The source with every constant site replaced by its literal.
    fn rewrite(&mut self) -> Option<String> {
        let lx = self.lx();
        let source = lx.source;
        let n = lx.tokens.len();
        let mut out = String::with_capacity(source.len());
        let mut copied = 0usize;
        let mut i = 0;
        while i < n {
            if self.total == 0 {
                break;
            }
            if let Some((end, literal)) = self.try_site(i) {
                let start = lx.tokens.get(i)?.start as usize;
                out.push_str(source.get(copied..start)?);
                out.push_str(&literal);
                copied = lx.tokens.get(end)?.end as usize;
                i = end + 1;
                if out.len() > MAX_OUTPUT {
                    return None;
                }
                continue;
            }
            i += 1;
        }
        out.push_str(source.get(copied..)?);
        Some(out)
    }

    /// A substitutable site at `i`: the index of its last token and literal.
    fn try_site(&mut self, i: usize) -> Option<(usize, String)> {
        let lx = self.lx();
        if lx.kind(i) != Some(Kind::Ident) {
            return None;
        }
        if i > 0 && (lx.is(i - 1, ".") || lx.is(i - 1, "?.") || lx.is_word(i - 1, "function")) {
            return None;
        }
        let open = i + 1;
        if !(lx.is(open, "[") || lx.is(open, "(")) {
            return None;
        }
        let binding = self.p.resolve(lx.text(i), i);
        let table = lx.is(open, "[")
            && (self.p.tables.contains_key(&binding)
                || (self.p.named_tables.contains_key(lx.text(i))
                    && !self.p.declared.contains(&binding)));
        let call = lx.is(open, "(")
            && (self.p.natives.contains_key(&binding)
                || self
                    .p
                    .functions
                    .get(&binding)
                    .is_some_and(|&d| self.callable(d)));
        if !table && !call {
            return None;
        }
        let close = lx.partner(open)?;
        self.fuel = SITE_FUEL;
        self.site_decodes = 0;
        let value = self.site(i)?;
        let literal = value.literal()?;
        if let Value::Str(s) = &value {
            if self.site_decodes > 0 {
                self.decoded += 1;
                self.record(s);
            } else {
                self.table_strings += 1;
            }
        }
        Some((close, literal))
    }

    fn callable(&self, def: usize) -> bool {
        let Some(f) = self.p.defs.get(def) else {
            return false;
        };
        let failures = self.failures.get(def).copied().unwrap_or(0);
        let successes = self.successes.get(def).copied().unwrap_or(0);
        !f.patterned
            && f.body.1 - f.body.0 <= self.body_limit
            && !(failures >= MAX_FAILURES && successes == 0)
    }

    /// Evaluate the site at `i` (`T[...]` or `F(...)`) at top level.
    fn site(&mut self, i: usize) -> Option<Value> {
        if let Some(hit) = self.memo.get(&i).cloned() {
            let (value, decodes) = hit?;
            self.site_decodes += decodes;
            return Some(value);
        }
        let mut frame = Frame {
            scope: None,
            locals: HashMap::new(),
        };
        let close = self.lx().partner(i + 1)?;
        let before = self.site_decodes;
        let result = self
            .expr(&mut frame, i, close + 1, 18, true)
            .and_then(|(v, next, _)| (next == close + 1).then_some(v));
        let decodes = self.site_decodes - before;
        self.memo.insert(i, result.clone().map(|v| (v, decodes)));
        result
    }

    /// Evaluate the expression at `i` (bounded by `end`) whose operators
    /// bind at least as tightly as `min`. With `live` false the expression
    /// is only parsed. Returns the value, the next token, and the place it
    /// names.
    fn expr(
        &mut self,
        frame: &mut Frame<'a>,
        i: usize,
        end: usize,
        min: u8,
        live: bool,
    ) -> Option<(Value, usize, Place<'a>)> {
        self.tick()?;
        let lx = self.lx();
        let (mut value, mut i, mut place) = self.unary(frame, i, end, live)?;
        loop {
            if i >= end {
                break;
            }
            let op = lx.text(i);
            if lx.kind(i) != Some(Kind::Punct)
                && !(lx.kind(i) == Some(Kind::Ident) && matches!(op, "in" | "instanceof"))
            {
                break;
            }
            let Some((prec, right)) = binary_precedence(op) else {
                break;
            };
            if prec < min {
                break;
            }
            match op {
                "=" | "+=" | "-=" | "*=" | "/=" | "%=" | "|=" | "&=" | "^=" | "<<=" | ">>="
                | ">>>=" | "**=" => {
                    let (rhs, next, _) = self.expr(frame, i + 1, end, 2, live)?;
                    if live {
                        let current = if op == "=" {
                            rhs
                        } else {
                            let old = Self::read_place(frame, &place)?;
                            arith(op.trim_end_matches('='), &old, &rhs)?
                        };
                        Self::write_place(frame, &place, current.clone())?;
                        value = current;
                    } else {
                        value = Value::Opaque;
                    }
                    place = Place::None;
                    i = next;
                }
                "?" => {
                    let take = if live { value.truthy()? } else { false };
                    let (a, next, _) = self.expr(frame, i + 1, end, 2, live && take)?;
                    if !lx.is(next, ":") {
                        return None;
                    }
                    let (b, next, _) = self.expr(frame, next + 1, end, 2, live && !take)?;
                    value = if !live {
                        Value::Opaque
                    } else if take {
                        a
                    } else {
                        b
                    };
                    place = Place::None;
                    i = next;
                }
                "&&" | "||" | "??" => {
                    let short = if live {
                        match op {
                            "&&" => !value.truthy()?,
                            "||" => value.truthy()?,
                            _ => !matches!(value, Value::Undefined | Value::Null),
                        }
                    } else {
                        true
                    };
                    let (rhs, next, _) = self.expr(frame, i + 1, end, prec + 1, live && !short)?;
                    if live && !short {
                        value = rhs;
                    } else if !live {
                        value = Value::Opaque;
                    }
                    place = Place::None;
                    i = next;
                }
                "," => {
                    let (rhs, next, _) = self.expr(frame, i + 1, end, prec + 1, live)?;
                    value = rhs;
                    place = Place::None;
                    i = next;
                }
                _ => {
                    let next_min = if right { prec } else { prec + 1 };
                    let (rhs, next, _) = self.expr(frame, i + 1, end, next_min, live)?;
                    value = if live {
                        binary(op, &value, &rhs)?
                    } else {
                        Value::Opaque
                    };
                    place = Place::None;
                    i = next;
                }
            }
        }
        Some((value, i, place))
    }

    fn unary(
        &mut self,
        frame: &mut Frame<'a>,
        i: usize,
        end: usize,
        live: bool,
    ) -> Option<(Value, usize, Place<'a>)> {
        if i >= end {
            return None;
        }
        let lx = self.lx();
        let text = lx.text(i);
        let kind = lx.kind(i)?;
        let op = match (kind, text) {
            (Kind::Punct, "!" | "-" | "+" | "~") | (Kind::Ident, "typeof" | "void") => Some(text),
            _ => None,
        };
        if let Some(op) = op {
            let (v, next, _) = self.unary(frame, i + 1, end, live)?;
            if !live {
                return Some((Value::Opaque, next, Place::None));
            }
            let value = match op {
                "!" => Value::Bool(!v.truthy()?),
                "-" => Value::Num(-v.number()?),
                "+" => Value::Num(v.number()?),
                "~" => Value::Num(f64::from(!to_i32(v.number()?))),
                "typeof" => Value::str(v.type_name()?),
                _ => Value::Undefined,
            };
            // `**` binds tighter than unary minus on its right only.
            return Some((value, next, Place::None));
        }
        self.postfix(frame, i, end, live)
    }

    fn postfix(
        &mut self,
        frame: &mut Frame<'a>,
        i: usize,
        end: usize,
        live: bool,
    ) -> Option<(Value, usize, Place<'a>)> {
        let lx = self.lx();
        let (mut value, mut i, mut place, mut table) = self.primary(frame, i, end, live)?;
        while i < end {
            self.tick()?;
            if lx.is(i, "[") {
                let close = lx.partner(i)?;
                let (key, next, _) = self.expr(frame, i + 1, close, 1, live)?;
                if next != close {
                    return None;
                }
                i = close + 1;
                if !live {
                    value = Value::Opaque;
                    place = Place::None;
                    table = None;
                    continue;
                }
                if let Some(t) = table.take() {
                    let index = f64_index(key.number()?)?;
                    value = self.p.table_values.get(t)?.get(index)?.clone();
                    if self.p.table_decoded.get(t) == Some(&true) {
                        self.site_decodes += 1;
                    }
                    place = Place::None;
                    continue;
                }
                let key = key.text()?;
                if let Value::Func(callee) = value
                    && key == "call"
                    && lx.is(i, "(")
                {
                    (value, i) = self.call_method(frame, callee, i)?;
                    place = Place::None;
                    continue;
                }
                (value, place) = member(&value, &key)?;
            } else if lx.is(i, ".") && lx.kind(i + 1) == Some(Kind::Ident) {
                let key = lx.text(i + 1);
                i += 2;
                if !live {
                    value = Value::Opaque;
                    continue;
                }
                table.take().map_or(Some(()), |_| None)?;
                if let Value::Func(callee) = value
                    && key == "call"
                    && lx.is(i, "(")
                {
                    (value, i) = self.call_method(frame, callee, i)?;
                    place = Place::None;
                    continue;
                }
                if key == "decompressFromUTF16" && lx.is(i, "(") {
                    value = Value::Func(Callee::LzString);
                    place = Place::None;
                    continue;
                }
                if (key == "split" || key == "join") && lx.is(i, "(") {
                    let close = lx.partner(i)?;
                    let (arg, next, _) = self.expr(frame, i + 1, close, 2, live)?;
                    if next != close {
                        return None;
                    }
                    i = close + 1;
                    value = string_method(key, &value, &arg)?;
                    place = Place::None;
                    continue;
                }
                (value, place) = member(&value, key)?;
            } else if lx.is(i, "(") {
                let close = lx.partner(i)?;
                let mut args = Vec::new();
                let mut j = i + 1;
                while j < close {
                    let (arg, next, _) = self.expr(frame, j, close, 2, live)?;
                    args.push(arg);
                    j = next;
                    if lx.is(j, ",") {
                        j += 1;
                    } else if j != close {
                        return None;
                    }
                }
                i = close + 1;
                if !live {
                    value = Value::Opaque;
                    continue;
                }
                table.take().map_or(Some(()), |_| None)?;
                let Value::Func(callee) = value else {
                    return None;
                };
                value = self.call(callee, args)?;
                place = Place::None;
            } else {
                break;
            }
        }
        if table.is_some() {
            return None;
        }
        Some((value, i, place))
    }

    /// A primary expression; a table binding comes back as its index so the
    /// following `[` can read it without materializing the array.
    fn primary(
        &mut self,
        frame: &mut Frame<'a>,
        i: usize,
        end: usize,
        live: bool,
    ) -> Option<(Value, usize, Place<'a>, Option<usize>)> {
        let lx = self.lx();
        let text = lx.text(i);
        match lx.kind(i)? {
            Kind::Number => Some((Value::Num(parse_number(text)?), i + 1, Place::None, None)),
            Kind::Str => Some((Value::str(&lx.string(i)?), i + 1, Place::None, None)),
            Kind::Template | Kind::Regex => None,
            Kind::Punct => match text {
                "(" => {
                    let close = lx.partner(i)?;
                    let (v, next, _) = self.expr(frame, i + 1, close, 1, live)?;
                    (next == close).then_some((v, close + 1, Place::None, None))
                }
                "[" => {
                    let close = lx.partner(i)?;
                    let mut items = Vec::new();
                    let mut j = i + 1;
                    while j < close {
                        let (v, next, _) = self.expr(frame, j, close, 2, live)?;
                        if items.len() >= MAX_TABLE {
                            return None;
                        }
                        items.push(v);
                        j = next;
                        if lx.is(j, ",") {
                            j += 1;
                        } else if j != close {
                            return None;
                        }
                    }
                    let value = if live {
                        Value::Obj(Rc::new(RefCell::new(Object::array(items))))
                    } else {
                        Value::Opaque
                    };
                    Some((value, close + 1, Place::None, None))
                }
                "{" => {
                    let close = lx.partner(i)?;
                    let object = self.object_literal(frame, i + 1, close, live)?;
                    Some((object, close + 1, Place::None, None))
                }
                _ => None,
            },
            Kind::Ident => match text {
                "true" => Some((Value::Bool(true), i + 1, Place::None, None)),
                "false" => Some((Value::Bool(false), i + 1, Place::None, None)),
                "null" => Some((Value::Null, i + 1, Place::None, None)),
                "undefined" => Some((Value::Undefined, i + 1, Place::None, None)),
                "NaN" => Some((Value::Num(f64::NAN), i + 1, Place::None, None)),
                // Only ever passed along (`f.call(this)`), never read.
                "this" => Some((Value::Opaque, i + 1, Place::None, None)),
                "Infinity" => Some((Value::Num(f64::INFINITY), i + 1, Place::None, None)),
                "function" => {
                    // A function expression is a value the interpreter
                    // never calls.
                    let mut j = i + 1;
                    while j < end && !lx.is(j, "{") {
                        j = lx.partner(j).filter(|&p| p > j).map_or(j + 1, |p| p + 1);
                    }
                    let close = lx.partner(j)?;
                    Some((Value::Opaque, close + 1, Place::None, None))
                }
                _ => self.identifier(frame, i, live),
            },
        }
    }

    fn object_literal(
        &mut self,
        frame: &mut Frame<'a>,
        mut j: usize,
        close: usize,
        live: bool,
    ) -> Option<Value> {
        let lx = self.lx();
        let mut object = Object::default();
        while j < close {
            let key = if lx.is(j, "[") {
                let end = lx.partner(j)?;
                let (k, next, _) = self.expr(frame, j + 1, end, 1, live)?;
                if next != end {
                    return None;
                }
                j = end + 1;
                if live { k.text()? } else { String::new() }
            } else {
                let key = match lx.kind(j)? {
                    Kind::Str => lx.string(j)?,
                    Kind::Ident => lx.text(j).to_string(),
                    Kind::Number => number_text(parse_number(lx.text(j))?),
                    _ => return None,
                };
                j += 1;
                key
            };
            if !lx.is(j, ":") {
                return None;
            }
            let (v, next, _) = self.expr(frame, j + 1, close, 2, live)?;
            if live {
                object.set(&key, v)?;
            }
            j = next;
            if lx.is(j, ",") {
                j += 1;
            } else if j != close {
                return None;
            }
        }
        Some(if live {
            Value::Obj(Rc::new(RefCell::new(object)))
        } else {
            Value::Opaque
        })
    }

    fn identifier(
        &mut self,
        frame: &mut Frame<'a>,
        i: usize,
        live: bool,
    ) -> Option<(Value, usize, Place<'a>, Option<usize>)> {
        let lx = self.lx();
        let name = lx.text(i);
        if !live {
            return Some((Value::Opaque, i + 1, Place::None, None));
        }
        let binding = self.p.resolve(name, i);
        if frame.scope == Some(binding.0) {
            if let Some(v) = frame.locals.get(name) {
                return Some((v.clone(), i + 1, Place::Local(name), None));
            }
        }
        if let Some(&callee) = self.p.natives.get(&binding) {
            return Some((Value::Func(callee), i + 1, Place::None, None));
        }
        if let Some(&def) = self.p.functions.get(&binding) {
            return Some((Value::Func(Callee::User(def)), i + 1, Place::None, None));
        }
        if let Some(&t) = self.p.tables.get(&binding) {
            // At top level a constant site is memoized by its token.
            if frame.scope.is_none()
                && lx.is(i + 1, "[")
                && let Some(close) = lx.partner(i + 1)
            {
                if let Some(hit) = self.memo.get(&i).cloned() {
                    let (value, decodes) = hit?;
                    self.site_decodes += decodes;
                    return Some((value, close + 1, Place::None, None));
                }
            }
            return Some((Value::Opaque, i + 1, Place::None, Some(t)));
        }
        if self.p.caches.contains(&binding) {
            let empty = Rc::new(RefCell::new(Object::default()));
            return Some((Value::Obj(empty), i + 1, Place::None, None));
        }
        if let Some(&t) = self.p.named_tables.get(name)
            && !self.p.declared.contains(&binding)
        {
            return Some((Value::Opaque, i + 1, Place::None, Some(t)));
        }
        None
    }

    /// `f.call(thisArg, ...args)` with the argument list at `open`: the
    /// receiver is dropped, since nothing the interpreter runs reads it.
    fn call_method(
        &mut self,
        frame: &mut Frame<'a>,
        callee: Callee,
        open: usize,
    ) -> Option<(Value, usize)> {
        let lx = self.lx();
        let close = lx.partner(open)?;
        let mut args = Vec::new();
        let mut j = open + 1;
        while j < close {
            let (arg, next, _) = self.expr(frame, j, close, 2, true)?;
            args.push(arg);
            j = next;
            if lx.is(j, ",") {
                j += 1;
            } else if j != close {
                return None;
            }
        }
        if !args.is_empty() {
            args.remove(0);
        }
        Some((self.call(callee, args)?, close + 1))
    }

    fn read_place(frame: &Frame<'a>, place: &Place<'a>) -> Option<Value> {
        match place {
            Place::None => None,
            Place::Local(name) => frame.locals.get(name).cloned(),
            Place::Member(object, key) => Some(object.borrow().get(key)),
        }
    }

    fn write_place(frame: &mut Frame<'a>, place: &Place<'a>, value: Value) -> Option<()> {
        match place {
            Place::None => None,
            Place::Local(name) => {
                frame.locals.insert(name, value);
                Some(())
            }
            Place::Member(object, key) => object.borrow_mut().set(key, value),
        }
    }

    fn call(&mut self, callee: Callee, args: Vec<Value>) -> Option<Value> {
        let first = || args.first().and_then(Value::text);
        match callee {
            Callee::Base91(alphabet) => {
                let text = first()?;
                self.decoded_budget = self.decoded_budget.checked_sub(text.len())?;
                let decoded: Rc<str> = base91(&text, self.p.alphabets.get(alphabet)?)?.into();
                self.site_decodes += 1;
                Some(Value::Str(decoded))
            }
            Callee::Lzw => {
                let text = first()?;
                let decoded = lzw(&text, &mut self.decoded_budget)?;
                self.site_decodes += 1;
                let items: Vec<Value> = decoded.split('|').map(Value::str).collect();
                for item in &items {
                    if let Value::Str(s) = item {
                        self.record(s);
                    }
                }
                Some(Value::Obj(Rc::new(RefCell::new(Object::array(items)))))
            }
            Callee::LzString => {
                let text = first()?;
                let decoded = super::decompress_utf16(&text, &mut self.decoded_budget)?;
                self.site_decodes += 1;
                for piece in decoded.split('|') {
                    self.record(&piece.into());
                }
                Some(Value::str(&decoded))
            }
            Callee::Rotate => {
                let Some(Value::Obj(array)) = args.first() else {
                    return None;
                };
                let count = f64_index(args.get(1)?.number()?)?;
                let mut items = array.borrow().items.clone();
                if !items.is_empty() {
                    let len = items.len();
                    items.rotate_left(count % len);
                }
                Some(Value::Obj(Rc::new(RefCell::new(Object::array(items)))))
            }
            Callee::User(def) => {
                if self.depth >= MAX_CALL_DEPTH || !self.callable(def) {
                    return None;
                }
                self.depth += 1;
                let result = self.run_function(def, args);
                self.depth -= 1;
                let counter = if result.is_some() {
                    self.successes.get_mut(def)
                } else {
                    self.failures.get_mut(def)
                };
                if let Some(n) = counter {
                    *n += 1;
                }
                result
            }
        }
    }

    fn run_function(&mut self, def: usize, mut args: Vec<Value>) -> Option<Value> {
        let p = self.p;
        let f = p.defs.get(def)?;
        let mut frame = Frame {
            scope: Some(f.scope),
            locals: HashMap::new(),
        };
        for (n, &param) in f.params.iter().enumerate() {
            let name = p.lexed.text(param);
            let value = if f.rest && n + 1 == f.params.len() {
                let rest = if args.len() > n {
                    args.split_off(n)
                } else {
                    Vec::new()
                };
                Value::Obj(Rc::new(RefCell::new(Object::array(rest))))
            } else {
                args.get(n).cloned().unwrap_or(Value::Undefined)
            };
            // A default value applies only to a missing argument.
            if p.lexed.is(param + 1, "=") && matches!(value, Value::Undefined) {
                return None;
            }
            frame.locals.insert(name, value);
        }
        match self.block(&mut frame, f.body.0, f.body.1)? {
            Flow::Return(v) => Some(v),
            Flow::Normal => Some(Value::Undefined),
        }
    }

    /// Run the statements in `[i, end)`.
    fn block(&mut self, frame: &mut Frame<'a>, mut i: usize, end: usize) -> Option<Flow> {
        while i < end {
            let (flow, next) = self.statement(frame, i, end)?;
            if let Flow::Return(v) = flow {
                return Some(Flow::Return(v));
            }
            i = next;
        }
        Some(Flow::Normal)
    }

    fn statement(&mut self, frame: &mut Frame<'a>, i: usize, end: usize) -> Option<(Flow, usize)> {
        self.tick()?;
        let lx = self.lx();
        let text = lx.text(i);
        match (lx.kind(i)?, text) {
            (Kind::Punct, ";") => Some((Flow::Normal, i + 1)),
            (Kind::Punct, "{") => {
                let close = lx.partner(i)?;
                Some((self.block(frame, i + 1, close)?, close + 1))
            }
            (Kind::Ident, "var" | "let" | "const") => {
                let mut j = i + 1;
                loop {
                    if lx.kind(j) != Some(Kind::Ident) {
                        return None;
                    }
                    let name = lx.text(j);
                    j += 1;
                    let value = if lx.is(j, "=") {
                        // An initializer the interpreter cannot evaluate
                        // (an obfuscator.io decoder alias, say) leaves the
                        // variable opaque: reading it fails, ignoring it
                        // does not.
                        if let Some((v, next, _)) = self.expr(frame, j + 1, end, 2, true) {
                            j = next;
                            v
                        } else {
                            j = self.p.expression_end(j + 1, end);
                            Value::Opaque
                        }
                    } else {
                        frame.locals.get(name).cloned().unwrap_or(Value::Undefined)
                    };
                    frame.locals.insert(name, value);
                    if lx.is(j, ",") {
                        j += 1;
                        continue;
                    }
                    break;
                }
                Some((Flow::Normal, skip_semicolon(lx, j, end)))
            }
            (Kind::Ident, "function") => {
                // Declarations are hoisted and resolved by scope.
                let mut j = i + 1;
                while j < end && !lx.is(j, "{") {
                    j = lx.partner(j).filter(|&p| p > j).map_or(j + 1, |p| p + 1);
                }
                Some((Flow::Normal, lx.partner(j)? + 1))
            }
            (Kind::Ident, "if") => {
                if !lx.is(i + 1, "(") {
                    return None;
                }
                let close = lx.partner(i + 1)?;
                let (cond, next, _) = self.expr(frame, i + 2, close, 1, true)?;
                if next != close {
                    return None;
                }
                let take = cond.truthy()?;
                let then_end = self.statement_end(close + 1, end)?;
                let has_else = lx.is_word(then_end, "else");
                let else_end = if has_else {
                    self.statement_end(then_end + 1, end)?
                } else {
                    then_end
                };
                if take {
                    let (flow, _) = self.statement(frame, close + 1, then_end)?;
                    Some((flow, else_end))
                } else if has_else {
                    let (flow, _) = self.statement(frame, then_end + 1, else_end)?;
                    Some((flow, else_end))
                } else {
                    Some((Flow::Normal, else_end))
                }
            }
            (Kind::Ident, "return") => {
                let j = i + 1;
                if j >= end || lx.is(j, ";") || lx.is(j, "}") {
                    return Some((Flow::Return(Value::Undefined), skip_semicolon(lx, j, end)));
                }
                let (v, next, _) = self.expr(frame, j, end, 1, true)?;
                Some((Flow::Return(v), skip_semicolon(lx, next, end)))
            }
            (
                Kind::Ident,
                "for" | "while" | "do" | "switch" | "try" | "throw" | "with" | "break" | "continue"
                | "class" | "yield" | "await",
            ) => None,
            _ => {
                let (_, next, _) = self.expr(frame, i, end, 1, true)?;
                Some((Flow::Normal, skip_semicolon(lx, next, end)))
            }
        }
    }

    /// The token after the statement starting at `i`, without running it.
    fn statement_end(&self, i: usize, end: usize) -> Option<usize> {
        let lx = self.lx();
        if lx.is(i, "{") {
            return Some(lx.partner(i)? + 1);
        }
        if lx.is_word(i, "if") {
            let close = lx.partner(i + 1)?;
            let then_end = self.statement_end(close + 1, end)?;
            if lx.is_word(then_end, "else") {
                return self.statement_end(then_end + 1, end);
            }
            return Some(then_end);
        }
        let mut j = i;
        while j < end {
            if let Some(p) = lx.partner(j) {
                if p < j {
                    return Some(j);
                }
                j = p + 1;
                continue;
            }
            if lx.is(j, ";") {
                return Some(j + 1);
            }
            j += 1;
        }
        Some(end)
    }
}

fn skip_semicolon(lx: &Lexed<'_>, j: usize, end: usize) -> usize {
    if j < end && lx.is(j, ";") { j + 1 } else { j }
}

fn member<'a>(value: &Value, key: &str) -> Option<(Value, Place<'a>)> {
    match value {
        Value::Obj(object) => {
            let v = object.borrow().get(key);
            Some((v, Place::Member(object.clone(), key.into())))
        }
        Value::Str(s) => {
            if key == "length" {
                return Some((Value::Num(usize_f64(s.encode_utf16().count())), Place::None));
            }
            let index = array_index(key)?;
            let unit = s.encode_utf16().nth(index);
            Some((
                unit.map_or(Value::Undefined, |u| {
                    Value::str(&String::from_utf16_lossy(&[u]))
                }),
                Place::None,
            ))
        }
        _ => None,
    }
}

fn string_method(name: &str, target: &Value, arg: &Value) -> Option<Value> {
    match (name, target) {
        ("split", Value::Str(s)) => {
            let sep = arg.text()?;
            if sep.is_empty() {
                return None;
            }
            let items: Vec<Value> = s.split(sep.as_str()).map(Value::str).collect();
            (items.len() <= MAX_TABLE)
                .then(|| Value::Obj(Rc::new(RefCell::new(Object::array(items)))))
        }
        ("join", Value::Obj(object)) => {
            let sep = arg.text()?;
            let object = object.borrow();
            let parts: Option<Vec<String>> = object.items.iter().map(Value::text).collect();
            Some(Value::str(&parts?.join(&sep)))
        }
        _ => None,
    }
}

/// Binary operator precedence and right-associativity.
fn binary_precedence(op: &str) -> Option<(u8, bool)> {
    Some(match op {
        "," => (1, false),
        "=" | "+=" | "-=" | "*=" | "/=" | "%=" | "|=" | "&=" | "^=" | "<<=" | ">>=" | ">>>="
        | "**=" => (2, true),
        "?" => (3, true),
        "??" | "||" => (4, false),
        "&&" => (5, false),
        "|" => (6, false),
        "^" => (7, false),
        "&" => (8, false),
        "==" | "!=" | "===" | "!==" => (9, false),
        "<" | ">" | "<=" | ">=" | "in" | "instanceof" => (10, false),
        "<<" | ">>" | ">>>" => (11, false),
        "+" | "-" => (12, false),
        "*" | "/" | "%" => (13, false),
        "**" => (14, true),
        _ => return None,
    })
}

fn arith(op: &str, a: &Value, b: &Value) -> Option<Value> {
    binary(op, a, b)
}

fn binary(op: &str, a: &Value, b: &Value) -> Option<Value> {
    if matches!(a, Value::Opaque) || matches!(b, Value::Opaque) {
        return None;
    }
    Some(match op {
        "+" => {
            if matches!(a, Value::Str(_)) || matches!(b, Value::Str(_)) {
                let mut s = a.text()?;
                s.push_str(&b.text()?);
                if s.len() > MAX_DECODED {
                    return None;
                }
                Value::Str(s.into())
            } else {
                Value::Num(a.number()? + b.number()?)
            }
        }
        "-" => Value::Num(a.number()? - b.number()?),
        "*" => Value::Num(a.number()? * b.number()?),
        "/" => Value::Num(a.number()? / b.number()?),
        "%" => Value::Num(a.number()? % b.number()?),
        "**" => Value::Num(a.number()?.powf(b.number()?)),
        "|" => Value::Num(f64::from(to_i32(a.number()?) | to_i32(b.number()?))),
        "&" => Value::Num(f64::from(to_i32(a.number()?) & to_i32(b.number()?))),
        "^" => Value::Num(f64::from(to_i32(a.number()?) ^ to_i32(b.number()?))),
        "<<" => Value::Num(f64::from(
            to_i32(a.number()?).wrapping_shl(to_u32(b.number()?) & 31),
        )),
        ">>" => Value::Num(f64::from(
            to_i32(a.number()?).wrapping_shr(to_u32(b.number()?) & 31),
        )),
        ">>>" => Value::Num(f64::from(
            to_u32(a.number()?).wrapping_shr(to_u32(b.number()?) & 31),
        )),
        "===" => Value::Bool(strict_equal(a, b)?),
        "!==" => Value::Bool(!strict_equal(a, b)?),
        "==" => Value::Bool(loose_equal(a, b)?),
        "!=" => Value::Bool(!loose_equal(a, b)?),
        "<" | ">" | "<=" | ">=" => {
            let ordering = if let (Value::Str(x), Value::Str(y)) = (a, b) {
                x.encode_utf16().cmp(y.encode_utf16())
            } else {
                let (x, y) = (a.number()?, b.number()?);
                if x.is_nan() || y.is_nan() {
                    return Some(Value::Bool(false));
                }
                x.partial_cmp(&y)?
            };
            Value::Bool(match op {
                "<" => ordering.is_lt(),
                ">" => ordering.is_gt(),
                "<=" => ordering.is_le(),
                _ => ordering.is_ge(),
            })
        }
        "in" => {
            let Value::Obj(object) = b else {
                return None;
            };
            Value::Bool(object.borrow().has(&a.text()?))
        }
        _ => return None,
    })
}

/// Join adjacent string literals: `"Log" + "in Data"` becomes `"Login
/// Data"`, wherever the join cannot change what the expression means.
pub(super) fn fold_concatenation(source: &str) -> Option<String> {
    let lexed = lex(source, MAX_TOKENS)?;
    let n = lexed.tokens.len();
    let mut out = String::with_capacity(source.len());
    let mut copied = 0usize;
    let mut i = 0;
    let safe_left = |i: usize| {
        if i == 0 {
            return true;
        }
        let prev = i - 1;
        match lexed.kind(prev) {
            Some(Kind::Punct) => matches!(
                lexed.text(prev),
                "(" | ","
                    | "="
                    | ":"
                    | "?"
                    | "["
                    | "{"
                    | ";"
                    | "+"
                    | "&&"
                    | "||"
                    | "??"
                    | "=>"
                    | "}"
                    | "=="
                    | "==="
                    | "!="
                    | "!=="
                    | "+="
            ),
            Some(Kind::Ident) => matches!(lexed.text(prev), "return" | "case" | "in" | "of"),
            _ => false,
        }
    };
    let binds_tighter = |j: usize| {
        lexed.is(j, ".")
            || lexed.is(j, "[")
            || lexed.is(j, "(")
            || lexed.is(j, "?.")
            || matches!(lexed.kind(j), Some(Kind::Str | Kind::Template))
    };
    while i < n {
        if lexed.kind(i) == Some(Kind::Str) && safe_left(i) && !binds_tighter(i + 1) {
            let mut text = lexed.string(i)?;
            let mut last = i;
            while lexed.is(last + 1, "+")
                && lexed.kind(last + 2) == Some(Kind::Str)
                && !binds_tighter(last + 3)
                && !lexed.is(last + 3, "*")
                && !lexed.is(last + 3, "/")
                && !lexed.is(last + 3, "%")
                && !lexed.is(last + 3, "**")
            {
                text.push_str(&lexed.string(last + 2)?);
                last += 2;
            }
            if last > i {
                let start = lexed.tokens.get(i)?.start as usize;
                out.push_str(source.get(copied..start)?);
                out.push_str(&serde_json::to_string(&text).ok()?);
                copied = lexed.tokens.get(last)?.end as usize;
                i = last + 1;
                continue;
            }
        }
        i += 1;
    }
    out.push_str(source.get(copied..)?);
    Some(out)
}

/// What the reducer recognized in `source`, for diagnostics.
#[cfg(test)]
pub(super) fn describe(source: &str) -> String {
    let Some(lexed) = lex(source, MAX_TOKENS) else {
        return "lex failed".into();
    };
    let Some(mut p) = Program::new(lexed) else {
        return "scopes failed".into();
    };
    p.find_natives();
    p.find_caches();
    p.find_split_tables();
    p.find_tables();
    p.find_alphabets_in_tables();
    let mut out = format!(
        "scopes {} functions {} defs {}\n",
        p.parent.len(),
        p.functions.len(),
        p.defs.len()
    );
    let mut natives: Vec<_> = p
        .natives
        .iter()
        .map(|(b, c)| format!("{b:?}={c:?}"))
        .collect();
    natives.sort();
    out += &format!("natives {natives:?}\n");
    let mut tables: Vec<_> = p
        .tables
        .iter()
        .map(|(b, &t)| format!("{b:?}[{}]", p.table_values[t].len()))
        .collect();
    tables.sort();
    out += &format!("tables {tables:?}\ncaches {:?}\n", p.caches);
    if let Ok(name) = std::env::var("UNPACK_DIAG_CALL") {
        let binding = (0, name.as_str());
        if let Some(&def) = p.functions.get(&binding) {
            let mut run = Run::new(&p);
            run.fuel = SITE_FUEL;
            let r = run.call(Callee::User(def), Vec::new());
            out += &format!(
                "call {name}: {:?} fuel left {}\n",
                r.map(|v| v.text().map(|t| t.chars().take(200).collect::<String>())),
                run.fuel
            );
        }
    }
    if let Ok(name) = std::env::var("UNPACK_DIAG_NAME") {
        let binding = (0, name.as_str());
        for u in p.uses(binding) {
            let ok = p.lexed.is(u + 1, "[") || p.declaration_tokens.contains(&u);
            if !ok || p.assignment_at(u) {
                let t = p.lexed.tokens[u];
                let from = (t.start as usize).saturating_sub(80);
                let to = (t.end as usize + 80).min(source.len());
                out += &format!("use {u} {:?}\n", source.get(from..to));
            }
        }
    }
    out
}
