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
use super::lex::{Kind, Lexed, ends_operand, lex};
use super::{Alphabet, MAX_ALPHABETS, alphabet, base91};
use std::borrow::Cow;
use std::cell::RefCell;
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

/// Most tokens lexed; 12 MiB of minified output is ~3.5M.
pub(super) const MAX_TOKENS: usize = 8_000_000;
/// Deepest scope chain followed.
const MAX_SCOPE_DEPTH: usize = 4096;
/// Largest function body (in tokens) the interpreter will run.
const MAX_BODY: usize = 4096;
/// Interpreter steps per top-level site.
const SITE_FUEL: usize = 200_000;
/// Interpreter steps in a whole [`Budget`]: about three seconds.
const TOTAL_FUEL: usize = 200_000_000;
/// Nested interpreted calls.
const MAX_CALL_DEPTH: usize = 12;
/// Expressions and statements nested inside one another, across calls.
/// Generated accessors nest a few levels; a hostile input nests until the
/// stack overflows, which aborts the process.
const MAX_NESTING: usize = 128;
/// Arrays and objects nested inside one another. Dropping a value recurses
/// once per level, so `a=[a];` repeated would overflow the stack.
const MAX_VALUE_DEPTH: usize = 128;
/// Bytes of string and array work in a whole [`Budget`]: every operation that
/// reads or builds a whole string or array charges its size, so one cheap step
/// cannot copy, or hold, megabytes over and over.
const MAX_WORK: usize = 512 << 20;
/// Bytes an array element holding a string costs beyond the string itself:
/// the slot and the string's allocation.
const STRING_ITEM: usize = size_of::<Value>() + 24;
/// Longest string converted to a number; any longer one is not evaluated.
const MAX_NUMERIC_TEXT: usize = 1024;
/// Calls a function may fail before it is no longer tried.
const MAX_FAILURES: u32 = 24;
const MAX_TABLE: usize = 1 << 20;
const MAX_OBJECT: usize = 1 << 16;
/// Characters the decoders may produce in a whole [`Budget`].
const MAX_DECODED: usize = 64 * 1024 * 1024;
/// Largest rewritten source.
const MAX_OUTPUT: usize = 48 * 1024 * 1024;
/// Concealed strings decoded before a reduction is worth reporting.
const MIN_DECODED: usize = 8;
/// Or table strings substituted, for outputs without String Concealing.
const MIN_TABLE_STRINGS: usize = 64;

/// The interpreter's allowance for one input, shared by every run over it and
/// every layer recovered from it.
#[derive(Debug)]
pub(super) struct Budget {
    steps: usize,
    /// See [`MAX_WORK`].
    work: usize,
    decoded: usize,
    /// Whether running out was logged already.
    exhausted: bool,
}

impl Default for Budget {
    fn default() -> Self {
        Self {
            steps: TOTAL_FUEL,
            work: MAX_WORK,
            decoded: MAX_DECODED,
            exhausted: false,
        }
    }
}

impl Budget {
    /// Take `steps` and `work`, or fail and take nothing.
    fn take(&mut self, steps: usize, work: usize) -> Option<()> {
        if let (Some(steps), Some(work)) =
            (self.steps.checked_sub(steps), self.work.checked_sub(work))
        {
            (self.steps, self.work) = (steps, work);
            return Some(());
        }
        if !self.exhausted {
            self.exhausted = true;
            tracing::debug!(
                steps = self.steps,
                work = self.work,
                decoded = self.decoded,
                "js-confuser interpreter budget exhausted"
            );
        }
        None
    }
}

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
    props: HashMap<Rc<str>, Value>,
    /// Levels of arrays and objects below this one; see [`MAX_VALUE_DEPTH`].
    /// It never shrinks, so it is an upper bound.
    depth: usize,
}

impl Object {
    /// An array value, or `None` if it would nest too deep.
    fn array(items: Vec<Value>) -> Option<Value> {
        let depth = items.iter().map(Value::depth).max().unwrap_or(0);
        (depth <= MAX_VALUE_DEPTH).then(|| {
            Value::Obj(Rc::new(RefCell::new(Self {
                array: true,
                items,
                props: HashMap::new(),
                depth,
            })))
        })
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
        self.props.get(key).cloned().unwrap_or(Value::Undefined)
    }

    fn has(&self, key: &str) -> bool {
        array_index(key).is_some_and(|i| i < self.items.len())
            || (self.array && key == "length")
            || self.props.contains_key(key)
    }

    fn set(&mut self, key: &str, value: Value) -> Option<()> {
        self.depth = self.depth.max(value.depth());
        if self.depth > MAX_VALUE_DEPTH {
            return None;
        }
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
        if let Some(slot) = self.props.get_mut(key) {
            *slot = value;
        } else {
            if self.props.len() >= MAX_OBJECT {
                return None;
            }
            self.props.insert(key.into(), value);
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

/// JavaScript `Number::toString`. A value that reads differently here than
/// at run time would put the wrong string back, so this follows ECMA-262
/// exactly: Rust supplies the shortest round-trip digits, laid out here by
/// JavaScript's rules for the decimal exponent.
fn number_text(n: f64) -> String {
    if n.is_nan() {
        return "NaN".into();
    }
    if n == 0.0 {
        return "0".into();
    }
    if n.is_infinite() {
        return if n > 0.0 { "Infinity" } else { "-Infinity" }.into();
    }
    let sign = if n < 0.0 { "-" } else { "" };
    let scientific = format!("{:e}", n.abs());
    let layout = || {
        let (mantissa, exponent) = scientific.split_once('e')?;
        let exponent: i32 = exponent.parse().ok()?;
        let digits = mantissa.replace('.', "");
        // Digits before the decimal point: ECMA-262's `n`.
        let point = exponent + 1;
        Some(match usize::try_from(point) {
            Ok(p) if p <= 21 && digits.len() <= p => {
                format!("{digits}{}", "0".repeat(p - digits.len()))
            }
            Ok(p) if (1..=21).contains(&p) => {
                let (whole, fraction) = digits.split_at_checked(p)?;
                format!("{whole}.{fraction}")
            }
            _ if (-5..=0).contains(&point) => {
                let zeros = usize::try_from(-point).ok()?;
                format!("0.{}{digits}", "0".repeat(zeros))
            }
            _ => {
                let (first, rest) = digits.split_at_checked(1)?;
                let dot = if rest.is_empty() { "" } else { "." };
                let plus = if exponent < 0 { "" } else { "+" };
                format!("{first}{dot}{rest}e{plus}{exponent}")
            }
        })
    };
    match layout() {
        Some(body) => format!("{sign}{body}"),
        None => format!("{n}"),
    }
}

/// JavaScript `Number(string)`, or `None` where matching it exactly would
/// cost more than it is worth: an overlong string, or a radix literal past
/// 2^53 that JavaScript rounds differently than repeated `f64` steps would.
fn string_number(text: &str) -> Option<f64> {
    if text.len() > MAX_NUMERIC_TEXT {
        return None;
    }
    // ECMA-262 white space and line terminators: Unicode `White_Space`
    // without U+0085, plus the byte-order mark.
    let text = text.trim_matches(|c: char| (c.is_whitespace() && c != '\u{85}') || c == '\u{feff}');
    if text.is_empty() {
        return Some(0.0);
    }
    for (prefix, radix) in [("0x", 16), ("0o", 8), ("0b", 2)] {
        let Some(digits) = text
            .get(..2)
            .filter(|p| p.eq_ignore_ascii_case(prefix))
            .and_then(|_| text.get(2..))
        else {
            continue;
        };
        if digits.is_empty() {
            return Some(f64::NAN);
        }
        let mut value = 0.0;
        for c in digits.chars() {
            let Some(digit) = c.to_digit(radix) else {
                return Some(f64::NAN);
            };
            value = value * f64::from(radix) + f64::from(digit);
            if value >= 9_007_199_254_740_992.0 {
                return None;
            }
        }
        return Some(value);
    }
    let (sign, unsigned) = match text.strip_prefix('-') {
        Some(rest) => (-1.0, rest),
        None => (1.0, text.strip_prefix('+').unwrap_or(text)),
    };
    if unsigned == "Infinity" {
        return Some(sign * f64::INFINITY);
    }
    // Rust's float grammar also takes `inf`, `nan` and a second sign, which
    // JavaScript reads as NaN; numeric separators are literal-only.
    let decimal = unsigned
        .bytes()
        .next()
        .is_some_and(|b| b.is_ascii_digit() || b == b'.')
        && unsigned
            .bytes()
            .all(|b| b.is_ascii_digit() || matches!(b, b'.' | b'e' | b'E' | b'+' | b'-'));
    if !decimal {
        return Some(f64::NAN);
    }
    Some(unsigned.parse::<f64>().map_or(f64::NAN, |n| sign * n))
}

/// A JavaScript numeric literal's value.
#[expect(clippy::cast_precision_loss, reason = "JavaScript numbers are f64")]
pub(super) fn parse_number(text: &str) -> Option<f64> {
    let text = text.replace('_', "");
    let lower = text.to_ascii_lowercase();
    for (prefix, radix) in [("0x", 16), ("0o", 8), ("0b", 2)] {
        if let Some(digits) = lower.strip_prefix(prefix) {
            return u64::from_str_radix(digits, radix).ok().map(|n| n as f64);
        }
    }
    if lower.ends_with('n') {
        return None;
    }
    // Legacy octal (`017`) never appears in generated output; read decimal.
    lower.parse().ok()
}

impl From<&str> for Value {
    fn from(s: &str) -> Self {
        Self::Str(s.into())
    }
}

impl From<String> for Value {
    fn from(s: String) -> Self {
        Self::Str(s.into())
    }
}

impl Value {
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
            Self::Str(s) => string_number(s)?,
            Self::Obj(_) | Self::Func(_) | Self::Opaque => return None,
        })
    }

    /// `ToString`, borrowing a string value rather than copying it.
    fn text(&self) -> Option<Cow<'_, str>> {
        Some(match self {
            Self::Undefined => "undefined".into(),
            Self::Null => "null".into(),
            Self::Bool(b) => b.to_string().into(),
            Self::Num(n) => number_text(*n).into(),
            Self::Str(s) => Cow::Borrowed(s),
            Self::Obj(_) | Self::Func(_) | Self::Opaque => return None,
        })
    }

    /// Levels of arrays and objects this value adds to one that holds it.
    fn depth(&self) -> usize {
        match self {
            Self::Obj(object) => object.borrow().depth + 1,
            _ => 0,
        }
    }

    /// The bytes an operation reading this value in full touches.
    fn str_len(&self) -> usize {
        match self {
            Self::Str(s) => s.len(),
            _ => 0,
        }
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

/// A constant array the interpreter indexes without materializing it.
struct Table {
    items: Vec<Value>,
    /// Whether it came out of a decompressor or decoder, so reading it
    /// counts as decoding.
    decoded: bool,
}

struct Program<'a> {
    lexed: Lexed<'a>,
    parent: Vec<u32>,
    scope_at: Vec<u32>,
    declared: HashSet<Binding<'a>>,
    /// The scope each identifier token's name resolves to.
    binding_scope: Vec<u32>,
    /// Tokens that name a parameter; `scope_at` holds the scope declaring it.
    is_parameter: Vec<bool>,
    /// Identifier tokens by the binding they name, property names excluded.
    occurrences: HashMap<Binding<'a>, Vec<u32>>,
    /// Tokens that name a variable in a `var`/`let`/`const` list.
    declaration_tokens: HashSet<usize>,
    /// Tokens inside a destructuring assignment target, which writes them.
    in_pattern: Vec<bool>,
    /// See [`expression_stops`].
    stops: Vec<u32>,
    /// The function whose body scope each scope is.
    scope_function: HashMap<u32, usize>,
    functions: HashMap<Binding<'a>, usize>,
    defs: Vec<Function>,
    natives: HashMap<Binding<'a>, Callee>,
    /// Indices into `table_data`.
    tables: HashMap<Binding<'a>, usize>,
    table_data: Vec<Table>,
    /// Strings decoders produced while tables were built.
    table_strings: Vec<String>,
    caches: HashSet<Binding<'a>>,
    /// Undeclared names (properties of a `with` scope) that hold the one
    /// decompressed string table: `obj.T = blob.split("|")`.
    named_tables: HashMap<&'a str, usize>,
    alphabets: Vec<Alphabet>,
}

/// [`reduce_within`] a budget of its own.
#[cfg(test)]
pub(super) fn reduce(lexed: Lexed<'_>) -> Option<Reduction> {
    reduce_within(lexed, &mut Budget::default())
}

/// Rewrite `source`, or `None` when it has no js-confuser constants to put
/// back.
pub(super) fn reduce_within(lexed: Lexed<'_>, budget: &mut Budget) -> Option<Reduction> {
    let mut program = Program::new(lexed)?;
    program.find_natives();
    program.find_caches();
    program.find_split_tables(budget);
    program.find_tables(budget);
    program.find_alphabets_in_tables();
    let has_alphabet = !program.alphabets.is_empty();
    let has_lzw = program.natives.values().any(|c| *c == Callee::Lzw);
    if program.tables.is_empty() && program.named_tables.is_empty() && !has_alphabet && !has_lzw {
        return None;
    }
    let mut run = Run::new(&program, budget);
    for text in &program.table_strings {
        run.record(&text.as_str().into());
    }
    let rewritten = run.rewrite()?;
    // Judged before folding, which re-reads the whole output: most sources
    // that get this far are ordinary bundles with a few small tables.
    let readable = run
        .strings
        .iter()
        .filter(|s| super::readable_text(s))
        .count();
    if readable < MIN_DECODED && run.table_strings < MIN_TABLE_STRINGS {
        return None;
    }
    let source = fold_concatenation(&rewritten).unwrap_or(rewritten);
    Some(Reduction {
        source,
        decoded: run.decoded,
        strings: run.strings,
    })
}

impl<'a> Program<'a> {
    fn new(lexed: Lexed<'a>) -> Option<Self> {
        let n = lexed.tokens.len();
        let stops = expression_stops(&lexed);
        let mut program = Self {
            lexed,
            parent: vec![0],
            scope_at: vec![0; n],
            declared: HashSet::new(),
            binding_scope: Vec::new(),
            is_parameter: vec![false; n],
            occurrences: HashMap::new(),
            declaration_tokens: HashSet::new(),
            in_pattern: Vec::new(),
            stops,
            scope_function: HashMap::new(),
            functions: HashMap::new(),
            defs: Vec::new(),
            natives: HashMap::new(),
            tables: HashMap::new(),
            table_data: Vec::new(),
            table_strings: Vec::new(),
            caches: HashSet::new(),
            named_tables: HashMap::new(),
            alphabets: Vec::new(),
        };
        program.build_scopes()?;
        program.in_pattern = destructuring_targets(&program.lexed);
        let expressions = program.declare();
        program.bind_names();
        let mut tried = HashSet::new();
        let mut assigned = HashSet::new();
        for (function, def) in expressions {
            if let Some(binding) = program.bind_expression(function, def, &mut tried) {
                assigned.insert(binding);
            }
        }
        // A function rebound at run time computes something else after:
        // evaluating its first body would put back the wrong value.
        let rebound: Vec<Binding<'a>> = program
            .functions
            .keys()
            .copied()
            .filter(|&b| program.rebound(b, usize::from(assigned.contains(&b))))
            .collect();
        for binding in rebound {
            program.functions.remove(&binding);
        }
        Some(program)
    }

    fn word(&self, i: usize) -> &'a str {
        self.lexed.text(i)
    }

    /// The parameter tokens in the group `(open, close)`, whether the last
    /// is a rest parameter, and whether any is a destructuring pattern. Only
    /// the top level is read, so nested groups cost nothing.
    fn params(&self, open: usize, close: usize) -> (Vec<usize>, bool, bool) {
        let mut out = Vec::new();
        let (mut rest, mut patterned) = (false, false);
        let mut i = open + 1;
        while i < close {
            if let Some(p) = self.lexed.partner(i)
                && p > i
            {
                patterned |=
                    (self.lexed.is(i, "[") || self.lexed.is(i, "{")) && !self.lexed.is(i - 1, "=");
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
        (out, rest, patterned)
    }

    /// Every name a parameter list or destructuring pattern `(open, close)`
    /// binds, nested patterns included: an identifier that starts an element
    /// (after `(`, `[`, `{`, `,`, `...` or a `key:`) and is not itself a key.
    fn pattern_names(&self, open: usize, close: usize) -> Vec<usize> {
        let starts_element = |i: usize| {
            ["(", "[", "{", ",", "...", ":"]
                .iter()
                .any(|p| self.lexed.is(i - 1, p))
        };
        let mut out = Vec::new();
        let mut i = open + 1;
        while i < close {
            // Descend only into nested patterns. Any other group (a call, a
            // function body) is skipped whole, so a group nested in many
            // patterns is still read once, not once per enclosing level.
            if let Some(p) = self.lexed.partner(i).filter(|&p| p > i)
                && (self.lexed.is(i, "(") || !starts_element(i))
            {
                i = p + 1;
                continue;
            }
            if self.lexed.kind(i) == Some(Kind::Ident) {
                let starts = starts_element(i);
                let ends = [",", "]", "}", ")", "="]
                    .iter()
                    .any(|p| self.lexed.is(i + 1, p));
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
            while let Some((_, end, params)) = next.next_if(|s| s.0 == i) {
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
            }
            if let Some(slot) = self.scope_at.get_mut(i) {
                *slot = stack.last().map_or(0, |s| s.0);
            }
        }
        // Parameter tokens belong to the scope they declare into.
        for (start, _, params) in &spans {
            let scope = self.scope_at.get(*start).copied().unwrap_or(0);
            for &p in params {
                if let Some(slot) = self.scope_at.get_mut(p) {
                    *slot = scope;
                }
                if let Some(slot) = self.is_parameter.get_mut(p) {
                    *slot = true;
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
    fn expression_end(&self, i: usize, limit: usize) -> usize {
        self.stops
            .get(i)
            .map_or(limit, |&stop| (stop as usize).min(limit))
    }

    /// Record every declaration; returns the function expressions, bound
    /// once names resolve.
    fn declare(&mut self) -> Vec<(usize, usize)> {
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
                        let (params, rest, patterned) = self.params(open, close);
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
                        // A generator call returns an iterator, never its
                        // body's value: leave generators unbound.
                        if !generator {
                            if named && !self.expression_position(i) {
                                self.functions.insert((scope, self.word(j)), def);
                            } else {
                                expressions.push((i, def));
                            }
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
        expressions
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
    /// `tried` holds the bindings already considered, so a name assigned
    /// many function expressions is checked once, not once per expression.
    fn bind_expression(
        &mut self,
        function: usize,
        def: usize,
        tried: &mut HashSet<Binding<'a>>,
    ) -> Option<Binding<'a>> {
        let mut at = function;
        if at >= 4
            && self.lexed.is(at - 1, "(")
            && self.lexed.kind(at - 2) == Some(Kind::Ident)
            && self.lexed.is(at - 3, "=")
            && self.returns_first_parameter(self.binding(at - 2))
        {
            at -= 2;
        }
        if at >= 2 && self.lexed.is(at - 1, "=") && self.lexed.kind(at - 2) == Some(Kind::Ident) {
            let name_at = at - 2;
            if name_at > 0 && (self.lexed.is(name_at - 1, ".") || self.lexed.is(name_at - 1, "?."))
            {
                return None;
            }
            let binding = self.binding(name_at);
            if !self.functions.contains_key(&binding)
                && tried.insert(binding)
                && self.single_assignment(binding)
            {
                self.functions.insert(binding, def);
                return Some(binding);
            }
        }
        None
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

    /// The binding the identifier token at `at` names.
    fn binding(&self, at: usize) -> Binding<'a> {
        (
            self.binding_scope.get(at).copied().unwrap_or(0),
            self.word(at),
        )
    }

    /// Resolve every identifier once. The tokens are walked in order with,
    /// for each name, the stack of entered scopes that declare it, so the
    /// pass is linear however deeply scopes nest or often names repeat.
    fn bind_names(&mut self) {
        let scopes = self.parent.len();
        let mut declares: Vec<Vec<&'a str>> = vec![Vec::new(); scopes];
        for &(scope, name) in &self.declared {
            if scope != 0
                && let Some(names) = declares.get_mut(scope as usize)
            {
                names.push(name);
            }
        }
        let n = self.lexed.tokens.len();
        self.binding_scope = vec![0; n];
        let mut active: HashMap<&'a str, Vec<u32>> = HashMap::new();
        // The entered scopes, outermost first; the root is implicit.
        let mut chain: Vec<u32> = Vec::new();
        let mut entered = vec![false; scopes];
        let mut path = Vec::new();
        for i in 0..n {
            let target = self.scope_at.get(i).copied().unwrap_or(0);
            // A parameter is declared by its own scope. Entering that scope
            // would leave it again at the next `,`, and declare every other
            // parameter each time.
            let parameter = self.is_parameter.get(i).copied().unwrap_or(false);
            if !parameter && target != chain.last().copied().unwrap_or(0) {
                // Climb to the deepest scope already entered, leave every
                // scope below it, then enter the path down to the target.
                path.clear();
                let mut scope = target;
                while scope != 0 && !entered.get(scope as usize).copied().unwrap_or(true) {
                    path.push(scope);
                    scope = self.parent.get(scope as usize).copied().unwrap_or(0);
                }
                while let Some(&top) = chain.last()
                    && top != scope
                {
                    chain.pop();
                    if let Some(flag) = entered.get_mut(top as usize) {
                        *flag = false;
                    }
                    for name in declares.get(top as usize).into_iter().flatten() {
                        if let Some(stack) = active.get_mut(name) {
                            stack.pop();
                        }
                    }
                }
                for &scope in path.iter().rev() {
                    chain.push(scope);
                    if let Some(flag) = entered.get_mut(scope as usize) {
                        *flag = true;
                    }
                    for &name in declares.get(scope as usize).into_iter().flatten() {
                        active.entry(name).or_default().push(scope);
                    }
                }
            }
            if self.lexed.kind(i) != Some(Kind::Ident) {
                continue;
            }
            let name = self.word(i);
            let scope = if parameter {
                target
            } else {
                active
                    .get(name)
                    .and_then(|s| s.last())
                    .copied()
                    .unwrap_or(0)
            };
            if let Some(slot) = self.binding_scope.get_mut(i) {
                *slot = scope;
            }
            let lx = &self.lexed;
            let member = i > 0 && (lx.is(i - 1, ".") || lx.is(i - 1, "?."));
            // An object literal key: `{name: v}` or `, name: v`.
            let key = lx.is(i + 1, ":") && i > 0 && (lx.is(i - 1, "{") || lx.is(i - 1, ","));
            if !member
                && !key
                && let Ok(at) = u32::try_from(i)
            {
                self.occurrences.entry((scope, name)).or_default().push(at);
            }
        }
    }

    /// Identifier tokens that refer to `binding`, declarations included.
    fn uses(&self, binding: Binding<'a>) -> impl Iterator<Item = usize> + '_ {
        self.occurrences
            .get(&binding)
            .into_iter()
            .flatten()
            .map(|&i| i as usize)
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
                continue;
            }
            if self.declaration_tokens.contains(&u) {
                continue;
            }
            let indexed = if writable {
                self.lexed.is(u + 1, "[") && self.lexed.partner(u + 1).is_some()
            } else {
                self.read_only_index(u)
            };
            if !indexed {
                return false;
            }
        }
        assignments == 1
    }

    /// Whether the identifier at `u` is indexed (`u[...]`) in a way that
    /// cannot change the array: not assigned, updated, deleted, destructured
    /// into, looped into, or called as a method, which for an array can be
    /// `reverse`, `sort` or `push`.
    fn read_only_index(&self, u: usize) -> bool {
        let lx = &self.lexed;
        let Some(close) = lx.is(u + 1, "[").then(|| lx.partner(u + 1)).flatten() else {
            return false;
        };
        let after = close + 1;
        let called = lx.is(after, "(")
            || (lx.is(after, "?.") && lx.is(after + 1, "("))
            || lx.text(after).starts_with('`');
        !(self.writes_at(after)
            || called
            || self.updated_before(u)
            || u.checked_sub(1).is_some_and(|b| lx.is_word(b, "delete"))
            || self.in_pattern.get(u).copied().unwrap_or(true)
            || self.loop_target(u, after))
    }

    /// A prefix `++` or `--` on the expression starting at `u`.
    fn updated_before(&self, u: usize) -> bool {
        u.checked_sub(1)
            .is_some_and(|b| self.lexed.is(b, "++") || self.lexed.is(b, "--"))
    }

    /// The target of `for (… of …)` or `for (… in …)`, which the loop
    /// assigns: the expression starting at `u` and ending before `after`.
    fn loop_target(&self, u: usize, after: usize) -> bool {
        let lx = &self.lexed;
        let head = u.checked_sub(1).is_some_and(|b| lx.is(b, "("))
            && u.checked_sub(2).is_some_and(|b| {
                lx.is_word(b, "for")
                    || (lx.is_word(b, "await")
                        && b.checked_sub(1).is_some_and(|c| lx.is_word(c, "for")))
            });
        lx.is_word(after, "of") || (head && lx.is_word(after, "in"))
    }

    /// Whether `binding` is written other than by its `allowed` plain
    /// assignments (resets to `undefined` aside).
    fn rebound(&self, binding: Binding<'a>, allowed: usize) -> bool {
        let mut assignments = 0;
        for u in self.uses(binding) {
            if self.assignment_at(u) {
                assignments += 1;
            } else if (self.writes_at(u + 1) && !self.lexed.is(u + 1, "="))
                || self.updated_before(u)
                || self.in_pattern.get(u).copied().unwrap_or(true)
                || self.loop_target(u, u + 1)
            {
                return true;
            }
        }
        assignments > allowed
    }

    /// An assignment to the identifier at `i`, other than a reset to
    /// `undefined` (js-confuser clears a variable before its real value).
    fn assignment_at(&self, i: usize) -> bool {
        let member = i > 0 && self.lexed.is(i - 1, ".");
        let reset = self.lexed.is_word(i + 2, "undefined")
            || (self.lexed.is_word(i + 2, "void") && self.lexed.kind(i + 3) == Some(Kind::Number));
        self.lexed.is(i + 1, "=") && !member && !reset
    }

    fn single_assignment(&self, binding: Binding<'a>) -> bool {
        self.uses(binding)
            .filter(|&i| self.assignment_at(i))
            .nth(1)
            .is_none()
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
            // Only short literals can name the methods looked for; decoding
            // every literal would read a long one once per enclosing function.
            let strings: Vec<String> = (start..end)
                .filter(|&i| {
                    self.lexed
                        .tokens
                        .get(i)
                        .is_some_and(|t| t.end - t.start <= 16)
                })
                .filter_map(|i| self.lexed.string(i))
                .collect();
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
        self.natives.extend(found);
        let literals: Vec<(usize, Alphabet)> = (0..self.lexed.tokens.len())
            .filter(|&i| {
                self.lexed.kind(i) == Some(Kind::Str)
                    && self
                        .lexed
                        .tokens
                        .get(i)
                        .is_some_and(|t| t.end - t.start >= 93)
            })
            .filter_map(|i| Some((i, alphabet(&self.lexed.string(i)?)?)))
            .take(MAX_ALPHABETS)
            .collect();
        self.bind_decoders(literals);
    }

    /// Make the innermost one-argument function around each alphabet a
    /// basE91 decoder.
    fn bind_decoders(&mut self, alphabets: Vec<(usize, Alphabet)>) {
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
        let mut seen = HashSet::new();
        for i in 1..n {
            if self.lexed.is(i, "=")
                && self.lexed.is(i + 1, "{")
                && self.lexed.is(i + 2, "}")
                && self.lexed.kind(i - 1) == Some(Kind::Ident)
                && !(i >= 2 && self.lexed.is(i - 2, "."))
            {
                let binding = self.binding(i - 1);
                if seen.insert(binding) && self.indexed_once(binding, true) {
                    found.push(binding);
                }
            }
        }
        self.caches.extend(found);
    }

    /// Bindings assigned once with an array the interpreter can build: a
    /// literal array, a rotated one, one returned by a function, or a
    /// decompressed string table. Every other use must index it.
    fn find_tables(&mut self, budget: &mut Budget) {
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
            let binding = self.binding(i - 1);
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
                let mut run = Run::new(self, budget);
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
            for (binding, items, decoded) in values {
                self.tables.insert(binding, self.table_data.len());
                self.table_data.push(Table { items, decoded });
            }
        }
    }

    /// js-confuser's String Compression under control-flow flattening: the
    /// table is a property of a `with` scope object, split from the one
    /// LZString blob in the file, so no declaration names it. With exactly
    /// one blob, every `NAME = x.split("|")` names that table.
    fn find_split_tables(&mut self, budget: &mut Budget) {
        if !self.lexed.source.contains("decompressFromUTF16") {
            return;
        }
        let n = self.lexed.tokens.len();
        let mut blobs = Vec::new();
        for i in 0..n {
            if self.lexed.kind(i) == Some(Kind::Str)
                && self
                    .lexed
                    .tokens
                    .get(i)
                    .is_some_and(|t| t.end - t.start > 64)
                && let Some(text) = self.lexed.string(i)
                && super::looks_utf16_compressed(&text)
                && let Some(decoded) = super::decompress_utf16(&text, &mut budget.decoded)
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
        if blob.split('|').nth(MAX_TABLE).is_some() {
            tracing::debug!(bytes = blob.len(), "string table has too many entries");
            return;
        }
        // Each `NAME = S.split("|")`, by the binding of NAME.
        // Every check is made once per binding, however many splits repeat it.
        let parameters: HashSet<Binding<'a>> = self
            .defs
            .iter()
            .flat_map(|f| f.params.iter().map(|&p| (f.scope, self.word(p))))
            .collect();
        let mut decompressed: HashMap<Binding<'a>, bool> = HashMap::new();
        let mut splits: HashMap<Binding<'a>, HashSet<usize>> = HashMap::new();
        for i in 0..n.saturating_sub(6) {
            if self.lexed.kind(i) == Some(Kind::Ident)
                && self.lexed.is(i + 1, "=")
                && self.lexed.kind(i + 2) == Some(Kind::Ident)
                && self.lexed.is(i + 3, ".")
                && self.lexed.is_word(i + 4, "split")
                && self.lexed.is(i + 5, "(")
                && self.lexed.string(i + 6).as_deref() == Some("|")
                && self.lexed.is(i + 7, ")")
                && !self.declared.contains(&self.binding(i))
                && *decompressed
                    .entry(self.binding(i + 2))
                    .or_insert_with(|| self.only_decompressed(self.binding(i + 2), &parameters))
            {
                splits.entry(self.binding(i)).or_default().insert(i);
            }
        }
        // NAME must hold that table everywhere: written only by those
        // splits, and otherwise only read by index.
        let names: Vec<&'a str> = splits
            .iter()
            .filter(|(binding, sites)| {
                self.uses(**binding)
                    .all(|u| sites.contains(&u) || self.read_only_index(u))
            })
            .map(|(binding, _)| binding.1)
            .collect();
        if names.is_empty() {
            return;
        }
        let index = self.table_data.len();
        self.table_data.push(Table {
            items: blob.split('|').map(Value::from).collect(),
            decoded: true,
        });
        self.table_strings
            .extend(blob.split('|').map(str::to_string));
        self.named_tables
            .extend(names.into_iter().map(|name| (name, index)));
    }

    /// Whether `binding` only ever holds an LZString decompression: every
    /// assignment is `NAME = L.decompressFromUTF16(…)`, nothing else writes
    /// it, and it is no function's parameter.
    fn only_decompressed(&self, binding: Binding<'a>, parameters: &HashSet<Binding<'a>>) -> bool {
        let lx = &self.lexed;
        !parameters.contains(&binding)
            && self.uses(binding).all(|u| {
                if lx.is(u + 1, "=") {
                    lx.kind(u + 2) == Some(Kind::Ident)
                        && lx.is(u + 3, ".")
                        && lx.is_word(u + 4, "decompressFromUTF16")
                        && lx.is(u + 5, "(")
                } else {
                    !self.writes_at(u + 1)
                        && !self.updated_before(u)
                        && !self.in_pattern.get(u).copied().unwrap_or(true)
                        && !self.loop_target(u, u + 1)
                }
            })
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
            let binding = self.binding(start);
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
                && matches!(self.natives.get(&self.binding(i)), Some(Callee::Lzw))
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
        let any = self.table_data.iter().any(|t| {
            t.items
                .iter()
                .any(|v| matches!(v, Value::Str(s) if alphabet(s).is_some()))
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
                && let Some(&t) = self.tables.get(&self.binding(i))
                && let Some(index) = parse_number(self.word(i + 2)).and_then(f64_index)
                && let Some(Value::Str(s)) = self.table_data.get(t).and_then(|t| t.items.get(index))
                && let Some(alphabet) = alphabet(s)
            {
                found.push((i, alphabet));
                if found.len() >= MAX_ALPHABETS {
                    break;
                }
            }
        }
        self.bind_decoders(found);
    }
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
        // No 16-bit unit names an entry past these.
        if dict.len() < usize::from(u16::MAX) - 255 {
            dict.push((old.0, old.1 + 1));
        }
        old = (start, out.len() - start);
    }
    // An unpaired surrogate has no `str` form: fail rather than replace it.
    String::from_utf16(&out).ok()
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
    budget: &'p mut Budget,
    depth: usize,
    failures: Vec<u32>,
    successes: Vec<u32>,
    memo: HashMap<usize, Option<(Value, usize)>>,
    body_limit: usize,
    /// Decoder calls made while evaluating the current site.
    site_decodes: usize,
    /// See [`MAX_NESTING`].
    nesting: usize,
    decoded: usize,
    table_strings: usize,
    strings: Vec<String>,
    seen: HashSet<Rc<str>>,
}

impl<'p, 'a> Run<'p, 'a> {
    fn new(p: &'p Program<'a>, budget: &'p mut Budget) -> Self {
        Self {
            p,
            fuel: SITE_FUEL,
            budget,
            depth: 0,
            failures: vec![0; p.defs.len()],
            successes: vec![0; p.defs.len()],
            memo: HashMap::new(),
            body_limit: MAX_BODY,
            site_decodes: 0,
            nesting: 0,
            decoded: 0,
            table_strings: 0,
            strings: Vec::new(),
            seen: HashSet::new(),
        }
    }

    fn tick(&mut self) -> Option<()> {
        self.ticks(1)
    }

    /// Take `n` steps, for an operation that reads `n` tokens.
    fn ticks(&mut self, n: usize) -> Option<()> {
        self.fuel = self.fuel.checked_sub(n)?;
        self.budget.take(n, 0)
    }

    fn charge(&mut self, bytes: usize) -> Option<()> {
        self.budget.take(0, bytes)
    }

    /// Run `f` one nesting level deeper, failing past [`MAX_NESTING`].
    fn nested<T>(&mut self, f: impl FnOnce(&mut Self) -> Option<T>) -> Option<T> {
        if self.nesting >= MAX_NESTING {
            return None;
        }
        self.nesting += 1;
        let out = f(self);
        self.nesting -= 1;
        out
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
        self.charge(size_of_val(object.items.as_slice()))?;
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
            let binding = p.binding(i);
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
            if self.budget.steps == 0 {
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
        let binding = self.p.binding(i);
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
        self.nested(|run| run.binary_expr(frame, i, end, min, live))
    }

    fn binary_expr(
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
                            self.charge(old.str_len() + rhs.str_len())?;
                            binary(op.trim_end_matches('='), &old, &rhs)?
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
                        self.charge(value.str_len() + rhs.str_len())?;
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
            let (v, next, _) = self.nested(|run| run.unary(frame, i + 1, end, live))?;
            if !live {
                return Some((Value::Opaque, next, Place::None));
            }
            self.charge(v.str_len())?;
            let value = match op {
                "!" => Value::Bool(!v.truthy()?),
                "-" => Value::Num(-v.number()?),
                "+" => Value::Num(v.number()?),
                "~" => Value::Num(f64::from(!to_i32(v.number()?))),
                "typeof" => Value::from(v.type_name()?),
                "void" => Value::Undefined,
                _ => return None,
            };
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
                self.charge(key.str_len())?;
                if let Some(t) = table.take() {
                    let index = f64_index(key.number()?)?;
                    let table = self.p.table_data.get(t)?;
                    value = table.items.get(index)?.clone();
                    if table.decoded {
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
                self.charge(value.str_len())?;
                (value, place) = member(&value, &key)?;
            } else if lx.is(i, ".") && lx.kind(i + 1) == Some(Kind::Ident) {
                let key = lx.text(i + 1);
                i += 2;
                if !live {
                    value = Value::Opaque;
                    continue;
                }
                if table.is_some() {
                    return None;
                }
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
                    value = self.string_method(key, &value, &arg)?;
                    place = Place::None;
                    continue;
                }
                self.charge(value.str_len() + key.len())?;
                (value, place) = member(&value, key)?;
            } else if lx.is(i, "(") {
                let close = lx.partner(i)?;
                let args = self.list(frame, i + 1, close, live)?;
                i = close + 1;
                if !live {
                    value = Value::Opaque;
                    continue;
                }
                if table.is_some() {
                    return None;
                }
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
        // Decoding a literal or hashing a name reads the whole token.
        self.charge(text.len())?;
        match lx.kind(i)? {
            Kind::Number => Some((Value::Num(parse_number(text)?), i + 1, Place::None, None)),
            Kind::Str => Some((Value::from(lx.string(i)?), i + 1, Place::None, None)),
            Kind::Template | Kind::Regex => None,
            Kind::Punct => match text {
                "(" => {
                    let close = lx.partner(i)?;
                    let (v, next, _) = self.expr(frame, i + 1, close, 1, live)?;
                    (next == close).then_some((v, close + 1, Place::None, None))
                }
                "[" => {
                    let close = lx.partner(i)?;
                    let items = self.list(frame, i + 1, close, live)?;
                    let value = if live {
                        Object::array(items)?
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
                // A function expression is a value the interpreter never
                // calls.
                "function" => Some((Value::Opaque, self.function_end(i, end)?, Place::None, None)),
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
                if live {
                    self.charge(k.str_len())?;
                    k.text()?.into_owned()
                } else {
                    String::new()
                }
            } else {
                self.charge(lx.text(j).len())?;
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
        let binding = self.p.binding(i);
        if frame.scope == Some(binding.0)
            && let Some(v) = frame.locals.get(name)
        {
            return Some((v.clone(), i + 1, Place::Local(name), None));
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
                && let Some(hit) = self.memo.get(&i).cloned()
            {
                let (value, decodes) = hit?;
                self.site_decodes += decodes;
                return Some((value, close + 1, Place::None, None));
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
        let close = self.lx().partner(open)?;
        let mut args = self.list(frame, open + 1, close, true)?;
        if !args.is_empty() {
            args.remove(0);
        }
        Some((self.call(callee, args)?, close + 1))
    }

    /// The comma-separated expressions from `j` up to the bracket at
    /// `close`; a trailing comma is allowed, an elision is not.
    fn list(
        &mut self,
        frame: &mut Frame<'a>,
        mut j: usize,
        close: usize,
        live: bool,
    ) -> Option<Vec<Value>> {
        let lx = self.lx();
        let mut items = Vec::new();
        while j < close {
            if items.len() >= MAX_TABLE {
                return None;
            }
            let (item, next, _) = self.expr(frame, j, close, 2, live)?;
            items.push(item);
            j = next;
            if lx.is(j, ",") {
                j += 1;
            } else if j != close {
                return None;
            }
        }
        Some(items)
    }

    /// `target.split(arg)` or `target.join(arg)`, charging every byte read
    /// or written before it is touched.
    fn string_method(&mut self, name: &str, target: &Value, arg: &Value) -> Option<Value> {
        match (name, target) {
            ("split", Value::Str(s)) => {
                let sep = arg.text()?;
                if sep.is_empty() {
                    return None;
                }
                self.split(s, &sep)
            }
            ("join", Value::Obj(object)) => {
                let sep = arg.text()?;
                let object = object.borrow();
                let mut out = String::new();
                for (n, item) in object.items.iter().enumerate() {
                    let text = item.text()?;
                    let sep = if n == 0 { "" } else { &*sep };
                    self.charge(1 + sep.len() + text.len())?;
                    if out.len() + sep.len() + text.len() > MAX_DECODED {
                        return None;
                    }
                    out.push_str(sep);
                    out.push_str(&text);
                }
                Some(Value::from(out))
            }
            _ => None,
        }
    }

    /// The pieces of `text` as an array, charging what they will hold: a
    /// one-byte separator makes a whole element.
    fn split(&mut self, text: &str, separator: &str) -> Option<Value> {
        self.charge(text.len())?;
        let count = text.split(separator).take(MAX_TABLE + 1).count();
        if count > MAX_TABLE {
            return None;
        }
        self.charge(count * STRING_ITEM)?;
        Object::array(text.split(separator).map(Value::from).collect())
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
            // An object stored into another can close a reference cycle,
            // which `Rc` never frees: each run would leak it for good.
            Place::Member(..) if matches!(value, Value::Obj(_)) => None,
            Place::Member(object, key) => object.borrow_mut().set(key, value),
        }
    }

    fn call(&mut self, callee: Callee, args: Vec<Value>) -> Option<Value> {
        let first = || args.first().and_then(Value::text);
        match callee {
            Callee::Base91(alphabet) => {
                let text = first()?;
                self.charge(text.len())?;
                self.budget.decoded = self.budget.decoded.checked_sub(text.len())?;
                let bytes = base91(text.as_bytes(), self.p.alphabets.get(alphabet)?);
                let decoded: Rc<str> = String::from_utf8(bytes).ok()?.into();
                self.site_decodes += 1;
                Some(Value::Str(decoded))
            }
            Callee::Lzw => {
                let text = first()?;
                self.charge(text.len())?;
                let decoded = lzw(&text, &mut self.budget.decoded)?;
                self.site_decodes += 1;
                let table = self.split(&decoded, "|")?;
                if let Value::Obj(object) = &table {
                    for item in &object.borrow().items {
                        if let Value::Str(s) = item {
                            self.record(s);
                        }
                    }
                }
                Some(table)
            }
            Callee::LzString => {
                let text = first()?;
                self.charge(text.len())?;
                let decoded = super::decompress_utf16(&text, &mut self.budget.decoded)?;
                self.site_decodes += 1;
                for piece in decoded.split('|') {
                    self.record(&piece.into());
                }
                Some(Value::from(decoded))
            }
            Callee::Rotate => {
                let Some(Value::Obj(array)) = args.first() else {
                    return None;
                };
                let count = f64_index(args.get(1)?.number()?)?;
                self.charge(size_of_val(array.borrow().items.as_slice()))?;
                let mut items = array.borrow().items.clone();
                if !items.is_empty() {
                    let len = items.len();
                    items.rotate_left(count % len);
                }
                Object::array(items)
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
        self.ticks(f.params.len())?;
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
                Object::array(rest)?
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
        self.nested(|run| run.statement_at(frame, i, end))
    }

    fn statement_at(
        &mut self,
        frame: &mut Frame<'a>,
        i: usize,
        end: usize,
    ) -> Option<(Flow, usize)> {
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
                    self.tick()?;
                    if lx.kind(j) != Some(Kind::Ident) {
                        return None;
                    }
                    let name = lx.text(j);
                    j += 1;
                    if lx.is(j, "=") {
                        // An initializer the interpreter cannot evaluate
                        // (an obfuscator.io decoder alias, say) leaves the
                        // variable opaque: reading it fails, ignoring it
                        // does not.
                        let value =
                            if let Some((v, next, _)) = self.expr(frame, j + 1, end, 2, true) {
                                j = next;
                                v
                            } else {
                                j = self.p.expression_end(j + 1, end);
                                Value::Opaque
                            };
                        frame.locals.insert(name, value);
                    } else {
                        // A redeclaration without an initializer keeps the value.
                        frame.locals.entry(name).or_insert(Value::Undefined);
                    }
                    if lx.is(j, ",") {
                        j += 1;
                        continue;
                    }
                    break;
                }
                Some((Flow::Normal, skip_semicolon(lx, j, end)))
            }
            // Declarations are hoisted and resolved by scope.
            (Kind::Ident, "function") => Some((Flow::Normal, self.function_end(i, end)?)),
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
                let then_end = self.statement_end(close + 1, end, self.nesting)?;
                let has_else = lx.is_word(then_end, "else");
                let else_end = if has_else {
                    self.statement_end(then_end + 1, end, self.nesting)?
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

    /// The token after the statement starting at `i`, without running it;
    /// `depth` counts toward [`MAX_NESTING`] like the statements it skips.
    fn statement_end(&mut self, i: usize, end: usize, depth: usize) -> Option<usize> {
        if depth >= MAX_NESTING {
            return None;
        }
        let lx = self.lx();
        if lx.is(i, "{") {
            return Some(lx.partner(i)? + 1);
        }
        if lx.is_word(i, "if") {
            let close = lx.partner(i + 1)?;
            let then_end = self.statement_end(close + 1, end, depth + 1)?;
            if lx.is_word(then_end, "else") {
                return self.statement_end(then_end + 1, end, depth + 1);
            }
            return Some(then_end);
        }
        // Skipping an untaken branch runs no step, so the scan is charged
        // as work: a long branch skipped on every call must still cost.
        let mut j = i;
        let stop = loop {
            if j >= end {
                break end;
            }
            if let Some(p) = lx.partner(j) {
                if p < j {
                    break j;
                }
                j = p + 1;
                continue;
            }
            if lx.is(j, ";") {
                break j + 1;
            }
            j += 1;
        };
        self.charge(stop.saturating_sub(i))?;
        Some(stop)
    }

    /// The token after the body of the function whose keyword is at `i`.
    fn function_end(&mut self, i: usize, end: usize) -> Option<usize> {
        let lx = self.lx();
        let mut j = i + 1;
        while !lx.is(j, "{") {
            // Without a body there is nothing to skip: at `end` the bracket
            // is the enclosing one, and following it back would loop.
            if j >= end {
                return None;
            }
            self.tick()?;
            j = lx.partner(j).filter(|&p| p > j).map_or(j + 1, |p| p + 1);
        }
        Some(lx.partner(j)? + 1)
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
            // A lone surrogate has no `str` form; replacing it would put
            // back a different string.
            let value = match s.encode_utf16().nth(index) {
                Some(unit) => Value::from(char::from_u32(u32::from(unit))?.to_string()),
                None => Value::Undefined,
            };
            Some((value, Place::None))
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

fn binary(op: &str, a: &Value, b: &Value) -> Option<Value> {
    if matches!(a, Value::Opaque) || matches!(b, Value::Opaque) {
        return None;
    }
    Some(match op {
        "+" => {
            if matches!(a, Value::Str(_)) || matches!(b, Value::Str(_)) {
                let (a, b) = (a.text()?, b.text()?);
                if a.len() + b.len() > MAX_DECODED {
                    return None;
                }
                let mut s = String::with_capacity(a.len() + b.len());
                s.push_str(&a);
                s.push_str(&b);
                Value::from(s)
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

/// For each token, where [`Program::expression_end`] stops from it: the first
/// `,` or `;` at its own depth, or the bracket closing around it, bracket
/// groups skipped. Filled right to left in one pass, so every lookup is O(1)
/// and a chain like `a=a=a=…` or `x=>x=>…` costs linear time, not quadratic.
fn expression_stops(lx: &Lexed<'_>) -> Vec<u32> {
    let n = lx.tokens.len();
    let mut stops = vec![u32::try_from(n).unwrap_or(u32::MAX); n + 1];
    for i in (0..n).rev() {
        let stop = match lx.partner(i) {
            Some(p) if p < i => u32::try_from(i).ok(),
            Some(p) => stops.get(p + 1).copied(),
            None if lx.is(i, ",") || lx.is(i, ";") => u32::try_from(i).ok(),
            None => stops.get(i + 1).copied(),
        };
        if let (Some(stop), Some(slot)) = (stop, stops.get_mut(i)) {
            *slot = stop;
        }
    }
    stops
}

/// For each token, whether a destructuring assignment target may write it:
/// it lies in `[…]` or `{…}` followed by `=`, `of` or `in`, and not in what
/// such a pattern only reads: a subscript's index, a computed key or a
/// default value (`[o[T[0]]] = v` writes `o`; `{[T[1]]: x = T[2]} = v`
/// writes `x`). A class field's computed name (`[T[3]] = v` in a class
/// body) is read too. A `[` after an operand is a subscript, never a
/// pattern. One pass with a stack of open brackets: other brackets inherit
/// their context, so a pattern nested anywhere is still a target.
fn destructuring_targets(lx: &Lexed<'_>) -> Vec<bool> {
    /// An open bracket.
    #[derive(Clone, Copy, Default)]
    struct Frame {
        /// A pattern may write what lies inside.
        writes: bool,
        /// It is a level of the pattern itself, so `=` starts a default.
        pattern: bool,
        /// Inside a default value, until the next `,`.
        default: bool,
        /// It is a class body.
        class: bool,
    }
    let n = lx.tokens.len();
    let mut out = vec![false; n];
    let mut stack = vec![Frame::default()];
    for (i, slot) in out.iter_mut().enumerate() {
        let top = stack.last().copied().unwrap_or_default();
        let inherited = top.writes && !top.default;
        *slot = inherited;
        match lx.partner(i) {
            Some(close) if close > i => {
                let before = i.checked_sub(1);
                let after_any =
                    |words: &[&str]| before.is_some_and(|b| words.iter().any(|w| lx.is(b, w)));
                let square = lx.is(i, "[");
                let subscript = square
                    && before
                        .and_then(|b| Some(ends_operand(lx.kind(b)?, lx.text(b))))
                        .unwrap_or(false);
                let computed_key = square
                    && (lx.is(close + 1, ":") && after_any(&["{", ","])
                        || top.class && after_any(&["{", ";", "}", "static", "accessor"]));
                let level = (square || lx.is(i, "{")) && !subscript && !computed_key;
                let target = level
                    && (lx.is(close + 1, "=")
                        || lx.is_word(close + 1, "of")
                        || lx.is_word(close + 1, "in"));
                let writes = !subscript && !computed_key && (target || inherited);
                stack.push(Frame {
                    writes,
                    pattern: writes && level,
                    default: false,
                    class: lx.is(i, "{") && class_body(lx, i),
                });
                *slot = writes || inherited;
            }
            Some(_) => {
                stack.pop();
            }
            None if top.pattern && (lx.is(i, "=") || lx.is(i, ",")) => {
                if let Some(frame) = stack.last_mut() {
                    frame.default = lx.is(i, "=");
                }
            }
            None => {}
        }
    }
    out
}

/// Whether the `{` at `open` starts a class body: only names, `.`,
/// `extends` and bracketed groups lie between it and a `class` keyword.
/// Anything else, a `}` included, answers no: the reading under which
/// [`destructuring_targets`] stays sound.
fn class_body(lx: &Lexed<'_>, open: usize) -> bool {
    let mut j = open;
    while let Some(b) = j.checked_sub(1) {
        if lx.is_word(b, "class") {
            return !b
                .checked_sub(1)
                .is_some_and(|p| lx.is(p, ".") || lx.is(p, "?."));
        }
        j = match lx.partner(b) {
            Some(p) if p < b && !lx.is(b, "}") => p,
            None if lx.kind(b) == Some(Kind::Ident) || lx.is(b, ".") => b,
            _ => return false,
        };
    }
    false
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
            // A unary `+` converts: `+"1" + "2"` is the string "12", but
            // `+"12"` is the number 12.
            Some(Kind::Punct) if lexed.text(prev) == "+" => prev
                .checked_sub(1)
                .and_then(|b| Some(ends_operand(lexed.kind(b)?, lexed.text(b))))
                .unwrap_or(false),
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
    let mut budget = Budget::default();
    p.find_split_tables(&mut budget);
    p.find_tables(&mut budget);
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
        .map(|(b, &t)| format!("{b:?}[{}]", p.table_data[t].items.len()))
        .collect();
    tables.sort();
    out += &format!("tables {tables:?}\ncaches {:?}\n", p.caches);
    if let Ok(name) = std::env::var("UNPACK_DIAG_CALL") {
        let binding = (0, name.as_str());
        if let Some(&def) = p.functions.get(&binding) {
            let mut run = Run::new(&p, &mut budget);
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

#[cfg(test)]
mod tests {
    use super::{
        Budget, Kind, MAX_WORK, Program, TOTAL_FUEL, lex, lzw, number_text, reduce_within,
        string_number,
    };
    use crate::js_confuser::{has_alphabet_literal, recover};

    /// `code` in a source that passes for js-confuser output.
    fn hostile(code: &str) -> String {
        format!(
            "var z='decompressFromUTF16';{code}{}",
            " ".repeat(super::super::MIN_SOURCE)
        )
    }

    /// The budget left after reducing `code`.
    fn spent(code: &str) -> Budget {
        let source = hostile(code);
        let mut budget = Budget::default();
        reduce_within(lex(&source, usize::MAX).unwrap(), &mut budget);
        budget
    }

    #[test]
    fn deeply_nested_values_are_refused_not_dropped_recursively() {
        // Each wrapped value would be freed by one more recursive call.
        for wrap in ["a=[a];", "a={k:a};", "a=g(a);"] {
            let source = hostile(&format!(
                "function g(...r){{return r}}function f(){{var a=[0];{}return 1}}var T=f();T[0];",
                wrap.repeat(20_000)
            ));
            assert!(recover(source.as_bytes()).is_none());
        }
    }

    #[test]
    fn unclosed_literals_are_scanned_once() {
        // Each of these rescanned the rest of the source at every token.
        assert!(lex(&"/[".repeat(200_000), usize::MAX).is_none());
        for escaped in ["\\'", "\\\"", "\\`"] {
            let junk = escaped.repeat(200_000);
            assert!(!has_alphabet_literal(junk.as_bytes()));
            // A quote with no close on its line does not hide the next line.
            let alphabet: String = (b'#'..b'~')
                .map(char::from)
                .filter(|c| *c != '\\')
                .collect();
            let alphabet = alphabet.replace('\'', "!");
            assert_eq!(alphabet.len(), 90);
            let source = format!("\\'\\'\n'{alphabet} '");
            assert!(has_alphabet_literal(source.as_bytes()));
        }
        // A division after a word that can precede a regex is still one.
        assert!(lex("x = a.of / 2\n", usize::MAX).is_some());
    }

    #[test]
    fn parameters_bind_to_their_function_in_linear_time() {
        let names: Vec<String> = (0..20_000).map(|i| format!("a{i}")).collect();
        let source = format!("var a7;function f({}){{return a7}}a7;", names.join(","));
        let program = Program::new(lex(&source, usize::MAX).unwrap()).unwrap();
        let scopes: Vec<u32> = (0..program.lexed.tokens.len())
            .filter(|&i| program.lexed.kind(i) == Some(Kind::Ident) && program.word(i) == "a7")
            .map(|i| program.binding(i).0)
            .collect();
        assert_eq!(scopes, [0, 1, 1, 0]);
    }

    #[test]
    fn every_token_read_costs_a_step() {
        // A function without a body sent the interpreter back to the start
        // of the enclosing one, for one step however long the scan was.
        let left = spent(&format!(
            "function f(){{function{};}}var T=f();T[0];",
            " a".repeat(2000)
        ));
        assert!(TOTAL_FUEL - left.steps < 50_000);
        let used = |code: &str| TOTAL_FUEL - spent(code).steps;
        let table = "var T=['a','b'];T[0];";
        let names = ",a".repeat(1000);
        let calls = "g();".repeat(100);
        let parameters = format!("{table}function g(a{names}){{return 1}}{calls}");
        assert!(used(&parameters) >= 100_000);
        let declarations = format!("{table}function g(){{var a{names};return 1}}{calls}");
        assert!(used(&declarations) >= 100_000);
    }

    #[test]
    fn array_elements_are_charged_what_they_hold() {
        // Kilobytes of source must not hold gigabytes of one-byte elements.
        let split = format!(
            "function f(){{var s='||||||||||||||||';{}var r=[{}0];return 1}}var T=f();T[0];",
            "s=s+s;".repeat(11),
            "s.split('|'),".repeat(3)
        );
        let left = spent(&split);
        assert!(MAX_WORK - left.work > 3 * 32_768 * size_of::<super::Value>());
        assert!(left.work > 0);
        // A 16-bit unit cannot name more entries than the dictionary keeps.
        let text = "ab".repeat(50_000);
        assert_eq!(lzw(&text, &mut 0), Some(text));
    }

    #[test]
    fn runs_share_one_budget() {
        let source = hostile("var T=['a','b'];T[0];function g(){return 1}g();");
        let mut budget = Budget::default();
        reduce_within(lex(&source, usize::MAX).unwrap(), &mut budget);
        let first = budget.steps;
        assert!(first < TOTAL_FUEL);
        reduce_within(lex(&source, usize::MAX).unwrap(), &mut budget);
        assert_eq!(first - budget.steps, TOTAL_FUEL - first);
        assert!(budget.take(TOTAL_FUEL, 0).is_none());
        assert!(budget.exhausted);
    }

    #[test]
    fn numbers_print_as_javascript_prints_them() {
        for (n, text) in [
            (0.0, "0"),
            (-0.0, "0"),
            (123.0, "123"),
            (-5.0, "-5"),
            (0.5, "0.5"),
            (12.34, "12.34"),
            (1.5e-6, "0.0000015"),
            (1e-7, "1e-7"),
            (1.25e-7, "1.25e-7"),
            (1e20, "100000000000000000000"),
            (1e21, "1e+21"),
            (1.5e300, "1.5e+300"),
            (f64::MAX, "1.7976931348623157e+308"),
            (f64::NAN, "NaN"),
            (f64::NEG_INFINITY, "-Infinity"),
        ] {
            assert_eq!(number_text(n), text, "{n:e}");
        }
    }

    #[test]
    fn strings_convert_as_javascript_converts_them() {
        for (text, n) in [
            ("", 0.0),
            ("  42\n", 42.0),
            ("\u{feff}7", 7.0),
            ("-1.5e3", -1500.0),
            ("+.5", 0.5),
            ("0x1F", 31.0),
            ("0B101", 5.0),
            ("Infinity", f64::INFINITY),
            ("-Infinity", f64::NEG_INFINITY),
        ] {
            assert_eq!(string_number(text), Some(n), "{text:?}");
        }
        // Separators and Rust-only spellings are NaN in JavaScript.
        for text in [
            "1_000", "inf", "nan", "infinity", "--1", "+-1", "0x", "-0x10", "1e", ".", "\u{85}1",
        ] {
            assert!(string_number(text).is_some_and(f64::is_nan), "{text:?}");
        }
        // Not evaluated rather than approximated.
        assert_eq!(string_number(&"9".repeat(2000)), None);
        assert_eq!(string_number("0x20000000000001"), None);
    }
}
