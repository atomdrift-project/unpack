//! Python payloads whose encoded text is assembled from pieces before it
//! is decoded: `X = ''` then `X += '…'` sixty times, `X = 'a' + 'b'`,
//! `''.join([...])`, a list grown with `append`, then `base64.b64decode(X)`
//! and usually `zlib.decompress` and `exec`.
//!
//! String extractors see only the pieces, each too short to decode, so the
//! program is invisible until they are put back together. This module does
//! that over the caller's Python syntax tree: it finds calls to the
//! `base64` decoders, rebuilds a joined argument from the straight-line
//! string assignments before the call (its own block's, then the module's),
//! decodes it, and inflates a zlib, gzip or xz stream it finds. A single
//! literal is left to the string extractors.
//!
//! Only string literals, `+`, `+=`, `join`, `append`, `extend` and
//! `encode`/`decode` are evaluated; nothing is imported or run. Work and
//! output are bounded, and the decoded result must be text or carry a
//! compression header whose checksum holds, so a wrong reconstruction
//! yields nothing.

use std::collections::HashMap;
use std::io::Read;

use base64::Engine as _;
use tree_sitter::{Node, Tree};

/// Largest source considered.
const MAX_SOURCE: usize = 8 * 1024 * 1024;
/// Largest rebuilt value, and largest decompressed payload.
const MAX_VALUE: usize = 16 * 1024 * 1024;
/// Decoder calls examined per file.
const MAX_SINKS: usize = 32;
/// Expression nodes evaluated per file.
const FUEL: usize = 1_000_000;
/// Bytes copied out of bindings per file.
const MAX_COPIED: usize = 4 * MAX_VALUE;
/// Most strings one list may hold. `a.extend(a)` doubles a list of empty
/// strings without adding a byte of text.
const MAX_ITEMS: usize = 1 << 20;
/// Memory one list item takes besides its text, charged when it is copied.
const ITEM_COST: usize = 32;
/// Most payload bytes returned per file.
const MAX_OUTPUT: usize = 4 * MAX_VALUE;
/// Most memory the xz decoder may use. A stream names its own dictionary
/// size, up to 4 GiB; `xz -9` needs 65 MiB.
const XZ_MEMORY: u64 = 128 * 1024 * 1024;
/// Nodes walked looking for decoder calls.
const MAX_NODES: usize = 2_000_000;

/// The `base64` module's decoders, by the name they are called with.
const DECODERS: &[&str] = &[
    "b64decode",
    "standard_b64decode",
    "urlsafe_b64decode",
    "decodebytes",
    "decodestring",
    "b32decode",
    "b16decode",
    "b85decode",
];

/// A payload a Python file decodes from a joined string.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Payload {
    /// Where the first piece starts in the source.
    pub offset: usize,
    /// The decoded bytes.
    pub data: Vec<u8>,
    /// Whether `data` is UTF-8 text.
    pub text: bool,
    /// The decodings applied, outermost first, e.g. `["base64", "zlib"]`.
    pub chain: Vec<&'static str>,
    /// How many literals the encoded text was joined from.
    pub pieces: usize,
}

/// Whether `source` may hold a joined payload: it names a `base64` decoder
/// and has a `+`, a `join` or adjacent literals. A few substring scans; parse only when true.
pub fn worth_parsing(source: &str) -> bool {
    source.len() <= MAX_SOURCE
        && DECODERS.iter().any(|name| source.contains(name))
        && (source.contains('+') || source.contains(".join(") || adjacent_literals(source))
}

/// Whether two quoted literals stand next to each other (`'a' 'b'`,
/// possibly across lines), Python's implicit concatenation.
fn adjacent_literals(source: &str) -> bool {
    let bytes = source.as_bytes();
    memchr::memchr2_iter(b'\'', b'"', bytes).any(|at| {
        let rest = bytes.get(at + 1..).unwrap_or_default();
        let gap = rest.iter().take_while(|b| b.is_ascii_whitespace()).count();
        gap > 0
            && rest.get(gap..).is_some_and(|tail| {
                let prefix = tail
                    .iter()
                    .take(2)
                    .take_while(|b| b"bBrRuU".contains(b))
                    .count();
                tail.get(prefix).is_some_and(|&q| q == b'\'' || q == b'"')
            })
    })
}

#[derive(Clone)]
enum Value {
    Text {
        text: String,
        pieces: usize,
        offset: usize,
    },
    List {
        items: Vec<String>,
        /// The items' text bytes together, kept so an append costs no scan.
        bytes: usize,
        offset: usize,
    },
}

struct Eval<'a> {
    source: &'a str,
    fuel: usize,
    /// Bytes copied out of bindings, so `X = X + '…'` repeated stays linear.
    copied: usize,
}

impl Eval<'_> {
    fn text(&self, node: Node<'_>) -> Option<&str> {
        self.source.get(node.byte_range())
    }

    fn literal(&self, node: Node<'_>) -> Option<String> {
        let raw = self.text(node)?;
        let prefix = raw.find(['\'', '"'])?;
        let flags = raw.get(..prefix)?.to_ascii_lowercase();
        if flags.len() > 2 || flags.chars().any(|c| !matches!(c, 'r' | 'b' | 'u')) {
            return None;
        }
        let quoted = raw.get(prefix..)?;
        let quote = if quoted.starts_with("'''") || quoted.starts_with("\"\"\"") {
            quoted.get(..3)?
        } else {
            quoted.get(..1)?
        };
        let body = quoted.strip_prefix(quote)?.strip_suffix(quote)?;
        Some(if flags.contains('r') {
            body.to_owned()
        } else {
            crate::script::decode_escapes(body)
        })
    }

    fn eval(
        &mut self,
        node: Node<'_>,
        env: &HashMap<String, Value>,
        depth: usize,
    ) -> Option<Value> {
        if depth > 64 || self.fuel == 0 {
            return None;
        }
        self.fuel -= 1;
        match node.kind() {
            "string" => Some(Value::Text {
                text: self.literal(node)?,
                pieces: 1,
                offset: node.start_byte(),
            }),
            "concatenated_string" | "binary_operator" => {
                if node.kind() == "binary_operator"
                    && self.text(node.child_by_field_name("operator")?)? != "+"
                {
                    return None;
                }
                let mut cursor = node.walk();
                let parts: Vec<_> = node.named_children(&mut cursor).collect();
                let mut acc: Option<Value> = None;
                for part in parts {
                    let value = self.eval(part, env, depth + 1)?;
                    acc = Some(match acc {
                        None => value,
                        Some(left) => concat(left, value)?,
                    });
                }
                acc
            }
            "parenthesized_expression" => self.eval(node.named_child(0)?, env, depth + 1),
            "identifier" => {
                let value = env.get(self.text(node)?)?;
                let size = match value {
                    Value::Text { text, .. } => text.len(),
                    Value::List { items, bytes, .. } => bytes + items.len() * ITEM_COST,
                };
                self.copied = self.copied.saturating_add(size);
                if self.copied > MAX_COPIED {
                    self.fuel = 0;
                    return None;
                }
                Some(value.clone())
            }
            "list" | "tuple" => {
                let mut cursor = node.walk();
                let elements: Vec<_> = node.named_children(&mut cursor).collect();
                let mut items = Vec::with_capacity(elements.len());
                let mut total = 0usize;
                for element in elements {
                    let Value::Text { text, .. } = self.eval(element, env, depth + 1)? else {
                        return None;
                    };
                    total = total.checked_add(text.len())?;
                    if total > MAX_VALUE {
                        return None;
                    }
                    items.push(text);
                }
                Some(Value::List {
                    items,
                    bytes: total,
                    offset: node.start_byte(),
                })
            }
            "call" => self.call(node, env, depth),
            _ => None,
        }
    }

    fn call(
        &mut self,
        node: Node<'_>,
        env: &HashMap<String, Value>,
        depth: usize,
    ) -> Option<Value> {
        let function = node.child_by_field_name("function")?;
        let arguments = node.child_by_field_name("arguments")?;
        let mut cursor = arguments.walk();
        let args: Vec<_> = arguments.named_children(&mut cursor).collect();
        match function.kind() {
            "attribute" => {
                let object = function.child_by_field_name("object")?;
                match self.text(function.child_by_field_name("attribute")?)? {
                    "join" => {
                        let Value::Text { text: sep, .. } = self.eval(object, env, depth + 1)?
                        else {
                            return None;
                        };
                        let [arg] = args.as_slice() else { return None };
                        let Value::List {
                            items,
                            bytes,
                            offset,
                        } = self.eval(*arg, env, depth + 1)?
                        else {
                            return None;
                        };
                        let total = bytes.checked_add(sep.len().checked_mul(items.len())?)?;
                        if total > MAX_VALUE {
                            return None;
                        }
                        Some(Value::Text {
                            pieces: items.len(),
                            text: items.join(&sep),
                            offset,
                        })
                    }
                    "encode" | "decode" if args.len() <= 2 => self.eval(object, env, depth + 1),
                    _ => None,
                }
            }
            // `bytes(x, 'ascii')`, `str(x)`.
            "identifier" if matches!(self.text(function)?, "bytes" | "str") => {
                self.eval(*args.first()?, env, depth + 1)
            }
            _ => None,
        }
    }

    /// Apply one statement of a straight-line block to `env`.
    fn statement(&mut self, node: Node<'_>, env: &mut HashMap<String, Value>) {
        let Some(inner) = node.named_child(0) else {
            return;
        };
        if node.kind() != "expression_statement" {
            return;
        }
        match inner.kind() {
            "assignment" => {
                let (Some(left), Some(right)) = (
                    inner.child_by_field_name("left"),
                    inner.child_by_field_name("right"),
                ) else {
                    return;
                };
                if left.kind() != "identifier" {
                    return;
                }
                let Some(name) = self.text(left).map(str::to_owned) else {
                    return;
                };
                match self.eval(right, env, 0) {
                    Some(value) => env.insert(name, value),
                    None => env.remove(&name),
                };
            }
            "augmented_assignment" => {
                let (Some(left), Some(right), Some(op)) = (
                    inner.child_by_field_name("left"),
                    inner.child_by_field_name("right"),
                    inner.child_by_field_name("operator"),
                ) else {
                    return;
                };
                let Some(name) = self.text(left).map(str::to_owned) else {
                    return;
                };
                let joined = (self.text(op) == Some("+="))
                    .then(|| self.eval(right, env, 0))
                    .flatten()
                    .and_then(|right| concat(env.remove(&name)?, right));
                match joined {
                    Some(value) => env.insert(name, value),
                    None => env.remove(&name),
                };
            }
            "call" => {
                // `parts.append('…')`, `parts.extend([...])`.
                let Some(function) = inner.child_by_field_name("function") else {
                    return;
                };
                if function.kind() != "attribute" {
                    return;
                }
                let (Some(object), Some(method), Some(arguments)) = (
                    function.child_by_field_name("object"),
                    function.child_by_field_name("attribute"),
                    inner.child_by_field_name("arguments"),
                ) else {
                    return;
                };
                let Some(name) = self.text(object).map(str::to_owned) else {
                    return;
                };
                if !matches!(env.get(&name), Some(Value::List { .. })) {
                    return;
                }
                let method = self.text(method).unwrap_or_default().to_owned();
                let arg = arguments.named_child(0);
                let value = arg.and_then(|arg| self.eval(arg, env, 0));
                let grown = match (method.as_str(), value) {
                    ("append", Some(text @ Value::Text { .. })) => env
                        .remove(&name)
                        .and_then(|list| concat(list, list_of(text))),
                    ("extend", Some(list @ Value::List { .. })) => {
                        env.remove(&name).and_then(|old| concat(old, list))
                    }
                    _ => None,
                };
                match grown {
                    Some(value) => env.insert(name, value),
                    None => env.remove(&name),
                };
            }
            _ => {}
        }
    }

    /// The bindings straight-line statements of `block` make before
    /// `stop` (a child of `block`), on top of `env`.
    fn block_env(&mut self, block: Node<'_>, stop: Node<'_>, env: &mut HashMap<String, Value>) {
        let mut cursor = block.walk();
        for statement in block.named_children(&mut cursor) {
            if statement.id() == stop.id() || self.fuel == 0 {
                break;
            }
            self.statement(statement, env);
        }
    }
}

fn list_of(value: Value) -> Value {
    match value {
        Value::Text { text, offset, .. } => Value::List {
            bytes: text.len(),
            items: vec![text],
            offset,
        },
        list @ Value::List { .. } => list,
    }
}

fn concat(left: Value, right: Value) -> Option<Value> {
    match (left, right) {
        (
            Value::Text {
                mut text,
                pieces,
                offset,
            },
            Value::Text {
                text: more,
                pieces: added,
                offset: other,
            },
        ) => {
            if text.len().checked_add(more.len())? > MAX_VALUE {
                return None;
            }
            // An empty seed (`X = ''`) is not a piece.
            let seed = text.is_empty();
            text.push_str(&more);
            Some(Value::Text {
                text,
                pieces: if seed { added } else { pieces + added },
                offset: if seed { other } else { offset.min(other) },
            })
        }
        (
            Value::List {
                mut items,
                bytes,
                offset,
            },
            Value::List {
                items: more,
                bytes: added,
                ..
            },
        ) => {
            let bytes = bytes + added;
            if bytes > MAX_VALUE || items.len() + more.len() > MAX_ITEMS {
                return None;
            }
            items.extend(more);
            Some(Value::List {
                items,
                bytes,
                offset,
            })
        }
        _ => None,
    }
}

/// Where a decoder call sits: its innermost and outermost statements, each
/// with the block or module that holds it.
struct Site<'t> {
    statement: Node<'t>,
    block: Node<'t>,
    top: Node<'t>,
    module: Node<'t>,
}

impl<'t> Site<'t> {
    /// The site of `node`, whose ancestors are `path`, outermost first.
    ///
    /// The path comes from the tree walk because `Node::parent` searches down
    /// from the root: climbing a deep tree with it takes quadratic time.
    fn new(path: &[Node<'t>], node: Node<'t>) -> Option<Self> {
        let child = |index: usize| path.get(index + 1).copied().unwrap_or(node);
        let block = path
            .iter()
            .rposition(|n| matches!(n.kind(), "block" | "module"))?;
        Some(Self {
            statement: child(block),
            block: *path.get(block)?,
            top: child(0),
            module: *path.first()?,
        })
    }
}

fn decode_text(name: &str, text: &str) -> Option<(Vec<u8>, &'static str)> {
    let squeezed: Vec<u8> = text.bytes().filter(|b| !b.is_ascii_whitespace()).collect();
    match name {
        "b32decode" => Some((data_encoding::BASE32.decode(&squeezed).ok()?, "base32")),
        "b16decode" => Some((
            data_encoding::HEXUPPER_PERMISSIVE.decode(&squeezed).ok()?,
            "hex",
        )),
        "b85decode" => Some((crate::base85::decode_rfc1924(&squeezed)?, "base85")),
        "urlsafe_b64decode" => Some((
            base64::engine::general_purpose::URL_SAFE
                .decode(&squeezed)
                .ok()?,
            "base64",
        )),
        _ => Some((
            base64::engine::general_purpose::STANDARD
                .decode(&squeezed)
                .ok()?,
            "base64",
        )),
    }
}

/// `data` inflated when it opens with a zlib, gzip or xz header and the
/// stream decodes completely within [`MAX_VALUE`].
fn inflate(data: &[u8]) -> Option<(Vec<u8>, &'static str)> {
    fn read_all(reader: impl Read) -> Option<Vec<u8>> {
        let mut out = Vec::new();
        let limit = u64::try_from(MAX_VALUE).ok()?;
        reader.take(limit + 1).read_to_end(&mut out).ok()?;
        (out.len() <= MAX_VALUE).then_some(out)
    }
    match data {
        [0x78, flags, ..] if (0x7800u16 | u16::from(*flags)).is_multiple_of(31) => {
            Some((read_all(flate2::read::ZlibDecoder::new(data))?, "zlib"))
        }
        [0x1f, 0x8b, ..] => Some((read_all(flate2::read::GzDecoder::new(data))?, "gzip")),
        [0xfd, b'7', b'z', b'X', b'Z', 0, ..] => {
            let stream = xz2::stream::Stream::new_stream_decoder(XZ_MEMORY, 0).ok()?;
            let reader = xz2::read::XzDecoder::new_stream(data, stream);
            Some((read_all(reader)?, "xz"))
        }
        _ => None,
    }
}

fn is_text(data: &[u8]) -> bool {
    let Ok(text) = std::str::from_utf8(data) else {
        return false;
    };
    !text.is_empty()
        && text
            .chars()
            .take(4096)
            .all(|c| !c.is_control() || matches!(c, '\n' | '\r' | '\t' | '\u{c}'))
}

/// Every payload `source` (parsed as `tree`) decodes from a string joined
/// from two or more literals.
pub fn decode(source: &str, tree: &Tree) -> Vec<Payload> {
    if !worth_parsing(source) {
        return Vec::new();
    }
    let mut sinks = Vec::new();
    let mut cursor = tree.walk();
    let mut path = Vec::new();
    let mut visited = 0usize;
    'walk: loop {
        let node = cursor.node();
        visited += 1;
        if visited > MAX_NODES {
            break;
        }
        if node.kind() == "call"
            && let Some(name) = decoder_name(source, node)
            && let Some(site) = Site::new(&path, node)
        {
            sinks.push((node, name, site));
            if sinks.len() == MAX_SINKS {
                break;
            }
        }
        if cursor.goto_first_child() {
            path.push(node);
            continue;
        }
        if cursor.goto_next_sibling() {
            continue;
        }
        loop {
            if !cursor.goto_parent() {
                break 'walk;
            }
            path.pop();
            if cursor.goto_next_sibling() {
                break;
            }
        }
    }
    let mut eval = Eval {
        source,
        fuel: FUEL,
        copied: 0,
    };
    let mut out: Vec<Payload> = Vec::new();
    let mut room = MAX_OUTPUT;
    for (call, name, site) in sinks {
        let Some(payload) = sink(&mut eval, call, name, &site) else {
            continue;
        };
        if out.iter().any(|seen| seen.data == payload.data) {
            continue;
        }
        // One that does not fit is skipped, so it cannot hide a smaller one.
        let Some(left) = room.checked_sub(payload.data.len()) else {
            tracing::debug!(offset = payload.offset, "payload past the output limit");
            continue;
        };
        room = left;
        out.push(payload);
    }
    out
}

/// The decoder a `call` node invokes, when it is one of [`DECODERS`].
fn decoder_name(source: &str, call: Node<'_>) -> Option<&'static str> {
    let function = call.child_by_field_name("function")?;
    let name = match function.kind() {
        "attribute" => function.child_by_field_name("attribute")?,
        "identifier" => function,
        _ => return None,
    };
    let text = source.get(name.byte_range())?;
    DECODERS.iter().copied().find(|&d| d == text)
}

fn sink(
    eval: &mut Eval<'_>,
    call: Node<'_>,
    name: &'static str,
    site: &Site<'_>,
) -> Option<Payload> {
    let argument = call.child_by_field_name("arguments")?.named_child(0)?;
    // The module's bindings before the outermost statement, then the
    // innermost block's before this one.
    let mut env = HashMap::new();
    eval.block_env(site.module, site.top, &mut env);
    if site.block.kind() != "module" {
        eval.block_env(site.block, site.statement, &mut env);
    }
    let Value::Text {
        text,
        pieces,
        offset,
    } = eval.eval(argument, &env, 0)?
    else {
        return None;
    };
    if pieces < 2 {
        return None;
    }
    let (decoded, step) = decode_text(name, &text)?;
    let mut chain = vec![step];
    let data = match inflate(&decoded) {
        Some((inflated, step)) => {
            chain.push(step);
            inflated
        }
        None => decoded,
    };
    let text = is_text(&data);
    // Unless it inflated, decoded binary is as likely noise as payload.
    if !text && chain.len() == 1 {
        return None;
    }
    Some(Payload {
        offset,
        data,
        text,
        chain,
        pieces,
    })
}

#[cfg(test)]
#[path = "python_joined_payload_test.rs"]
mod tests;
