//! Minimal CPython `marshal` reader — just enough to decode a PYZ TOC.
//!
//! A PYZ TOC is a `list[tuple[str, tuple[int, int, int]]]` (or a dict in older
//! pyinstaller releases). Decoding requires only a handful of marshal type
//! codes; the rest are left unimplemented intentionally.

/// Why a marshal stream could not be read.
#[derive(Debug)]
pub(crate) enum MarshalError {
    /// The stream ended inside a value.
    ShortRead,
    /// A type code this reader does not decode.
    UnsupportedType(u8),
    /// The value is not a PYZ table of contents.
    UnexpectedShape,
    /// Containers nested past the given depth.
    NestingTooDeep(usize),
    /// Back-references copied more string bytes than the stream holds.
    ReferenceBudget,
    /// The stream holds more values than any table of contents.
    TooManyValues,
}

impl std::fmt::Display for MarshalError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::ShortRead => f.write_str("short read"),
            Self::UnsupportedType(code) => write!(f, "unsupported marshal type: {code:#x}"),
            Self::UnexpectedShape => f.write_str("unexpected shape"),
            Self::NestingTooDeep(depth) => write!(f, "nesting deeper than {depth} levels"),
            Self::ReferenceBudget => f.write_str("back-references copy too many bytes"),
            Self::TooManyValues => f.write_str("too many values"),
        }
    }
}

#[derive(Debug)]
pub(crate) struct PyzEntry {
    pub key: String,
    pub is_pkg: bool,
    pub pos: usize,
    pub length: usize,
}

#[derive(Debug, Clone)]
enum Value {
    None,
    Bool(bool),
    Int(i64),
    Str(String),
    Bytes(Vec<u8>),
    Tuple(Vec<Value>),
    List(Vec<Value>),
    Dict(Vec<(Value, Value)>),
}

const FLAG_REF: u8 = 0x80;

/// Maximum container nesting accepted in a marshalled value. A PYZ TOC is
/// `list[tuple[str, tuple[int, int, int]]]` — depth 3 — so anything past this
/// is not a TOC but a crafted nesting bomb: each level costs only five bytes
/// (`(` + u32 count) against the reader's per-level stack frame, so without a
/// bound a few hundred KB of hostile marshal data overflows the analysis
/// stack, which no `catch_unwind` upstream can contain.
const MAX_NESTING_DEPTH: usize = 500;

/// Most values read from one stream. A value can be a single byte of input
/// but takes 32 bytes of memory, so the stream's size alone does not bound
/// them. Each member of a TOC takes six; this allows over 300,000 members.
const MAX_VALUES: usize = 2_000_000;

struct Reader<'a> {
    buf: &'a [u8],
    pos: usize,
    refs: Vec<Value>,
    /// String bytes back-references may still copy, so a stream of
    /// five-byte references to one long string cannot amplify the input.
    copy_budget: usize,
    /// Values that may still be read.
    values: usize,
}

impl<'a> Reader<'a> {
    fn new(buf: &'a [u8]) -> Self {
        Self {
            buf,
            pos: 0,
            refs: Vec::new(),
            copy_budget: buf.len(),
            values: MAX_VALUES,
        }
    }

    fn take(&mut self, n: usize) -> Result<&'a [u8], MarshalError> {
        let end = self.pos.checked_add(n).ok_or(MarshalError::ShortRead)?;
        let slice = self.buf.get(self.pos..end).ok_or(MarshalError::ShortRead)?;
        self.pos = end;
        Ok(slice)
    }

    fn u8(&mut self) -> Result<u8, MarshalError> {
        self.take(1)?
            .first()
            .copied()
            .ok_or(MarshalError::ShortRead)
    }

    fn u32_le(&mut self) -> Result<u32, MarshalError> {
        let bytes = self.take(4)?.first_chunk::<4>().copied();
        Ok(u32::from_le_bytes(bytes.ok_or(MarshalError::ShortRead)?))
    }

    fn read_value(&mut self, depth: usize) -> Result<Value, MarshalError> {
        if depth > MAX_NESTING_DEPTH {
            return Err(MarshalError::NestingTooDeep(MAX_NESTING_DEPTH));
        }
        self.values = self
            .values
            .checked_sub(1)
            .ok_or(MarshalError::TooManyValues)?;
        let code = self.u8()?;
        let has_ref = (code & FLAG_REF) != 0;
        let kind = code & !FLAG_REF;
        // Reserve a ref slot before recursing so cycles resolve in order.
        let slot = if has_ref {
            let idx = self.refs.len();
            self.refs.push(Value::None);
            Some(idx)
        } else {
            None
        };

        let value = match kind {
            b'0' | b'N' => Value::None,
            b'T' => Value::Bool(true),
            b'F' => Value::Bool(false),
            b'i' => {
                let value = self.u32_le()?.cast_signed();
                Value::Int(i64::from(value))
            }
            b'I' => {
                let s = self.take(8)?;
                let mut arr = [0u8; 8];
                arr.copy_from_slice(s);
                Value::Int(i64::from_le_bytes(arr))
            }
            // Byte strings.
            b's' | b't' => {
                let len = self.u32_le()? as usize;
                let bytes = self.take(len)?.to_vec();
                Value::Bytes(bytes)
            }
            // Unicode / ASCII strings (4-byte length).
            b'u' | b'a' | b'A' => {
                let len = self.u32_le()? as usize;
                let bytes = self.take(len)?;
                Value::Str(String::from_utf8_lossy(bytes).into_owned())
            }
            // Short ASCII (1-byte length).
            b'z' | b'Z' => {
                let len = self.u8()? as usize;
                let bytes = self.take(len)?;
                Value::Str(String::from_utf8_lossy(bytes).into_owned())
            }
            // Tuples.
            b'(' => {
                let n = self.u32_le()? as usize;
                let mut items = Vec::with_capacity(n.min(1024));
                for _ in 0..n {
                    items.push(self.read_value(depth + 1)?);
                }
                Value::Tuple(items)
            }
            b')' => {
                let n = self.u8()? as usize;
                let mut items = Vec::with_capacity(n);
                for _ in 0..n {
                    items.push(self.read_value(depth + 1)?);
                }
                Value::Tuple(items)
            }
            b'[' => {
                let n = self.u32_le()? as usize;
                let mut items = Vec::with_capacity(n.min(1024));
                for _ in 0..n {
                    items.push(self.read_value(depth + 1)?);
                }
                Value::List(items)
            }
            b'{' => {
                // Dict: key/value pairs terminated by TYPE_NULL ('0').
                let mut items = Vec::new();
                loop {
                    // Peek for terminator.
                    if self.buf.get(self.pos).copied() == Some(b'0') {
                        self.pos += 1;
                        break;
                    }
                    let k = self.read_value(depth + 1)?;
                    let v = self.read_value(depth + 1)?;
                    items.push((k, v));
                }
                Value::Dict(items)
            }
            b'r' => {
                let idx = self.u32_le()? as usize;
                let value = self.refs.get(idx).cloned().unwrap_or(Value::None);
                let copied = match &value {
                    Value::Str(s) => s.len(),
                    Value::Bytes(b) => b.len(),
                    _ => 0,
                };
                self.copy_budget = self
                    .copy_budget
                    .checked_sub(copied)
                    .ok_or(MarshalError::ReferenceBudget)?;
                value
            }
            other => return Err(MarshalError::UnsupportedType(other)),
        };

        // Only scalars are kept for back-references. A TOC never refers back
        // to a container, and storing one would make every flagged level a
        // deep copy of its subtree, and every reference to it another: a
        // few bytes of nested references would expand exponentially.
        if let Some(idx) = slot
            && let Some(slot) = self.refs.get_mut(idx)
            && !matches!(value, Value::Tuple(_) | Value::List(_) | Value::Dict(_))
        {
            *slot = value.clone();
        }
        Ok(value)
    }
}

/// Parse a PYZ TOC blob and return the list of inner entries.
pub(crate) fn parse_pyz_toc(data: &[u8]) -> Result<Vec<PyzEntry>, MarshalError> {
    let mut reader = Reader::new(data);
    let root = reader.read_value(0)?;
    let items: Vec<(Value, Value)> = match root {
        // pyinstaller 3.1+ — list of (key, value) tuples.
        Value::List(list) => list
            .into_iter()
            .filter_map(|v| match v {
                Value::Tuple(t) if t.len() == 2 => {
                    let mut iter = t.into_iter();
                    Some((iter.next()?, iter.next()?))
                }
                _ => None,
            })
            .collect(),
        // pyinstaller <3.1 — dict.
        Value::Dict(d) => d,
        _ => return Err(MarshalError::UnexpectedShape),
    };

    let mut out = Vec::with_capacity(items.len());
    for (key, value) in items {
        let key_str = match key {
            Value::Str(s) => s,
            Value::Bytes(b) => String::from_utf8_lossy(&b).into_owned(),
            _ => continue,
        };
        let inner = match value {
            Value::Tuple(t) if t.len() == 3 => t,
            _ => continue,
        };
        let is_pkg = matches!(inner.first(), Some(Value::Int(n)) if *n != 0)
            || matches!(inner.first(), Some(Value::Bool(true)));
        let offset = |value: Option<&Value>| match value {
            Some(Value::Int(n)) => usize::try_from(*n).ok(),
            _ => None,
        };
        let (Some(pos), Some(length)) = (offset(inner.get(1)), offset(inner.get(2))) else {
            continue;
        };
        out.push(PyzEntry {
            key: key_str,
            is_pkg,
            pos,
            length,
        });
    }
    Ok(out)
}

#[cfg(test)]
#[allow(clippy::unwrap_used)]
mod tests {
    use super::*;

    #[test]
    fn parses_short_ascii() {
        // [( 'foo', (0, 100, 200) )]
        // List: '['  count=1  Tuple:'('  count=2  Str:'z' len=3 'foo'
        //   inner Tuple:'(' count=3  Int:'i' 0  Int:'i' 100  Int:'i' 200
        let mut buf = vec![];
        buf.push(b'[');
        buf.extend_from_slice(&1u32.to_le_bytes());
        buf.push(b'(');
        buf.extend_from_slice(&2u32.to_le_bytes());
        buf.push(b'z');
        buf.push(3);
        buf.extend_from_slice(b"foo");
        buf.push(b'(');
        buf.extend_from_slice(&3u32.to_le_bytes());
        buf.push(b'i');
        buf.extend_from_slice(&0i32.to_le_bytes());
        buf.push(b'i');
        buf.extend_from_slice(&100i32.to_le_bytes());
        buf.push(b'i');
        buf.extend_from_slice(&200i32.to_le_bytes());
        let toc = parse_pyz_toc(&buf).unwrap();
        assert_eq!(toc.len(), 1);
        assert_eq!(toc[0].key, "foo");
        assert!(!toc[0].is_pkg);
        assert_eq!(toc[0].pos, 100);
        assert_eq!(toc[0].length, 200);
    }

    /// Nested 1-element tuples cost five bytes per level, so a few hundred KB
    /// of hostile marshal data used to overflow the analysis stack — a
    // SIGSEGV no `catch_unwind` upstream can contain. The depth limit must
    // reject it as data, not crash on it.
    #[test]
    fn rejects_unbounded_nesting() {
        let mut buf = vec![b'('];
        buf.extend_from_slice(&1u32.to_le_bytes());
        for _ in 0..(MAX_NESTING_DEPTH + 8) {
            buf.push(b'(');
            buf.extend_from_slice(&1u32.to_le_bytes());
        }
        // Innermost value: a small ASCII string, then close nothing — the
        // reader errors on nesting depth long before the missing closers
        // would matter.
        buf.push(b'z');
        buf.push(0);
        assert!(matches!(
            parse_pyz_toc(&buf),
            Err(MarshalError::NestingTooDeep(d)) if d == MAX_NESTING_DEPTH
        ));
    }

    /// One-byte values each take far more memory than input.
    #[test]
    fn rejects_more_values_than_a_table_holds() {
        let count = u32::try_from(MAX_VALUES).unwrap();
        let mut buf = vec![b'['];
        buf.extend_from_slice(&count.to_le_bytes());
        buf.resize(buf.len() + MAX_VALUES, b'N');
        assert!(matches!(
            parse_pyz_toc(&buf),
            Err(MarshalError::TooManyValues)
        ));
    }

    /// Each flagged list holds two references to the one before it; copying
    /// referenced containers would double the tree per level.
    #[test]
    fn container_references_do_not_expand() {
        let levels = 64u32;
        let mut buf = vec![b'['];
        buf.extend_from_slice(&(levels + 1).to_le_bytes());
        buf.extend_from_slice(&[b'[' | FLAG_REF, 0, 0, 0, 0]);
        for level in 0..levels {
            buf.push(b'[' | FLAG_REF);
            buf.extend_from_slice(&2u32.to_le_bytes());
            for _ in 0..2 {
                buf.push(b'r');
                buf.extend_from_slice(&level.to_le_bytes());
            }
        }
        assert!(parse_pyz_toc(&buf).unwrap().is_empty());
    }

    /// Five-byte references to one long key may not copy it without bound.
    #[test]
    fn string_references_are_budgeted() {
        let entry = |buf: &mut Vec<u8>, key: &[u8]| {
            buf.push(b'(');
            buf.extend_from_slice(&2u32.to_le_bytes());
            buf.extend_from_slice(key);
            buf.push(b'(');
            buf.extend_from_slice(&3u32.to_le_bytes());
            for _ in 0..3 {
                buf.push(b'i');
                buf.extend_from_slice(&0i32.to_le_bytes());
            }
        };
        let count = 100u32;
        let mut buf = vec![b'['];
        buf.extend_from_slice(&count.to_le_bytes());
        let mut key = vec![b'u' | FLAG_REF];
        key.extend_from_slice(&1000u32.to_le_bytes());
        key.resize(key.len() + 1000, b'k');
        entry(&mut buf, &key);
        for _ in 1..count {
            entry(&mut buf, &[b'r', 0, 0, 0, 0]);
        }
        assert!(matches!(
            parse_pyz_toc(&buf),
            Err(MarshalError::ReferenceBudget)
        ));
        // A few references fit the budget and resolve to the key.
        buf[1..5].copy_from_slice(&2u32.to_le_bytes());
        let toc = parse_pyz_toc(&buf).unwrap();
        assert_eq!(toc.len(), 2);
        assert_eq!(toc[1].key, "k".repeat(1000));
    }
}
