//! The module a Donut shellcode loader carries.
//!
//! Donut (<https://github.com/TheWover/donut>) turns a PE, .NET assembly or
//! script into position-independent code: `call $+len`, an *instance* of
//! `len` bytes, then `pop ecx` and the loader. The instance starts with its
//! own length and the Chaskey key and counter that encrypt the rest of it,
//! so the module embedded at its end is recovered with no guessing: check
//! the call-over-instance layout, decrypt the instance header, confirm the
//! loader's own DLL list decrypted to text, then decrypt the module and
//! check it is the PE or script its header names.
//!
//! The layouts of Donut 0.9.3 and 1.0/1.1 (whose instances are identical)
//! are read; 0.9.2 and older use a different instance and are not. Modules
//! compressed with aPLib or LZNT1 are decompressed; Xpress is reported as
//! a failure. A module staged over HTTP or DNS is not in the file: its
//! server URL is returned instead.
//!
//! The work is one pass over the instance, which is at most
//! [`MAX_INSTANCE`] bytes; a file that is not a Donut loader is rejected by
//! a few byte comparisons at its start.

use crate::primitives::{u32_le, u64_le};

/// Largest instance (and largest module) accepted.
pub const MAX_INSTANCE: usize = 64 * 1024 * 1024;

const BLOCK: usize = 16;
/// Where the Chaskey key and counter sit in every instance layout.
const KEY_AT: usize = 4;
/// Where `entropy` sits: `3` means everything from `api_cnt` on is
/// encrypted, `1` and `2` leave the instance in the clear.
const ENTROPY_AT: usize = 564;
const ENTROPY_ENCRYPTED: u32 = 3;

/// One Donut release's instance layout: offsets into the instance.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Layout {
    version: &'static str,
    /// First encrypted field, `api_cnt`; the DLL list follows it.
    api_cnt: usize,
    /// `DONUT_INSTANCE_EMBED` (1), `_HTTP` (2) or `_DNS` (3); the server
    /// URL follows it.
    kind: usize,
    module: usize,
    /// `sizeof(DONUT_INSTANCE)`: the smallest instance there is.
    size: usize,
}

const LAYOUTS: [Layout; 2] = [
    Layout {
        // `oep` became a uint32_t in 1.0.
        version: "1.0",
        api_cnt: 572,
        kind: 2336,
        module: 3424,
        size: 4752,
    },
    Layout {
        version: "0.9.3",
        api_cnt: 576,
        kind: 1764,
        module: 2336,
        size: 3664,
    },
];

/// `DONUT_MODULE` offsets, the same in both layouts.
const MODULE_TYPE: usize = 0;
const MODULE_COMPRESS: usize = 8;
const MODULE_ZLEN: usize = 1312;
const MODULE_LEN: usize = 1316;
const MODULE_DATA: usize = 1320;
const NAME_LEN: usize = 256;
/// How far into the instance the module's length field is looked for.
const MODULE_SEARCH: usize = 16 * 1024;

/// What a Donut module is.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Kind {
    /// A .NET DLL, run through a named class and method.
    DotNetDll,
    /// A .NET EXE.
    DotNetExe,
    /// A native DLL.
    Dll,
    /// A native EXE.
    Exe,
    /// VBScript.
    VbScript,
    /// JScript.
    JScript,
}

impl Kind {
    fn from_raw(raw: u32) -> Option<Self> {
        Some(match raw {
            1 => Self::DotNetDll,
            2 => Self::DotNetExe,
            3 => Self::Dll,
            4 => Self::Exe,
            5 => Self::VbScript,
            6 => Self::JScript,
            _ => return None,
        })
    }

    /// The file extension the module conventionally has.
    #[must_use]
    pub const fn extension(self) -> &'static str {
        match self {
            Self::DotNetDll | Self::Dll => "dll",
            Self::DotNetExe | Self::Exe => "exe",
            Self::VbScript => "vbs",
            Self::JScript => "js",
        }
    }

    const fn is_script(self) -> bool {
        matches!(self, Self::VbScript | Self::JScript)
    }
}

/// How the module was compressed before encryption.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Compression {
    /// Stored.
    None,
    /// aPLib.
    Aplib,
    /// LZNT1 (`RtlCompressBuffer`).
    Lznt1,
}

impl Compression {
    /// The encoding-chain step after `donut`, if any.
    #[must_use]
    pub const fn name(self) -> Option<&'static str> {
        match self {
            Self::None => None,
            Self::Aplib => Some("aplib"),
            Self::Lznt1 => Some("lznt1"),
        }
    }
}

/// What a Donut loader's instance held.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Payload {
    /// The module, decrypted and decompressed.
    Module {
        /// What the module is.
        kind: Kind,
        /// How it was compressed.
        compression: Compression,
        /// The .NET class or DLL export Donut runs, when one is named.
        method: Option<String>,
        /// The module's bytes.
        data: Vec<u8>,
    },
    /// The module is fetched at run time from this HTTP or DNS server.
    Staged {
        /// The server URL, as Donut stores it.
        server: String,
    },
}

/// A Donut loader's instance, opened.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Loader {
    /// The Donut release whose layout the instance has: `1.0` or `0.9.3`.
    pub version: &'static str,
    /// Whether the instance was encrypted.
    pub encrypted: bool,
    /// What it held.
    pub payload: Payload,
}

/// Why a recognized Donut loader yielded nothing.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Error {
    /// The instance decrypted to no known layout.
    UnknownLayout,
    /// The module header is inconsistent or the module is truncated.
    BadModule,
    /// The module is compressed with an engine this crate does not read.
    UnsupportedCompression,
    /// The module did not decompress, or is not what its header says.
    BadPayload,
}

impl std::fmt::Display for Error {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(match self {
            Self::UnknownLayout => "Donut instance matches no known layout",
            Self::BadModule => "Donut module header is inconsistent or truncated",
            Self::UnsupportedCompression => "Donut module uses Xpress compression",
            Self::BadPayload => "Donut module is not the PE or script its header names",
        })
    }
}

impl std::error::Error for Error {}

/// The instance a Donut loader at the start of `data` jumps over: its bytes
/// (starting with the length field), or `None` when `data` does not start
/// `E8 <len> <len> … 59`.
fn instance(data: &[u8]) -> Option<&[u8]> {
    if data.first() != Some(&0xe8) {
        return None;
    }
    let len = usize::try_from(u32_le(data, 1)?).ok()?;
    if len < LAYOUTS[1].size || len > MAX_INSTANCE || u32_le(data, 5)? != u32::try_from(len).ok()? {
        return None;
    }
    let end = len.checked_add(5)?;
    // `pop ecx`, which takes the instance address the call pushed.
    if data.get(end) != Some(&0x59) {
        return None;
    }
    data.get(5..end)
}

/// Whether `data` starts with the call-over-instance layout of a Donut
/// loader. A handful of comparisons; use it to skip [`recover`].
#[must_use]
pub fn is_loader(data: &[u8]) -> bool {
    instance(data).is_some()
}

/// The module or staging server of the Donut loader at the start of
/// `data`. `Ok(None)` when `data` is not a Donut loader.
///
/// # Errors
///
/// When `data` has a Donut loader's layout but its instance or module does
/// not decode.
pub fn recover(data: &[u8]) -> Result<Option<Loader>, Error> {
    let Some(instance) = instance(data) else {
        return Ok(None);
    };
    let Some(entropy) = u32_le(instance, ENTROPY_AT) else {
        return Ok(None);
    };
    if !(1..=3).contains(&entropy) {
        return Ok(None);
    }
    let encrypted = entropy == ENTROPY_ENCRYPTED;
    let (layout, plain) = open(instance, encrypted).ok_or(Error::UnknownLayout)?;
    let payload = payload(&plain, layout)?;
    Ok(Some(Loader {
        version: layout.version,
        encrypted,
        payload,
    }))
}

/// The instance with its encrypted part decrypted, and the layout whose
/// DLL list it decrypted to.
fn open(instance: &[u8], encrypted: bool) -> Option<(Layout, Vec<u8>)> {
    let key: &[u8; 16] = instance.get(KEY_AT..)?.first_chunk()?;
    let counter: &[u8; 16] = instance.get(KEY_AT + 16..)?.first_chunk()?;
    let layout = LAYOUTS.into_iter().find(|layout| {
        if instance.len() < layout.size {
            return false;
        }
        // The DLL list fits in the first few blocks after `api_cnt`.
        let Some(head) = instance.get(layout.api_cnt..layout.api_cnt + 4 * BLOCK) else {
            return false;
        };
        let mut head = head.to_vec();
        if encrypted {
            chaskey_ctr(key, *counter, &mut head);
        }
        plausible_header(&head)
    })?;
    let mut plain = instance.to_vec();
    if encrypted {
        chaskey_ctr(key, *counter, plain.get_mut(layout.api_cnt..)?);
    }
    Some((layout, plain))
}

/// Whether `head` (the instance from `api_cnt` on) starts with a small API
/// count and a semicolon-separated DLL list such as
/// `ole32;oleaut32;wininet;mscoree;shell32`.
fn plausible_header(head: &[u8]) -> bool {
    let Some(count) = u32_le(head, 0) else {
        return false;
    };
    let Some(names) = head.get(4..) else {
        return false;
    };
    let Some(end) = names.iter().position(|&b| b == 0) else {
        return false;
    };
    let names = names.get(..end).unwrap_or_default();
    (1..=64).contains(&count)
        && names.len() >= 5
        && names.contains(&b';')
        && names
            .iter()
            .all(|&b| b.is_ascii_alphanumeric() || matches!(b, b';' | b'_' | b'.' | b'-'))
}

/// A NUL-terminated name field of at most [`NAME_LEN`] bytes.
fn name(plain: &[u8], at: usize) -> Option<String> {
    let field = plain.get(at..at.checked_add(NAME_LEN)?)?;
    let end = field.iter().position(|&b| b == 0)?;
    let text = std::str::from_utf8(field.get(..end)?).ok()?;
    (!text.is_empty()).then(|| text.to_owned())
}

/// The embedded module: the `DONUT_MODULE` that ends the instance, whose
/// `mod_len` field sits just before it. Releases between the two layouts
/// moved fields around, so it is found by that relation, not an offset.
fn embedded_module(plain: &[u8], layout: Layout) -> Option<&[u8]> {
    let tail = LAYOUTS[0].size - LAYOUTS[0].module;
    let first = layout.api_cnt.next_multiple_of(8);
    let last = plain.len().checked_sub(tail)?.min(MODULE_SEARCH);
    (first..last).step_by(8).find_map(|at| {
        let len = usize::try_from(u64_le(plain, at)?).ok()?;
        let module = at.checked_add(8)?;
        (module.checked_add(len)?.checked_add(tail)? == plain.len())
            .then(|| plain.get(module..module + len))
            .flatten()
    })
}

fn payload(plain: &[u8], layout: Layout) -> Result<Payload, Error> {
    let Some(module) = embedded_module(plain, layout) else {
        if let Some(2 | 3) = u32_le(plain, layout.kind) {
            let server = name(plain, layout.kind + 4).ok_or(Error::BadModule)?;
            return Ok(Payload::Staged { server });
        }
        return Err(Error::BadModule);
    };
    let raw_kind = u32_le(module, MODULE_TYPE).ok_or(Error::BadModule)?;
    let kind = Kind::from_raw(raw_kind).ok_or(Error::BadModule)?;
    let compression = match u32_le(module, MODULE_COMPRESS) {
        Some(1) => Compression::None,
        Some(2) => Compression::Aplib,
        Some(3) => Compression::Lznt1,
        Some(4 | 5) => return Err(Error::UnsupportedCompression),
        _ => return Err(Error::BadModule),
    };
    let field = |at| {
        u32_le(module, at)
            .and_then(|v| usize::try_from(v).ok())
            .ok_or(Error::BadModule)
    };
    let (mut zlen, len) = (field(MODULE_ZLEN)?, field(MODULE_LEN)?);
    if len == 0 || len > MAX_INSTANCE {
        return Err(Error::BadModule);
    }
    // The generator leaves `zlen` zero for a stored module.
    if compression == Compression::None && zlen == 0 {
        zlen = len;
    }
    let stored = module
        .get(MODULE_DATA..MODULE_DATA.checked_add(zlen).ok_or(Error::BadModule)?)
        .ok_or(Error::BadModule)?;
    let data = match compression {
        Compression::None if zlen == len => stored.to_vec(),
        Compression::None => return Err(Error::BadModule),
        Compression::Aplib => aplib(stored, len).ok_or(Error::BadPayload)?,
        Compression::Lznt1 => lznt1(stored, len).ok_or(Error::BadPayload)?,
    };
    if !is_module(kind, &data) {
        return Err(Error::BadPayload);
    }
    // The .NET class names the entry for a DLL; an unmanaged DLL names
    // its export in `method`.
    let method = match kind {
        Kind::DotNetDll => {
            let class = name(module, 524);
            let method = name(module, 780);
            match (class, method) {
                (Some(class), Some(method)) => Some(format!("{class}.{method}")),
                (class, method) => class.or(method),
            }
        }
        _ => name(module, 780),
    };
    Ok(Payload::Module {
        kind,
        compression,
        method,
        data,
    })
}

/// Whether `data` is what a module of `kind` must be: a PE image with a
/// valid `e_lfanew`, or text.
fn is_module(kind: Kind, data: &[u8]) -> bool {
    if kind.is_script() {
        let sample = data.get(..data.len().min(4096)).unwrap_or_default();
        return !sample.is_empty()
            && sample
                .iter()
                .all(|&b| b >= 0x20 || matches!(b, b'\t' | b'\n' | b'\r'))
            || sample.starts_with(&[0xff, 0xfe])
            || sample.starts_with(&[0xef, 0xbb, 0xbf]);
    }
    let Some(lfanew) = u32_le(data, 0x3c).and_then(|v| usize::try_from(v).ok()) else {
        return false;
    };
    data.starts_with(b"MZ") && data.get(lfanew..lfanew.saturating_add(4)) == Some(b"PE\0\0")
}

/// The Chaskey block permutation keyed with `key`, as Donut uses it.
fn chaskey(key: &[u32; 4], block: &mut [u32; 4]) {
    for (w, k) in block.iter_mut().zip(key) {
        *w ^= k;
    }
    let [mut a, mut b, mut c, mut d] = *block;
    for _ in 0..16 {
        a = a.wrapping_add(b);
        b = b.rotate_right(27) ^ a;
        c = c.wrapping_add(d);
        d = d.rotate_right(24) ^ c;
        c = c.wrapping_add(b);
        a = a.rotate_right(16).wrapping_add(d);
        d = d.rotate_right(19) ^ a;
        b = b.rotate_right(25) ^ c;
        c = c.rotate_right(16);
    }
    *block = [a, b, c, d];
    for (w, k) in block.iter_mut().zip(key) {
        *w ^= k;
    }
}

fn words(bytes: &[u8; 16]) -> [u32; 4] {
    let mut out = [0; 4];
    for (word, chunk) in out.iter_mut().zip(bytes.as_chunks::<4>().0) {
        *word = u32::from_le_bytes(*chunk);
    }
    out
}

/// Donut's CTR mode: XOR `data` with Chaskey(counter), incrementing the
/// counter as a 128-bit big-endian number. Encrypts and decrypts.
fn chaskey_ctr(key: &[u8; 16], mut counter: [u8; 16], data: &mut [u8]) {
    let key = words(key);
    for chunk in data.chunks_mut(BLOCK) {
        let mut block = words(&counter);
        chaskey(&key, &mut block);
        let stream = block.map(u32::to_le_bytes);
        for (byte, k) in chunk.iter_mut().zip(stream.as_flattened()) {
            *byte ^= k;
        }
        for byte in counter.iter_mut().rev() {
            *byte = byte.wrapping_add(1);
            if *byte != 0 {
                break;
            }
        }
    }
}

/// Copy `len` bytes from `distance` back in `out`; `None` if `distance`
/// reaches before the start or `out` would pass `limit`.
fn copy_match(out: &mut Vec<u8>, distance: usize, len: usize, limit: usize) -> Option<()> {
    let start = out.len().checked_sub(distance)?;
    if distance == 0 || out.len().checked_add(len)? > limit {
        return None;
    }
    for i in 0..len {
        let byte = *out.get(start + i)?;
        out.push(byte);
    }
    Some(())
}

/// aPLib-depack `src` into exactly `len` bytes.
fn aplib(src: &[u8], len: usize) -> Option<Vec<u8>> {
    struct Bits<'a> {
        src: &'a [u8],
        at: usize,
        tag: u8,
        left: u8,
    }
    impl Bits<'_> {
        fn byte(&mut self) -> Option<u8> {
            let byte = *self.src.get(self.at)?;
            self.at += 1;
            Some(byte)
        }
        fn bit(&mut self) -> Option<usize> {
            if self.left == 0 {
                self.tag = self.byte()?;
                self.left = 8;
            }
            self.left -= 1;
            let bit = self.tag >> 7;
            self.tag <<= 1;
            Some(usize::from(bit))
        }
        fn gamma(&mut self) -> Option<usize> {
            let mut value = 1usize;
            loop {
                value = value.checked_mul(2)?.checked_add(self.bit()?)?;
                if self.bit()? == 0 {
                    return Some(value);
                }
            }
        }
    }
    let mut bits = Bits {
        src,
        at: 0,
        tag: 0,
        left: 0,
    };
    // The header's length is untrusted: reserve what the input can plausibly
    // expand to and let the vector grow past that.
    let mut out = Vec::with_capacity(len.min(src.len().saturating_mul(8)));
    out.push(bits.byte()?);
    let (mut last, mut after_match) = (0usize, false);
    while out.len() < len {
        // The tag prefix: 0 literal, 10 gamma match, 110 short match,
        // 111 four-bit offset.
        let mut ones = 0;
        while ones < 3 && bits.bit()? == 1 {
            ones += 1;
        }
        match ones {
            0 => {
                out.push(bits.byte()?);
                after_match = false;
            }
            1 => {
                let code = bits.gamma()?;
                let (distance, count) = if !after_match && code == 2 {
                    (last, bits.gamma()?)
                } else {
                    let high = code.checked_sub(if after_match { 2 } else { 3 })?;
                    let offset = high.checked_mul(256)? + usize::from(bits.byte()?);
                    let mut count = bits.gamma()?;
                    if offset >= 32000 {
                        count = count.saturating_add(1);
                    }
                    if offset >= 1280 {
                        count = count.saturating_add(1);
                    }
                    if offset < 128 {
                        count = count.saturating_add(2);
                    }
                    (offset, count)
                };
                copy_match(&mut out, distance, count, len)?;
                last = distance;
                after_match = true;
            }
            2 => {
                let byte = usize::from(bits.byte()?);
                let offset = byte >> 1;
                if offset == 0 {
                    break;
                }
                copy_match(&mut out, offset, 2 + (byte & 1), len)?;
                last = offset;
                after_match = true;
            }
            _ => {
                let mut offset = 0;
                for _ in 0..4 {
                    offset = offset * 2 + bits.bit()?;
                }
                if offset == 0 {
                    out.push(0);
                } else {
                    copy_match(&mut out, offset, 1, len)?;
                }
                after_match = false;
            }
        }
    }
    (out.len() == len).then_some(out)
}

/// LZNT1-decompress `src` into exactly `len` bytes.
fn lznt1(src: &[u8], len: usize) -> Option<Vec<u8>> {
    let mut out = Vec::with_capacity(len.min(src.len().saturating_mul(8)));
    let mut at = 0;
    while out.len() < len {
        let Some(header) = crate::primitives::u16_le(src, at) else {
            break;
        };
        if header == 0 {
            break;
        }
        let size = usize::from(header & 0x0fff) + 1;
        let chunk = src.get(at + 2..at + 2 + size)?;
        at += 2 + size;
        if header & 0x8000 == 0 {
            if out.len() + chunk.len() > len {
                return None;
            }
            out.extend_from_slice(chunk);
            continue;
        }
        let start = out.len();
        let mut i = 0;
        while i < chunk.len() {
            let flags = *chunk.get(i)?;
            i += 1;
            for bit in 0..8 {
                if i >= chunk.len() {
                    break;
                }
                if flags >> bit & 1 == 0 {
                    if out.len() >= len {
                        return None;
                    }
                    out.push(*chunk.get(i)?);
                    i += 1;
                    continue;
                }
                let token = usize::from(crate::primitives::u16_le(chunk, i)?);
                i += 2;
                let mut position = out.len().checked_sub(start)?.checked_sub(1)?;
                if position >= 4096 {
                    return None;
                }
                let (mut length_mask, mut shift) = (0x0fffusize, 12u32);
                while position >= 0x10 {
                    length_mask >>= 1;
                    shift -= 1;
                    position >>= 1;
                }
                let count = (token & length_mask) + 3;
                let distance = (token >> shift) + 1;
                if distance > out.len() - start {
                    return None;
                }
                copy_match(&mut out, distance, count, len)?;
            }
        }
    }
    (out.len() == len).then_some(out)
}

#[cfg(test)]
#[path = "donut_test.rs"]
mod tests;
