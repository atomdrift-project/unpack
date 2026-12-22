//! Members of a Nuitka onefile payload, streamed to writers the caller opens.
//!
//! Three layouts are read. In the first two, one Zstandard frame follows a
//! three-byte marker and holds each member's record before its bytes; an
//! empty name ends the list:
//!
//! - Windows: NUL-terminated UTF-16LE name, `u64` little-endian size, bytes.
//! - Cached POSIX (Mach-O hosts): NUL-terminated UTF-8 name, a flags byte,
//!   `u64` size, CRC-32, bytes. Links are rejected rather than created.
//!
//! The third, from Nuitka 4, has no marker outside debug builds. Two `u64`
//! sizes lead an uncompressed table of contents and the Zstandard body that
//! holds only the members' bytes, end to end. A table entry is `u32` flags, a
//! CRC-32 when the program caches its files, a `u64` size, and the name (then
//! a link's target), UTF-16LE on Windows and UTF-8 elsewhere.
//!
//! Anything else is an error: a failed extraction must not pass for complete
//! coverage. Names are validated before the caller sees them, and output
//! is bounded per member and in total, even when the frame omits its size.

use std::collections::HashSet;
use std::io::{self, Read};
use std::path::{Path, PathBuf};

use crate::primitives::output_cap;

/// Most bytes all members may hold.
const MAX_TOTAL: usize = 1024 * 1024 * 1024;
/// Most bytes one member may hold; a larger member fails extraction.
pub const MAX_MEMBER: u64 = 512 * 1024 * 1024;
/// Most members read.
const MAX_MEMBERS: usize = 4096;
/// Longest member name, in units.
const MAX_NAME: usize = 4096;
/// Largest table of contents, in bytes: `MAX_MEMBERS` long names.
const MAX_TOC: usize = 16 * 1024 * 1024;
/// The two sizes before a table of contents.
const TOC_HEADER: usize = 16;

/// Table entry flags: an executable file, a link, the last entry.
const FLAG_EXECUTABLE: u32 = 1;
const FLAG_LINK: u32 = 2;
const FLAG_LAST: u32 = 4;

const ZSTD_MAGIC: &[u8] = b"\x28\xb5\x2f\xfd";

/// A relative path for member `name` that cannot leave the output
/// directory: no root, drive, empty, `.` or `..` component.
fn member_path(name: &str) -> io::Result<PathBuf> {
    let name = name.replace('\\', "/");
    if name.starts_with('/')
        || name.contains(':')
        || name
            .split('/')
            .any(|part| part.is_empty() || part == "." || part == "..")
    {
        return Err(io::Error::other("unsafe Nuitka member name"));
    }
    Ok(PathBuf::from(name))
}

fn utf16_name(reader: &mut impl Read) -> io::Result<String> {
    let mut units = Vec::new();
    for _ in 0..MAX_NAME {
        let mut pair = [0u8; 2];
        reader.read_exact(&mut pair)?;
        let unit = u16::from_le_bytes(pair);
        if unit == 0 {
            return String::from_utf16(&units)
                .map_err(|err| io::Error::new(io::ErrorKind::InvalidData, err));
        }
        units.push(unit);
    }
    Err(io::Error::other("Nuitka member name too long"))
}

fn utf8_name(reader: &mut impl Read) -> io::Result<String> {
    let mut name = Vec::new();
    loop {
        let mut byte = [0u8; 1];
        reader.read_exact(&mut byte)?;
        if byte == [0] {
            break;
        }
        if name.len() >= MAX_NAME {
            return Err(io::Error::other("Nuitka member name too long"));
        }
        name.extend_from_slice(&byte);
    }
    String::from_utf8(name).map_err(|err| io::Error::new(io::ErrorKind::InvalidData, err))
}

fn u64_le(reader: &mut impl Read) -> io::Result<u64> {
    let mut bytes = [0u8; 8];
    reader.read_exact(&mut bytes)?;
    Ok(u64::from_le_bytes(bytes))
}

fn u32_le(reader: &mut impl Read) -> io::Result<u32> {
    let mut bytes = [0u8; 4];
    reader.read_exact(&mut bytes)?;
    Ok(u32::from_le_bytes(bytes))
}

/// The table of contents and compressed body of a payload whose two sizes
/// start at `at`, when both fit and the body is a Zstandard frame.
fn split_toc(data: &[u8], at: usize) -> Option<(&[u8], &[u8])> {
    let (mut header, rest) = data.get(at..)?.split_at_checked(TOC_HEADER)?;
    let toc_size = usize::try_from(u64_le(&mut header).ok()?).ok()?;
    if toc_size > MAX_TOC {
        return None;
    }
    let (toc, body) = rest.split_at_checked(toc_size)?;
    if !body.starts_with(ZSTD_MAGIC) {
        return None;
    }
    let body_size = usize::try_from(u64_le(&mut header).ok()?).ok()?;
    Some((toc, body.get(..body_size)?))
}

/// A file in a table of contents.
struct Entry {
    name: String,
    size: u64,
    crc: Option<u32>,
}

/// The files `toc` lists, which must be exactly its entries: the last one is
/// flagged and ends the table. Links are left out, since they hold no bytes
/// and what they point at is listed itself.
fn toc_entries(mut toc: &[u8], posix: bool, checksums: bool) -> io::Result<Vec<Entry>> {
    let read_name = |toc: &mut &[u8]| {
        let name = if posix {
            utf8_name(toc)?
        } else {
            utf16_name(toc)?
        };
        if name.is_empty() {
            return Err(io::Error::other("unnamed Nuitka table entry"));
        }
        Ok(name)
    };
    let mut entries = Vec::new();
    loop {
        let flags = u32_le(&mut toc)?;
        if flags & !(FLAG_EXECUTABLE | FLAG_LINK | FLAG_LAST) != 0 {
            return Err(io::Error::other("unsupported Nuitka member flags"));
        }
        // A stored zero means the file has no checksum.
        let crc = if checksums {
            Some(u32_le(&mut toc)?).filter(|&crc| crc != 0)
        } else {
            None
        };
        let size = u64_le(&mut toc)?;
        let name = read_name(&mut toc)?;
        if flags & FLAG_LINK == 0 {
            entries.push(Entry { name, size, crc });
        } else {
            read_name(&mut toc)?;
            if size != 0 {
                return Err(io::Error::other("Nuitka link with contents"));
            }
        }
        if entries.len() > MAX_MEMBERS {
            return Err(io::Error::other("Nuitka member count limit"));
        }
        if flags & FLAG_LAST != 0 {
            if toc.is_empty() {
                return Ok(entries);
            }
            return Err(io::Error::other("bytes after the last Nuitka table entry"));
        }
    }
}

/// One member's bytes as the visitor reads them, with their CRC-32.
struct Member<R> {
    inner: io::Take<R>,
    crc: crc32fast::Hasher,
}

impl<R: Read> Read for Member<R> {
    fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
        let read = self.inner.read(buf)?;
        self.crc.update(buf.get(..read).unwrap_or_default());
        Ok(read)
    }
}

/// Hands members to the caller, holding every layout to the same limits.
struct Visitor<F> {
    visit: F,
    names: HashSet<String>,
    total: u64,
    /// Most bytes all members may hold.
    limit: u64,
}

impl<F: FnMut(&Path, &mut dyn Read) -> io::Result<()>> Visitor<F> {
    fn new(visit: F, limit: u64) -> Self {
        Self {
            visit,
            names: HashSet::new(),
            total: 0,
            limit,
        }
    }

    /// Visit the member `name`, the next `size` bytes of `reader`.
    fn member(
        &mut self,
        reader: &mut impl Read,
        name: &str,
        size: u64,
        crc: Option<u32>,
    ) -> io::Result<()> {
        let relative = member_path(name)?;
        if !self.names.insert(relative.to_string_lossy().to_lowercase()) {
            return Err(io::Error::other("duplicate Nuitka member"));
        }
        self.total = self
            .total
            .checked_add(size)
            .ok_or_else(|| io::Error::other("Nuitka member size overflow"))?;
        if size > MAX_MEMBER || self.total > self.limit {
            return Err(io::Error::other("Nuitka extraction byte limit"));
        }
        let mut member = Member {
            inner: reader.take(size),
            crc: crc32fast::Hasher::new(),
        };
        (self.visit)(&relative, &mut member)?;
        io::copy(&mut member, &mut io::sink())?;
        if member.inner.limit() != 0 {
            return Err(io::Error::other("truncated Nuitka member"));
        }
        let actual = member.crc.finalize();
        // Nuitka stores a zero CRC as one.
        if crc.is_some_and(|expected| expected != actual.max(1)) {
            return Err(io::Error::other("Nuitka member CRC mismatch"));
        }
        Ok(())
    }
}

/// The marker a Nuitka payload's Zstandard frame follows, before Nuitka 4.
pub const PAYLOAD_MARKER: &[u8] = b"KAY\x28\xb5\x2f\xfd";

/// Where the Nuitka payload of `data` starts: the first [`PAYLOAD_MARKER`],
/// else the first table of contents, in a file that carries Nuitka's one-file
/// runtime. A caller that knows which of them lie inside embedded images
/// (filefacts does) should pass its own offset to [`extract`] instead.
#[must_use]
pub fn payload_offset(data: &[u8]) -> Option<usize> {
    memchr::memmem::find(data, b"NUITKA_ONEFILE_")?;
    memchr::memmem::find(data, PAYLOAD_MARKER)
        .or_else(|| (0..data.len()).find(|&at| split_toc(data, at).is_some()))
}

/// Stream the members of the Nuitka payload that starts `offset` bytes into
/// `data` (a Nuitka host executable), at its marker or its table-of-contents
/// sizes, handing each to `visit(relative path, bytes)`. Returns how many
/// members were visited. Whatever the visitor leaves unread is skipped.
///
/// After a marker, the cached POSIX layout is read when `data` is a Mach-O
/// image, the Windows one otherwise.
///
/// # Errors
///
/// Any malformed, truncated, unsafe, duplicate or oversized record, a
/// failed CRC, a stream with no members, bytes after the last one, and
/// whatever `visit` returns. Members already visited stay visited.
pub fn extract(
    data: &[u8],
    offset: usize,
    visit: impl FnMut(&Path, &mut dyn Read) -> io::Result<()>,
) -> io::Result<usize> {
    let limit = output_cap(data.len(), MAX_TOTAL) as u64;
    let mut visitor = Visitor::new(visit, limit);
    let count = match split_toc(data, offset) {
        Some((toc, body)) => extract_toc(toc, body, !data.starts_with(b"MZ"), &mut visitor)?,
        None => extract_records(data, offset, &mut visitor)?,
    };
    tracing::debug!(
        members = count,
        bytes = visitor.total,
        "extracted Nuitka payload"
    );
    Ok(count)
}

fn extract_toc(
    toc: &[u8],
    body: &[u8],
    posix: bool,
    visitor: &mut Visitor<impl FnMut(&Path, &mut dyn Read) -> io::Result<()>>,
) -> io::Result<usize> {
    // Nothing states whether entries carry checksums, but a table read the
    // wrong way has an empty first name or does not end where it should.
    let entries = toc_entries(toc, posix, false).or_else(|_| toc_entries(toc, posix, true))?;
    if entries.is_empty() {
        return Err(io::Error::other("Nuitka table without files"));
    }
    let mut body = zstd::stream::read::Decoder::new(body)?;
    for entry in &entries {
        visitor.member(&mut body, &entry.name, entry.size, entry.crc)?;
    }
    if body.read(&mut [0u8; 1])? != 0 {
        return Err(io::Error::other("bytes after the last Nuitka member"));
    }
    Ok(entries.len())
}

fn extract_records(
    data: &[u8],
    offset: usize,
    visitor: &mut Visitor<impl FnMut(&Path, &mut dyn Read) -> io::Result<()>>,
) -> io::Result<usize> {
    let frame = offset
        .checked_add(3)
        .and_then(|start| data.get(start..))
        .ok_or_else(|| io::Error::other("invalid Nuitka frame offset"))?;
    let posix = matches!(
        data.first_chunk::<4>(),
        Some([0xcf | 0xce, 0xfa, 0xed, 0xfe])
    );
    let decoder = zstd::stream::read::Decoder::new(frame)?.single_frame();
    // Names are read a unit at a time; buffering the decoder's output keeps
    // that from costing one decompression call per byte.
    let mut reader = io::BufReader::new(decoder.take(MAX_TOTAL as u64 + 1));
    for count in 0..MAX_MEMBERS {
        let name = if posix {
            utf8_name(&mut reader)?
        } else {
            utf16_name(&mut reader)?
        };
        if name.is_empty() {
            let mut trailing = [0u8; 1];
            if count == 0 || reader.read(&mut trailing)? != 0 {
                return Err(io::Error::other("invalid Nuitka record terminator"));
            }
            return Ok(count);
        }
        if posix {
            let mut flags = [0u8; 1];
            reader.read_exact(&mut flags)?;
            if flags[0] & !1 != 0 {
                return Err(io::Error::other("unsupported Nuitka member flags"));
            }
        }
        let size = u64_le(&mut reader)?;
        let crc = if posix {
            Some(u32_le(&mut reader)?)
        } else {
            None
        };
        visitor.member(&mut reader, &name, size, crc)?;
    }
    Err(io::Error::other("Nuitka member count limit"))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn utf16(name: &str) -> Vec<u8> {
        name.encode_utf16()
            .chain([0])
            .flat_map(u16::to_le_bytes)
            .collect()
    }

    fn payload(records: &[u8]) -> Vec<u8> {
        let mut data = b"MZ host....KA\x19".to_vec();
        data.extend(zstd::encode_all(records, 1).unwrap());
        data
    }

    fn collect(data: &[u8], offset: usize) -> io::Result<Vec<(PathBuf, Vec<u8>)>> {
        let mut out = Vec::new();
        extract(data, offset, |path, member| {
            let mut bytes = Vec::new();
            member.read_to_end(&mut bytes)?;
            out.push((path.to_path_buf(), bytes));
            Ok(())
        })?;
        Ok(out)
    }

    #[test]
    fn windows_records_reach_the_visitor() {
        let mut records = utf16("lib/app.py");
        records.extend(5u64.to_le_bytes());
        records.extend(b"print");
        records.extend(utf16(""));
        let data = payload(&records);
        let members = collect(&data, 11).unwrap();
        assert_eq!(members, [(PathBuf::from("lib/app.py"), b"print".to_vec())]);
        // A visitor that reads nothing still leaves the stream aligned.
        assert_eq!(extract(&data, 11, |_, _| Ok(())).unwrap(), 1);
    }

    #[test]
    fn unsafe_duplicate_and_trailing_records_are_rejected() {
        for name in ["../escape", "/abs", "c:/x", "a//b"] {
            let mut records = utf16(name);
            records.extend(1u64.to_le_bytes());
            records.push(b'x');
            records.extend(utf16(""));
            assert!(collect(&payload(&records), 11).is_err(), "{name}");
        }
        let mut records = Vec::new();
        for _ in 0..2 {
            records.extend(utf16("same"));
            records.extend(1u64.to_le_bytes());
            records.push(b'x');
        }
        records.extend(utf16(""));
        assert!(collect(&payload(&records), 11).is_err(), "duplicate");
        assert!(collect(&payload(&utf16("")), 11).is_err(), "no members");
        assert!(collect(b"short", 11).is_err(), "offset past the end");
    }

    /// A Nuitka 4 payload: `(flags, name, link target, bytes)` per entry.
    fn toc_payload(
        host: &[u8],
        checksums: bool,
        entries: &[(u32, &str, Option<&str>, &[u8])],
    ) -> Vec<u8> {
        let encode = |name: &str| {
            if host.starts_with(b"MZ") {
                utf16(name)
            } else {
                [name.as_bytes(), b"\0"].concat()
            }
        };
        let (mut toc, mut body) = (Vec::new(), Vec::new());
        for &(flags, name, link, bytes) in entries {
            toc.extend(flags.to_le_bytes());
            if checksums {
                toc.extend(crc32fast::hash(bytes).to_le_bytes());
            }
            toc.extend((bytes.len() as u64).to_le_bytes());
            toc.extend(encode(name));
            toc.extend(link.map(encode).unwrap_or_default());
            body.extend(bytes);
        }
        let body = zstd::encode_all(&body[..], 1).unwrap();
        let mut data = [host, b" NUITKA_ONEFILE_PARENT\0"].concat();
        data.extend((toc.len() as u64).to_le_bytes());
        data.extend((body.len() as u64).to_le_bytes());
        data.extend(toc);
        data.extend(body);
        data.extend(b"host sections after the payload");
        data
    }

    fn collect_toc(data: &[u8]) -> io::Result<Vec<(PathBuf, Vec<u8>)>> {
        collect(data, payload_offset(data).expect("table of contents"))
    }

    #[test]
    fn table_of_contents_members_reach_the_visitor() {
        for (host, checksums) in [
            (&b"MZ"[..], false),
            (b"MZ", true),
            (b"\x7fELF", false),
            (b"\x7fELF", true),
        ] {
            let data = toc_payload(
                host,
                checksums,
                &[
                    (1, "app.dll", None, b"MZ program"),
                    (0, "empty", None, b""),
                    (4, "lib/caf\u{e9}.pyd", None, b"MZ library"),
                ],
            );
            let members = collect_toc(&data).unwrap();
            assert_eq!(
                members,
                [
                    (PathBuf::from("app.dll"), b"MZ program".to_vec()),
                    (PathBuf::from("empty"), Vec::new()),
                    (PathBuf::from("lib/caf\u{e9}.pyd"), b"MZ library".to_vec()),
                ],
                "checksums: {checksums}"
            );
            let at = payload_offset(&data).unwrap();
            assert_eq!(extract(&data, at, |_, _| Ok(())).unwrap(), 3);
        }
    }

    #[test]
    fn table_of_contents_links_are_not_members() {
        let data = toc_payload(
            b"\x7fELF",
            false,
            &[
                (1, "main.bin", None, b"\x7fELF"),
                (6, "libz.so", Some("/etc/passwd"), b""),
            ],
        );
        let members = collect_toc(&data).unwrap();
        assert_eq!(members, [(PathBuf::from("main.bin"), b"\x7fELF".to_vec())]);
    }

    #[test]
    fn malformed_tables_of_contents_are_rejected() {
        let reject = |why: &str, entries: &[(u32, &str, Option<&str>, &[u8])]| {
            assert!(
                collect_toc(&toc_payload(b"MZ", false, entries)).is_err(),
                "{why}"
            );
        };
        reject("no last entry", &[(0, "a", None, b"x")]);
        reject(
            "entry after the last",
            &[(4, "a", None, b"x"), (4, "b", None, b"y")],
        );
        reject("unknown flag", &[(12, "a", None, b"x")]);
        reject("unsafe name", &[(4, "..\\a", None, b"x")]);
        reject("duplicate", &[(0, "a", None, b"x"), (4, "A", None, b"y")]);
        reject("only a link", &[(6, "a", Some("b"), b"")]);

        let good = toc_payload(b"MZ", true, &[(4, "a", None, b"contents")]);
        let at = payload_offset(&good).unwrap();
        let mut bad_crc = good.clone();
        bad_crc[at + TOC_HEADER + 4] ^= 1;
        assert!(collect(&bad_crc, at).is_err(), "checksum");
        let size = at + TOC_HEADER + 8;
        for declared in [7u64, 9, MAX_MEMBER + 1] {
            let mut resized = good.clone();
            resized[size..size + 8].copy_from_slice(&declared.to_le_bytes());
            assert!(collect(&resized, at).is_err(), "size {declared}");
        }
    }

    #[test]
    fn a_table_of_contents_needs_the_runtime_and_a_bounded_body() {
        let data = toc_payload(b"MZ", false, &[(4, "a", None, b"contents")]);
        let at = payload_offset(&data).unwrap();
        assert_eq!(payload_offset(&data[at..]), None, "no runtime");
        let body_end = data.len() - b"host sections after the payload".len();
        assert_eq!(payload_offset(&data[..body_end]), Some(at));
        assert_eq!(payload_offset(&data[..body_end - 1]), None, "cut short");
    }

    /// sirius V.1.0.8, a stealer posing as a crackme (c8353306...), after
    /// `upx -d`: written by Nuitka 4, which leaves no payload marker.
    #[test]
    fn sirius_onefile_members_are_recovered() {
        let Some(data) = crate::test_corpus::sample("pe/sirius_nuitka4_onefile.exe.zst") else {
            return;
        };
        let names: Vec<_> = collect_toc(&data)
            .unwrap()
            .into_iter()
            .map(|(path, _)| path.to_string_lossy().into_owned())
            .collect();
        assert_eq!(
            names,
            [
                "_ispponkvptj.dll",
                "_bz2.pyd",
                "_ctypes.pyd",
                "_lzma.pyd",
                "libffi-8.dll",
                "python312.dll",
                "vcruntime140.dll"
            ]
        );
    }
}
