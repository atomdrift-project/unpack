//! Pure-Rust extractor for PyInstaller-bundled Windows/Linux executables.
//!
//! PyInstaller appends a "CArchive" overlay to the host executable. The overlay
//! ends with an `MEI\x0c\x0b\x0a\x0b\x0e` cookie that points back to a table of
//! contents (TOC); each TOC entry describes a packaged file (Python source,
//! compiled module, native library, data resource, or a nested PYZ archive).
//!
//! [`extract_to_memory`] decodes every entry (CArchive top-level + nested
//! PYZ contents) into an in-memory [`Vec`] of [`MemoryEntry`], for a caller
//! that feeds each entry straight to an analyzer.
//!
//! Reference: <https://github.com/extremecoders-re/pyinstxtractor>

use crate::primitives::output_cap;
use std::io;

use flate2::read::ZlibDecoder;

mod marshal;

/// PyInstaller cookie magic.
const MAGIC: &[u8; 8] = b"MEI\x0c\x0b\x0a\x0b\x0e";

/// Cookie size for PyInstaller 2.0 (no `pylibname` field).
const COOKIE_V20: usize = 24;

/// Cookie size for PyInstaller 2.1+ (adds 64-byte `pylibname`).
const COOKIE_V21: usize = 24 + 64;

/// PYZ archive magic.
const PYZ_MAGIC: &[u8; 4] = b"PYZ\0";

/// Errors returned by [`extract_to_memory`].
#[derive(Debug)]
pub enum Error {
    /// The byte slice does not contain a PyInstaller cookie.
    NotPyInstaller,
    /// The cookie was located but the surrounding archive is structurally invalid.
    Malformed(&'static str),
    /// A stream failed to decode.
    Io(io::Error),
}

impl std::fmt::Display for Error {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::NotPyInstaller => f.write_str("not a PyInstaller archive (cookie not found)"),
            Self::Malformed(reason) => write!(f, "malformed PyInstaller archive: {reason}"),
            Self::Io(err) => write!(f, "io error: {err}"),
        }
    }
}

impl std::error::Error for Error {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            Self::Io(err) => Some(err),
            Self::NotPyInstaller | Self::Malformed(_) => None,
        }
    }
}

impl From<io::Error> for Error {
    fn from(err: io::Error) -> Self {
        Self::Io(err)
    }
}

/// Coarse classification of a PyInstaller TOC entry.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum EntryKind {
    /// Python source script entry-point (CArchive type `s`).
    PySource,
    /// Pre-compiled Python module or package (CArchive type `m`/`M`).
    PyModule,
    /// File extracted from a nested PYZ archive (always a `.pyc`).
    PyzMember,
    /// Splash screen resource (CArchive type `x`).
    Splash,
    /// Native shared library, data resource, or anything else.
    Binary,
}

/// Build provenance recovered from the PyInstaller cookie + TOC.
///
/// Populated by [`extract_to_memory`] and exposed through
/// [`MemoryStats::provenance`]. All fields are best-effort — fields default
/// to empty when the source archive lacks them.
#[derive(Debug, Default, Clone)]
pub struct Provenance {
    /// Embedded Python interpreter version, `(major, minor)`.
    pub python_version: Option<(u8, u8)>,
    /// Filename of the bundled Python shared library, e.g. `python311.dll`
    /// or `libpython3.11.so.1.0`.
    pub python_lib: Option<String>,
    /// `"2.0"` (pre-2014 cookie) or `"2.1+"` (2014+).
    pub cookie_version: &'static str,
    /// Names of `s`-type Python entry-point scripts.
    pub entry_points: Vec<String>,
    /// `o`-type bootloader runtime options (e.g. `pyi-hide-console`,
    /// `pyi-disable-windowed-traceback`, Python `-O`/`-v`/`-s` flags).
    pub runtime_options: Vec<String>,
    /// `d`-type dependency entries — names of sibling CArchives this bundle
    /// references (only present in PyInstaller multi-file `--onedir` style
    /// bundles).
    pub dependencies: Vec<String>,
    /// True if the archive carries a splash screen resource (`x` type).
    pub has_splash: bool,
    /// Total number of entries in the CArchive TOC (including runtime
    /// options and dependencies).
    pub toc_entry_count: usize,
    /// Per-`type_byte` entry counts. Keys are the raw single-byte type codes
    /// observed (`'s'`, `'m'`, `'M'`, `'b'`, `'z'`, `'Z'`, `'d'`, `'o'`,
    /// `'x'`, etc.).
    pub type_counts: std::collections::BTreeMap<u8, usize>,
    /// Sum of compressed sizes across the CArchive TOC.
    pub compressed_size: u64,
    /// Sum of uncompressed sizes across the CArchive TOC.
    pub uncompressed_size: u64,
}

/// One decoded entry held in memory.
#[derive(Debug, Clone)]
pub struct MemoryEntry {
    /// Archive-relative path. Forward slashes; never starts with `/`; never
    /// contains `..` segments.
    pub name: String,
    /// Coarse classification.
    pub kind: EntryKind,
    /// Decompressed bytes. For `.pyc` outputs the bytes already include the
    /// reconstructed pyc header.
    pub data: Vec<u8>,
}

/// Result of an in-memory extraction.
#[derive(Debug, Default)]
pub struct MemoryStats {
    /// Python version embedded in the cookie, if recovered. (major, minor).
    pub py_version: Option<(u8, u8)>,
    /// Names of TOC entries marked as Python source entry points (`s` type).
    pub entry_points: Vec<String>,
    /// All decoded entries (CArchive top-level + PYZ contents).
    pub entries: Vec<MemoryEntry>,
    /// Recovered build provenance.
    pub provenance: Provenance,
    /// Why some entry could not be read, when `entries` is incomplete.
    pub failure: Option<Error>,
}

/// Quick check: does this byte slice contain a PyInstaller cookie?
#[must_use]
pub fn is_pyinstaller(data: &[u8]) -> bool {
    memchr::memmem::rfind(data, MAGIC).is_some() || unmarked_cookie(data).is_some()
}

/// The last 2.1+ cookie recognized by its layout instead of its magic, which
/// a rebuilt bootloader can change. The archive is its entries, the TOC and
/// the cookie, so its length is the TOC's offset plus the TOC's length plus
/// the cookie's; the cookie also names the Python version and library.
fn unmarked_cookie(data: &[u8]) -> Option<usize> {
    memchr::memmem::rfind_iter(data, b"ython")
        // The library name starts with `python`, `Python` or `libpython`.
        .flat_map(|at| [1, 4].map(|before| at.checked_sub(COOKIE_V20 + before)))
        .flatten()
        .find(|&at| {
            let field = |offset| {
                let bytes = data.get(at + offset..)?.first_chunk::<4>()?;
                usize::try_from(u32::from_be_bytes(*bytes)).ok()
            };
            let (Some(package), Some(toc), Some(toc_len), Some(version)) =
                (field(8), field(12), field(16), field(20))
            else {
                return false;
            };
            toc_len > 0
                && toc
                    .checked_add(toc_len)
                    .and_then(|n| n.checked_add(COOKIE_V21))
                    == Some(package)
                && package <= at + COOKIE_V21
                && matches!(version, 20..=39 | 300..=399)
        })
}

/// Decode every CArchive + PYZ entry into an in-memory [`Vec`].
///
/// No filesystem I/O is performed.
///
/// # Errors
///
/// [`Error::NotPyInstaller`] without a cookie; [`Error::Malformed`] for a
/// structurally invalid archive. When no entry can be read, why the first one
/// could not; when only some can, [`MemoryStats::failure`] says so, since one
/// bogus entry must not hide the others.
pub fn extract_to_memory(data: &[u8]) -> Result<MemoryStats, Error> {
    // A stray copy of the magic must not hide a cookie without one.
    let cookie = memchr::memmem::rfind(data, MAGIC)
        .ok_or(Error::NotPyInstaller)
        .and_then(|at| parse_cookie(data, at))
        .or_else(|err| parse_cookie(data, unmarked_cookie(data).ok_or(err)?))?;

    let mut stats = MemoryStats {
        py_version: Some(cookie.py_version),
        ..Default::default()
    };
    stats.provenance.python_version = Some(cookie.py_version);
    stats.provenance.python_lib.clone_from(&cookie.pylibname);
    stats.provenance.cookie_version = if cookie.is_v21 { "2.1+" } else { "2.0" };

    // Indices in stats.entries that need pyc magic back-patching once we learn it.
    let mut bare_pyc_indices: Vec<usize> = Vec::new();
    let mut pyc_magic: Option<[u8; 4]> = None;
    // Defer PYZ walking until after the top-level pass so we know pyc magic.
    let mut pyz_blobs: Vec<Vec<u8>> = Vec::new();

    let toc = data
        .get(cookie.toc_pos..cookie.toc_pos.saturating_add(cookie.toc_len))
        .ok_or(Error::Malformed("TOC out of bounds"))?;

    let mut cursor = 0usize;
    // Running total of bytes output across all entries, so an archive of
    // many mid-size bombs cannot fan past MAX_INFLATED_TOTAL in aggregate.
    let mut total_inflated = MAX_INFLATED_TOTAL - output_cap(data.len(), MAX_INFLATED_TOTAL);
    let mut input = InputBudget::new(data);
    while cursor < toc.len() {
        let Some(entry) = parse_toc_entry(toc, cursor) else {
            break;
        };
        cursor = cursor.saturating_add(entry.entry_size);

        stats.provenance.toc_entry_count = stats.provenance.toc_entry_count.saturating_add(1);
        *stats
            .provenance
            .type_counts
            .entry(entry.type_byte)
            .or_insert(0) += 1;
        stats.provenance.compressed_size = stats
            .provenance
            .compressed_size
            .saturating_add(entry.compressed_size as u64);
        stats.provenance.uncompressed_size = stats
            .provenance
            .uncompressed_size
            .saturating_add(entry.uncompressed_size as u64);

        // Runtime options and dependencies aren't files — they're metadata
        // baked into the TOC entry name.
        match entry.type_byte {
            b'o' => {
                stats.provenance.runtime_options.push(entry.name.clone());
                continue;
            }
            b'd' => {
                stats.provenance.dependencies.push(entry.name.clone());
                continue;
            }
            _ => {}
        }

        let body = cookie
            .overlay_pos
            .checked_add(entry.position)
            .and_then(|at| data.get(at..at.checked_add(entry.compressed_size)?))
            .ok_or(Error::Malformed("entry data out of bounds"))
            .and_then(|raw| {
                input.charge(raw)?;
                inflate(raw, entry.compressed_flag, &mut total_inflated)
            });
        let body = match body {
            Ok(body) => body,
            Err(err) => {
                tracing::debug!(entry = ?entry.name, %err, "skipping PyInstaller entry");
                stats.failure.get_or_insert(err);
                continue;
            }
        };

        let safe_name = sanitize_path(&entry.name);

        match entry.type_byte {
            b's' => {
                // Python source entry point — wrap as .pyc with placeholder magic
                // for now; we may patch the magic at the end.
                let pyc = build_pyc(pyc_magic.as_ref(), cookie.py_version, &body);
                stats.entry_points.push(safe_name.clone());
                stats.provenance.entry_points.push(safe_name.clone());
                let needs_patch = pyc_magic.is_none();
                stats.entries.push(MemoryEntry {
                    name: format!("{safe_name}.pyc"),
                    kind: EntryKind::PySource,
                    data: pyc,
                });
                if needs_patch {
                    bare_pyc_indices.push(stats.entries.len() - 1);
                }
            }
            b'x' => {
                // Splash screen resource — usually a PNG.
                stats.provenance.has_splash = true;
                stats.entries.push(MemoryEntry {
                    name: safe_name,
                    kind: EntryKind::Splash,
                    data: body,
                });
            }
            b'M' | b'm' => {
                let (pyc, needs_patch) = if body.get(2..4) == Some(b"\r\n") {
                    // Pre-PyInstaller 5.3 format: header is intact.
                    if pyc_magic.is_none()
                        && let Some(m) = body.first_chunk::<4>()
                    {
                        pyc_magic = Some(*m);
                    }
                    (body, false)
                } else {
                    // Post-5.3: header is stripped.
                    let needs_patch = pyc_magic.is_none();
                    (
                        build_pyc(pyc_magic.as_ref(), cookie.py_version, &body),
                        needs_patch,
                    )
                };
                stats.entries.push(MemoryEntry {
                    name: format!("{safe_name}.pyc"),
                    kind: EntryKind::PyModule,
                    data: pyc,
                });
                if needs_patch {
                    bare_pyc_indices.push(stats.entries.len() - 1);
                }
            }
            b'z' | b'Z' => {
                // Defer; the raw PYZ blob itself is internal — we yield only its inner files.
                pyz_blobs.push(body);
            }
            _ => {
                // Generic data / native library — stream-decompress to a Vec.
                stats.entries.push(MemoryEntry {
                    name: safe_name,
                    kind: EntryKind::Binary,
                    data: body,
                });
            }
        }
    }

    // Walk PYZ archives now that pyc_magic may be known.
    for (idx, pyz) in pyz_blobs.into_iter().enumerate() {
        let prefix = format!("PYZ-{idx:02}.pyz_extracted");
        walk_pyz_into(
            &pyz,
            &prefix,
            &mut pyc_magic,
            cookie.py_version,
            &mut stats.entries,
            &mut total_inflated,
        );
    }

    // Patch bare pyc magic in already-emitted entries. A bundle without a PYZ
    // never states it, but the cookie names the release it belongs to.
    if let Some(magic) = pyc_magic.or_else(|| release_magic(cookie.py_version)) {
        for idx in bare_pyc_indices {
            if let Some(head) = stats
                .entries
                .get_mut(idx)
                .and_then(|entry| entry.data.first_chunk_mut::<4>())
            {
                *head = magic;
            }
        }
    }

    if stats.entries.is_empty()
        && let Some(err) = stats.failure.take()
    {
        return Err(err);
    }
    Ok(stats)
}

// ---------------------------------------------------------------------------
// Cookie parsing
// ---------------------------------------------------------------------------

struct Cookie {
    overlay_pos: usize,
    toc_pos: usize,
    toc_len: usize,
    py_version: (u8, u8),
    is_v21: bool,
    /// Bundled Python library filename (only present in v21+ cookies).
    pylibname: Option<String>,
}

fn parse_cookie(data: &[u8], cookie_pos: usize) -> Result<Cookie, Error> {
    let probe_start = cookie_pos
        .checked_add(COOKIE_V20)
        .ok_or(Error::Malformed("cookie position overflow"))?;
    let probe = data
        .get(probe_start..probe_start.saturating_add(64))
        .unwrap_or(&[]);
    let is_v21 = probe.windows(6).any(|w| w.eq_ignore_ascii_case(b"python"));

    let cookie_size = if is_v21 { COOKIE_V21 } else { COOKIE_V20 };
    let cookie_end = cookie_pos
        .checked_add(cookie_size)
        .ok_or(Error::Malformed("cookie size overflow"))?;
    let cookie = data
        .get(cookie_pos..cookie_end)
        .ok_or(Error::Malformed("cookie out of bounds"))?;

    let length_of_package = u32::from_be_bytes(arr4(cookie, 8)?) as usize;
    let toc = u32::from_be_bytes(arr4(cookie, 12)?) as usize;
    let toc_len = u32::from_be_bytes(arr4(cookie, 16)?) as usize;
    let pyver = u32::from_be_bytes(arr4(cookie, 20)?) as usize;

    // `312` is 3.12, `27` is 2.7; a garbage value keeps its low bytes.
    let low = |n: usize| n.to_le_bytes()[0];
    let (py_major, py_minor) = if pyver >= 100 {
        (low(pyver / 100), low(pyver % 100))
    } else {
        (low(pyver / 10), low(pyver % 10))
    };

    let tail_bytes = data
        .len()
        .checked_sub(cookie_pos)
        .and_then(|v| v.checked_sub(cookie_size))
        .ok_or(Error::Malformed("tail bytes underflow"))?;
    let overlay_size = length_of_package
        .checked_add(tail_bytes)
        .ok_or(Error::Malformed("overlay size overflow"))?;
    let overlay_pos = data
        .len()
        .checked_sub(overlay_size)
        .ok_or(Error::Malformed("overlay position underflow"))?;
    let toc_pos = overlay_pos
        .checked_add(toc)
        .ok_or(Error::Malformed("toc position overflow"))?;

    if toc_pos.saturating_add(toc_len) > data.len() {
        return Err(Error::Malformed("toc extends beyond file"));
    }

    let pylibname = if is_v21 {
        // Bytes 24..88 of the cookie are a NUL-padded ASCII filename.
        let raw = cookie.get(24..88).unwrap_or(&[]);
        let trimmed = raw.split(|&b| b == 0).next().unwrap_or(raw);
        if trimmed.is_empty() {
            None
        } else {
            Some(String::from_utf8_lossy(trimmed).into_owned())
        }
    } else {
        None
    };

    Ok(Cookie {
        overlay_pos,
        toc_pos,
        toc_len,
        py_version: (py_major, py_minor),
        is_v21,
        pylibname,
    })
}

fn arr4(buf: &[u8], offset: usize) -> Result<[u8; 4], Error> {
    buf.get(offset..offset + 4)
        .and_then(|s| s.try_into().ok())
        .ok_or(Error::Malformed("short read"))
}

// ---------------------------------------------------------------------------
// TOC entry parsing
// ---------------------------------------------------------------------------

struct TocEntry {
    entry_size: usize,
    position: usize,
    compressed_size: usize,
    uncompressed_size: usize,
    compressed_flag: u8,
    type_byte: u8,
    name: String,
}

fn parse_toc_entry(toc: &[u8], cursor: usize) -> Option<TocEntry> {
    let header_len = 18;
    let entry_size_bytes = toc.get(cursor..cursor + 4)?;
    let entry_size = i32::from_be_bytes(entry_size_bytes.try_into().ok()?);
    if entry_size < header_len {
        return None;
    }
    let entry_size = usize::try_from(entry_size).ok()?;
    let end = cursor.checked_add(entry_size)?;
    let entry = toc.get(cursor..end)?;

    let position = u32::from_be_bytes(entry.get(4..8)?.try_into().ok()?) as usize;
    let compressed_size = u32::from_be_bytes(entry.get(8..12)?.try_into().ok()?) as usize;
    let uncompressed_size = u32::from_be_bytes(entry.get(12..16)?.try_into().ok()?) as usize;
    let compressed_flag = *entry.get(16)?;
    let type_byte = *entry.get(17)?;
    let name_bytes = entry.get(18..)?;
    let trimmed = name_bytes.split(|&b| b == 0).next().unwrap_or(name_bytes);
    let name = String::from_utf8_lossy(trimmed).into_owned();
    let name = if name.is_empty() {
        format!("unnamed_{position:08x}")
    } else {
        name
    };

    Some(TocEntry {
        entry_size,
        position,
        compressed_size,
        uncompressed_size,
        compressed_flag,
        type_byte,
        name,
    })
}

// ---------------------------------------------------------------------------
// PYZ extraction
// ---------------------------------------------------------------------------

fn walk_pyz_into(
    pyz: &[u8],
    prefix: &str,
    pyc_magic: &mut Option<[u8; 4]>,
    py_version: (u8, u8),
    out: &mut Vec<MemoryEntry>,
    total_inflated: &mut usize,
) {
    if pyz.len() < 12 || !pyz.starts_with(PYZ_MAGIC) {
        return;
    }
    let Some(&inner_pyc_magic) = pyz.get(4..).and_then(<[u8]>::first_chunk::<4>) else {
        return;
    };
    if pyc_magic.is_none() {
        *pyc_magic = Some(inner_pyc_magic);
    }
    let Some(toc_bytes) = pyz.get(8..12) else {
        return;
    };
    let toc_pos = u32::from_be_bytes(match toc_bytes.try_into() {
        Ok(b) => b,
        Err(_) => return,
    }) as usize;
    let Some(toc_bytes) = pyz.get(toc_pos..).filter(|rest| !rest.is_empty()) else {
        return;
    };

    let toc_bytes = toc_bytes.get(..MAX_PYZ_TOC).unwrap_or(toc_bytes);
    let toc = match marshal::parse_pyz_toc(toc_bytes) {
        Ok(t) => t,
        Err(e) => {
            tracing::debug!("pyz marshal decode failed: {e}");
            return;
        }
    };

    let mut input = InputBudget::new(pyz);
    for entry in toc {
        let safe_key = sanitize_path(&entry.key.replace('.', "/"));
        let rel = if entry.is_pkg {
            format!("{prefix}/{safe_key}/__init__.pyc")
        } else {
            format!("{prefix}/{safe_key}.pyc")
        };
        let Some(blob) = pyz.get(entry.pos..entry.pos.saturating_add(entry.length)) else {
            continue;
        };
        if entry.length == 0 {
            out.push(MemoryEntry {
                name: rel,
                kind: EntryKind::PyzMember,
                data: build_pyc(Some(&inner_pyc_magic), py_version, &[]),
            });
            continue;
        }
        if let Err(err) = input.charge(blob) {
            tracing::debug!(%err, "PYZ members left unread");
            return;
        }
        // Same aggregate bound as the top-level pass: many members, each
        // naming the same span, must not fan past the total cap.
        let entry = match inflate(blob, 1, total_inflated) {
            Ok(decoded) => MemoryEntry {
                name: rel,
                kind: EntryKind::PyzMember,
                data: build_pyc(Some(&inner_pyc_magic), py_version, &decoded),
            },
            // Encrypted or corrupt: emit the raw blob, charged like any output.
            Err(Error::Io(_)) => match inflate(blob, 0, total_inflated) {
                Ok(raw) => MemoryEntry {
                    name: format!("{rel}.encrypted"),
                    kind: EntryKind::Binary,
                    data: raw,
                },
                Err(_) => return,
            },
            Err(_) => return,
        };
        out.push(entry);
    }
}

// ---------------------------------------------------------------------------
// Helpers
// ---------------------------------------------------------------------------

fn sanitize_path(name: &str) -> String {
    let mut out = String::with_capacity(name.len());
    for component in name.split(['/', '\\']) {
        if component.is_empty() || component == "." {
            continue;
        }
        let safe = if component == ".." { "__" } else { component };
        if !out.is_empty() {
            out.push('/');
        }
        for ch in safe.chars() {
            if matches!(ch, '\0' | ':' | '*' | '?' | '<' | '>' | '|' | '"') {
                out.push('_');
            } else {
                out.push(ch);
            }
        }
    }
    if out.is_empty() {
        out.push_str("unnamed");
    }
    out
}

/// Hard cap on one inflated entry (1 GiB). Real PyInstaller entries are
/// Python modules and bundled resources, all far below this; a stream that
/// expands past it is a bomb, not a bundle. Without the cap a small hostile
/// exe can make `io::copy` allocate unboundedly before any caller-side guard
/// runs, and an allocation abort is not catchable.
const MAX_INFLATED_ENTRY: u64 = 1024 * 1024 * 1024;

/// Hard cap on the combined inflated size of every entry (2 GiB). Bounds
/// total memory when a hostile archive fans out many mid-size bombs that each
/// pass the per-entry cap. The input exe is itself bounded by the caller's
/// in-memory file limit, so only inflated content can push past it.
const MAX_INFLATED_TOTAL: usize = 2 * 1024 * 1024 * 1024;

/// Largest PYZ table of contents read, in bytes.
const MAX_PYZ_TOC: usize = 64 * 1024 * 1024;

/// Bytes the entries of one archive may still read. The entries of a real
/// archive do not overlap; in a hostile one, thousands can name one span that
/// takes milliseconds to inflate and yields nothing the output cap counts.
struct InputBudget(usize);

impl InputBudget {
    fn new(archive: &[u8]) -> Self {
        Self(archive.len().saturating_mul(2))
    }

    fn charge(&mut self, entry: &[u8]) -> Result<(), Error> {
        self.0 = self
            .0
            .checked_sub(entry.len())
            .ok_or(Error::Malformed("entries overlap"))?;
        Ok(())
    }
}

/// One entry's bytes, capped by both the per-entry limit and what the
/// archive's total cap has left, and charged to `total`. Capping before
/// inflating keeps peak memory within the total, not one entry past it. What
/// a corrupt stream yields before it fails is charged too.
fn inflate(src: &[u8], compressed_flag: u8, total: &mut usize) -> Result<Vec<u8>, Error> {
    let room = MAX_INFLATED_TOTAL.saturating_sub(*total);
    let cap = u64::try_from(room).map_or(MAX_INFLATED_ENTRY, |room| room.min(MAX_INFLATED_ENTRY));
    let mut body = Vec::new();
    let result = decompress_with_cap(src, compressed_flag, cap, &mut body);
    *total = total.saturating_add(body.len());
    result.map(|()| body)
}

/// Append `src`, inflated when `compressed_flag` says so, to the empty `out`.
fn decompress_with_cap(
    src: &[u8],
    compressed_flag: u8,
    cap: u64,
    out: &mut Vec<u8>,
) -> Result<(), Error> {
    if compressed_flag != 1 {
        // Stored entries may overlap, so each copy counts against the cap.
        if src.len() as u64 > cap {
            return Err(Error::Malformed("inflated entry exceeds size cap"));
        }
        out.extend_from_slice(src);
        return Ok(());
    }
    let mut decoder = ZlibDecoder::new(src);
    // `out` grows with the output. A reservation sized from the input stays
    // allocated when a large span inflates to a few bytes, and every TOC
    // entry may name the same span: thousands of tiny entries would each
    // hold megabytes that the size caps, which count bytes output, never see.
    // Take one byte past the cap so a stream that lands exactly on it is
    // still accepted while anything larger is refused.
    let mut limited = std::io::Read::take(&mut decoder, cap + 1);
    io::copy(&mut limited, out)?;
    if out.len() as u64 > cap {
        return Err(Error::Malformed("inflated entry exceeds size cap"));
    }
    Ok(())
}

/// The magic that starts every `.pyc` of a CPython release, from CPython's
/// `importlib._bootstrap_external` table.
fn release_magic(py_version: (u8, u8)) -> Option<[u8; 4]> {
    let word: u16 = match py_version {
        (2, 7) => 62211,
        (3, 5) => 3351,
        (3, 6) => 3379,
        (3, 7) => 3394,
        (3, 8) => 3413,
        (3, 9) => 3425,
        (3, 10) => 3439,
        (3, 11) => 3495,
        (3, 12) => 3531,
        (3, 13) => 3571,
        (3, 14) => 3627,
        _ => return None,
    };
    let [low, high] = word.to_le_bytes();
    Some([low, high, b'\r', b'\n'])
}

fn build_pyc(pyc_magic: Option<&[u8; 4]>, py_version: (u8, u8), body: &[u8]) -> Vec<u8> {
    let header = pyc_magic.copied().unwrap_or([0u8; 4]);
    // Header: magic(4) + flags-or-timestamp(4) + size-or-hash(0..8) + body.
    let (major, minor) = py_version;
    let prelude_len = if major >= 3 && minor >= 7 {
        4 + 4 + 8
    } else if major >= 3 && minor >= 3 {
        4 + 4 + 4
    } else {
        4 + 4
    };
    let mut out = Vec::with_capacity(prelude_len + body.len());
    out.extend_from_slice(&header);
    if major >= 3 && minor >= 7 {
        out.extend_from_slice(&[0u8; 4]); // flags
        out.extend_from_slice(&[0u8; 8]); // timestamp+size or hash
    } else {
        out.extend_from_slice(&[0u8; 4]); // timestamp
        if major >= 3 && minor >= 3 {
            out.extend_from_slice(&[0u8; 4]); // size
        }
    }
    out.extend_from_slice(body);
    out
}

#[cfg(test)]
#[allow(clippy::unwrap_used)]
mod tests {
    use super::*;

    fn decompress_to_vec_with_cap(src: &[u8], flag: u8, cap: u64) -> Result<Vec<u8>, Error> {
        let mut out = Vec::new();
        decompress_with_cap(src, flag, cap, &mut out).map(|()| out)
    }

    /// A 2.1+ archive of `(offset, size, compressed, type)` entries over `body`.
    fn archive(body: &[u8], entries: &[(usize, usize, u8, u8)]) -> Vec<u8> {
        let word = |n: usize| u32::try_from(n).unwrap().to_be_bytes();
        let mut data = body.to_vec();
        for &(at, size, compressed, kind) in entries {
            for n in [20, at, size, size] {
                data.extend_from_slice(&word(n));
            }
            data.extend_from_slice(&[compressed, kind, b'n', 0]);
        }
        let toc_len = data.len() - body.len();
        let package = data.len() + COOKIE_V21;
        data.extend_from_slice(MAGIC);
        for n in [package, body.len(), toc_len, 312] {
            data.extend_from_slice(&word(n));
        }
        data.extend_from_slice(b"python312.dll");
        data.resize(package, 0);
        data
    }

    #[test]
    fn a_bogus_entry_does_not_hide_the_others() {
        let good = (0, 4, 0, b'b');
        for bad in [(0x7fff_ffff, 1, 0, b'Q'), (0, 4, 1, b'b')] {
            let stats = extract_to_memory(&archive(b"data", &[bad, good])).unwrap();
            assert_eq!(stats.entries.len(), 1);
            assert_eq!(stats.entries[0].data, b"data");
            assert!(stats.failure.is_some());
            assert!(extract_to_memory(&archive(b"data", &[bad])).is_err());
        }
    }

    /// Entries that all name one span multiply the work of reading it, even
    /// when it inflates to nothing.
    #[test]
    fn overlapping_entries_are_bounded_by_the_archive() {
        let body = vec![b'x'; 1 << 16];
        let stats = extract_to_memory(&archive(&body, &vec![(0, 1 << 16, 0, b'b'); 500])).unwrap();
        assert!((1..=4).contains(&stats.entries.len()));
        assert!(stats.failure.is_some());
    }

    #[test]
    fn a_stream_that_fails_is_charged_for_its_output() {
        use flate2::write::ZlibEncoder;
        use std::io::Write;

        let mut enc = ZlibEncoder::new(Vec::new(), flate2::Compression::default());
        enc.write_all(&vec![0u8; 1 << 20]).unwrap();
        let mut stream = enc.finish().unwrap();
        *stream.last_mut().unwrap() ^= 1;
        let mut total = 0;
        assert!(matches!(inflate(&stream, 1, &mut total), Err(Error::Io(_))));
        assert!(total >= 1 << 19, "charged {total}");
    }

    #[test]
    fn detects_magic() {
        let mut data = vec![0u8; 256];
        data[100..108].copy_from_slice(MAGIC);
        assert!(is_pyinstaller(&data));
    }

    /// A host of `0x90` bytes with an archive of one script appended, its
    /// cookie starting with `magic`.
    fn bundle(magic: [u8; 8], library: &[u8]) -> Vec<u8> {
        let word = |n: usize| u32::try_from(n).unwrap().to_be_bytes();
        let body = b"script";
        let name = b"main\0\0\0\0";
        let mut toc = Vec::new();
        toc.extend_from_slice(&word(18 + name.len()));
        toc.extend_from_slice(&word(0));
        toc.extend_from_slice(&word(body.len()));
        toc.extend_from_slice(&word(body.len()));
        toc.extend_from_slice(b"\0s");
        toc.extend_from_slice(name);
        let mut data = vec![0x90; 300];
        data.extend_from_slice(body);
        data.extend_from_slice(&toc);
        data.extend_from_slice(&magic);
        data.extend_from_slice(&word(body.len() + toc.len() + COOKIE_V21));
        data.extend_from_slice(&word(body.len()));
        data.extend_from_slice(&word(toc.len()));
        data.extend_from_slice(&word(312));
        let mut padded = [0u8; 64];
        padded[..library.len()].copy_from_slice(library);
        data.extend_from_slice(&padded);
        data
    }

    #[test]
    fn a_changed_magic_does_not_hide_the_archive() {
        let entry_points = |data: &[u8]| extract_to_memory(data).unwrap().entry_points;
        for library in [&b"python312.dll"[..], b"libpython3.12.so.1.0", b"Python"] {
            let mut data = bundle(*b"XYZ\x01\x02\x03\x04\x05", library);
            assert!(is_pyinstaller(&data));
            assert_eq!(entry_points(&data), ["main"]);
            // A signature after the archive, and a stray magic before it.
            data.extend_from_slice(&[0xaa; 40]);
            data[100..108].copy_from_slice(MAGIC);
            assert_eq!(entry_points(&data), ["main"]);
        }
    }

    #[test]
    fn library_names_without_an_archive_are_not_cookies() {
        let mut data = bundle(*b"XYZ\x01\x02\x03\x04\x05", b"python312.dll");
        // The stated length no longer matches the TOC.
        let length_at = data.len() - COOKIE_V21 + 11;
        data[length_at] ^= 1;
        assert!(!is_pyinstaller(&data));
        assert!(matches!(
            extract_to_memory(&data),
            Err(Error::NotPyInstaller)
        ));
        for data in [
            &b"python312.dll"[..],
            b"ython",
            &[b"python".as_slice(); 40].concat(),
        ] {
            assert!(!is_pyinstaller(data));
        }
    }

    #[test]
    fn rejects_non_archive() {
        assert!(!is_pyinstaller(b"hello world"));
    }

    #[test]
    fn sanitizes_traversal() {
        assert_eq!(sanitize_path("../../etc/passwd"), "__/__/etc/passwd");
        assert_eq!(sanitize_path("/abs/path"), "abs/path");
        assert_eq!(sanitize_path(""), "unnamed");
        assert_eq!(sanitize_path("a/./b"), "a/b");
    }

    #[test]
    fn build_pyc_lengths() {
        // Python 3.11: 4 + 4 + 8 = 16 byte prelude
        let p = build_pyc(Some(&[1, 2, 3, 4]), (3, 11), b"body");
        assert_eq!(p.len(), 16 + 4);
        assert_eq!(&p[0..4], &[1, 2, 3, 4]);
        // Python 3.5: 4 + 4 + 4 = 12 byte prelude
        let p = build_pyc(Some(&[1, 2, 3, 4]), (3, 5), b"body");
        assert_eq!(p.len(), 12 + 4);
        // Python 2.7: 4 + 4 = 8 byte prelude
        let p = build_pyc(Some(&[1, 2, 3, 4]), (2, 7), b"body");
        assert_eq!(p.len(), 8 + 4);
    }

    #[test]
    fn refuses_inflated_entry_past_cap() {
        use flate2::write::ZlibEncoder;
        use std::io::Write;

        let mut enc = ZlibEncoder::new(Vec::new(), flate2::Compression::default());
        enc.write_all(&vec![0u8; 64 * 1024]).unwrap();
        let compressed = enc.finish().unwrap();

        // Exactly at the cap is accepted …
        let at_cap = decompress_to_vec_with_cap(&compressed, 1, 64 * 1024).unwrap();
        assert_eq!(at_cap.len(), 64 * 1024);
        // … one byte past it is refused.
        let err = decompress_to_vec_with_cap(&compressed, 1, 64 * 1024 - 1).unwrap_err();
        assert!(matches!(
            err,
            Error::Malformed("inflated entry exceeds size cap")
        ));
    }

    /// A large span that inflates to a few bytes must not leave a large
    /// allocation behind, since every entry may name the same span.
    #[test]
    fn small_output_holds_a_small_allocation() {
        use flate2::write::ZlibEncoder;
        use std::io::Write;

        let mut enc = ZlibEncoder::new(Vec::new(), flate2::Compression::default());
        enc.write_all(b"tiny").unwrap();
        let mut span = enc.finish().unwrap();
        span.resize(4 * 1024 * 1024, 0);
        let out = decompress_to_vec_with_cap(&span, 1, MAX_INFLATED_ENTRY).unwrap();
        assert_eq!(out, b"tiny");
        assert!(out.capacity() < 64 * 1024, "capacity {}", out.capacity());
    }

    #[test]
    fn output_is_charged_against_the_total_cap() {
        let mut total = MAX_INFLATED_TOTAL - 4;
        assert_eq!(inflate(b"abcd", 0, &mut total).unwrap(), b"abcd");
        assert_eq!(total, MAX_INFLATED_TOTAL);
        assert!(inflate(b"e", 0, &mut total).is_err());
    }

    /// Without a PYZ nothing in the archive states the pyc magic. Members used
    /// to keep a zeroed header, which no reader takes for Python bytecode.
    #[test]
    fn archive_without_a_pyz_gets_its_release_magic() {
        let body = b"\xe3code";
        let mut toc = Vec::new();
        toc.extend_from_slice(&24u32.to_be_bytes());
        toc.extend_from_slice(&0u32.to_be_bytes());
        toc.extend_from_slice(&(body.len() as u32).to_be_bytes());
        toc.extend_from_slice(&(body.len() as u32).to_be_bytes());
        toc.extend_from_slice(b"\0mhide\0\0");
        assert_eq!(toc.len(), 24);

        let archive = |version: u32| {
            let mut data = body.to_vec();
            data.extend_from_slice(&toc);
            data.extend_from_slice(MAGIC);
            let size = data.len() - MAGIC.len() + COOKIE_V21;
            for n in [size as u32, body.len() as u32, 24, version] {
                data.extend_from_slice(&n.to_be_bytes());
            }
            data.extend_from_slice(b"python3.dll");
            data.resize(size, 0);
            extract_to_memory(&data).unwrap().entries.remove(0)
        };
        let known = archive(312);
        assert_eq!(known.name, "hide.pyc");
        assert_eq!(known.data[..4], [0xcb, 0x0d, 0x0d, 0x0a]);
        assert_eq!(known.data[16..], body[..]);
        // A release the table doesn't list keeps the placeholder.
        assert_eq!(archive(399).data[..4], [0; 4]);
    }

    /// PYZ members that all name one corrupt span used to be copied out raw
    /// without being charged, so a small TOC could fan one large span out
    /// into unbounded memory.
    #[test]
    fn raw_pyz_members_count_toward_the_total_cap() {
        let blob = b"not zlib!";
        let mut pyz = b"PYZ\0\x42\x0d\x0d\x0a".to_vec();
        let toc_pos = 12 + blob.len();
        pyz.extend_from_slice(&(toc_pos as u32).to_be_bytes());
        pyz.extend_from_slice(blob);
        pyz.push(b'[');
        pyz.extend_from_slice(&3u32.to_le_bytes());
        for key in [b'a', b'b', b'c'] {
            pyz.push(b'(');
            pyz.extend_from_slice(&2u32.to_le_bytes());
            pyz.extend_from_slice(&[b'z', 1, key, b'(']);
            pyz.extend_from_slice(&3u32.to_le_bytes());
            for n in [0, 12, blob.len() as i32] {
                pyz.push(b'i');
                pyz.extend_from_slice(&n.to_le_bytes());
            }
        }
        let mut magic = None;
        let mut out = Vec::new();
        let mut total = 0;
        walk_pyz_into(&pyz, "p", &mut magic, (3, 11), &mut out, &mut total);
        assert_eq!(out.len(), 3);
        assert_eq!(out[0].name, "p/a.pyc.encrypted");
        assert_eq!(out[0].data, blob);

        out.clear();
        total = MAX_INFLATED_TOTAL - blob.len();
        walk_pyz_into(&pyz, "p", &mut magic, (3, 11), &mut out, &mut total);
        assert_eq!(out.len(), 1);
        assert_eq!(total, MAX_INFLATED_TOTAL);
    }
}
