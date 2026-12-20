//! Real malware specimens for unit tests. They live outside this repository,
//! in `$HOSTILE_CORPUS/unpack/` (default `../hostile-corpus`), so a checkout
//! never holds a live sample.

use std::io::{ErrorKind, Write as _};
use std::path::{Path, PathBuf};

/// The specimen at `rel` under `$HOSTILE_CORPUS/unpack/` (default
/// `../hostile-corpus` beside the crate), decompressed when stored as `.zst`.
///
/// Returns `None` after printing a skip notice when the corpus does not hold
/// it, so a test can `let Some(bytes) = sample(..) else { return };`.
pub(crate) fn sample(rel: &str) -> Option<Vec<u8>> {
    let root = std::env::var_os("HOSTILE_CORPUS").map_or_else(
        || PathBuf::from(concat!(env!("CARGO_MANIFEST_DIR"), "/../hostile-corpus")),
        PathBuf::from,
    );
    let path = root.join("unpack").join(rel);
    let bytes = match std::fs::read(&path) {
        Ok(bytes) => bytes,
        Err(err) if err.kind() == ErrorKind::NotFound => {
            let _ = writeln!(
                std::io::stderr(),
                "skipping {}: {} not found (set HOSTILE_CORPUS)",
                std::thread::current().name().unwrap_or("test"),
                path.display()
            );
            return None;
        }
        Err(err) => {
            let _ = writeln!(
                std::io::stderr(),
                "failed reading {}: {err}",
                path.display()
            );
            return None;
        }
    };
    if Path::new(rel).extension().is_some_and(|ext| ext == "zst") {
        zstd::decode_all(&bytes[..]).ok()
    } else {
        Some(bytes)
    }
}

/// [`sample`] for a script specimen, as text.
#[cfg(feature = "script")]
pub(crate) fn script(rel: &str) -> Option<String> {
    sample(rel).map(|bytes| String::from_utf8(bytes).expect("UTF-8 specimen"))
}
