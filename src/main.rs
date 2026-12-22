//! `unpack`: recover the files hidden inside other files.
//!
//! Runs every method on each input, writes what it recovers, and unpacks
//! the recovered files in turn up to `--depth` layers. Nothing is executed.

use std::collections::{BTreeSet, HashSet};
use std::ffi::OsString;
use std::io::{self, Write as _};
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use unpack::printable;

const USAGE: &str = "usage: unpack [options] <file>...

Recovers the files hidden inside each <file>: unpacked executables,
decrypted payloads, bundled sources. Recovered files are unpacked again, up
to --depth layers. No sample code is ever run.

options:
  -o, --out <dir>      write recovered files here (default: <file>.unpacked/)
  -d, --depth <n>      layers to unpack (default 3)
      --max-bytes <n>  stop after writing this many bytes in total (default 512 MiB)
      --no-nrv-image   skip rebuilding NRV2B (UPX-style) memory images
      --json           print the manifest as JSON on stdout
      --list           list the methods and what each recovers
  -h, --help           show this help
      --               treat every later argument as a file

exit status: 0 when something was recovered, 1 when nothing was, 2 on error.";

/// Parsed command line.
#[derive(Debug)]
struct Args {
    files: Vec<PathBuf>,
    out: Option<PathBuf>,
    depth: usize,
    max_bytes: u64,
    options: unpack::Options,
    json: bool,
}

/// What the command should do.
#[derive(Debug)]
enum Command {
    Unpack(Args),
    List,
    Help,
}

/// Parse the command line. File names may be any bytes the system allows:
/// samples choose their own names, so one that is not UTF-8 is not an error.
fn parse(words: impl Iterator<Item = impl Into<OsString>>) -> Result<Command, String> {
    let mut words = words.map(Into::into);
    let mut args = Args {
        files: Vec::new(),
        out: None,
        depth: 3,
        max_bytes: 512 << 20,
        options: unpack::Options::default(),
        json: false,
    };
    while let Some(arg) = words.next() {
        // Lossy text is only compared with options; files keep `arg` itself.
        let flag = arg.to_string_lossy().into_owned();
        let mut value = || words.next().ok_or(format!("{flag} needs a value"));
        let number = |value: OsString| {
            let text = value.to_string_lossy();
            text.parse::<u64>().map_err(|e| format!("{flag}: {e}"))
        };
        match flag.as_str() {
            "--" => {
                args.files.extend(words.by_ref().map(PathBuf::from));
            }
            "-h" | "--help" => return Ok(Command::Help),
            "--list" => return Ok(Command::List),
            "--json" => args.json = true,
            "--no-nrv-image" => args.options.nrv_memory_image = false,
            "-o" | "--out" => args.out = Some(PathBuf::from(value()?)),
            "-d" | "--depth" => {
                args.depth = usize::try_from(number(value()?)?).unwrap_or(usize::MAX);
            }
            "--max-bytes" => args.max_bytes = number(value()?)?,
            flag if flag.starts_with('-') && flag.len() > 1 => {
                return Err(format!("unknown option {flag}"));
            }
            _ => args.files.push(PathBuf::from(arg)),
        }
    }
    if args.files.is_empty() {
        return Err("no input files".to_string());
    }
    Ok(Command::Unpack(args))
}

/// Writes recovered files and records them in the manifest.
#[derive(Debug)]
struct Writer {
    written: u64,
    max_bytes: u64,
    seen: BTreeSet<[u8; 32]>,
    /// Paths written so far, lower-cased: on a case-insensitive file system
    /// two names differing only in case are one file.
    paths: HashSet<String>,
    /// The same files as the file system names them.
    created: HashSet<PathBuf>,
    recovered: usize,
}

impl Writer {
    /// Unpack `data` (called `name`, `depth` layers below an input) into
    /// `dir`, appending manifest entries to `entries`.
    fn unpack(
        &mut self,
        data: &[u8],
        name: &str,
        dir: &Path,
        depth: usize,
        args: &Args,
        entries: &mut Vec<Value>,
    ) -> Result<(), String> {
        if depth >= args.depth {
            return Ok(());
        }
        let outcome = unpack::try_all(data, &args.options);
        for failure in &outcome.failures {
            entries.push(json!({
                "source": name,
                "method": failure.method,
                "failed": failure.reason,
            }));
        }
        for file in outcome.unpacked {
            let digest: [u8; 32] = Sha256::digest(&file.data).into();
            // A layer that recovers itself (or a sibling's bytes) once is
            // enough; repeating it would loop.
            if !self.seen.insert(digest) {
                entries.push(json!({
                    "source": name,
                    "method": file.method,
                    "skipped": "duplicate of a file already recovered",
                    "sha256": hex::encode(digest),
                }));
                continue;
            }
            let size = u64::try_from(file.data.len()).unwrap_or(u64::MAX);
            if self.written.saturating_add(size) > self.max_bytes {
                entries.push(json!({
                    "source": name,
                    "method": file.method,
                    "skipped": format!("--max-bytes {} reached", self.max_bytes),
                }));
                continue;
            }
            let child = format!("{name}!{}", file.name);
            std::fs::create_dir_all(dir).map_err(|e| format!("creating {}: {e}", dir.display()))?;
            let path = self.write(dir, &sanitize(&child), &file.data)?;
            self.written = self.written.saturating_add(size);
            self.recovered += 1;
            entries.push(json!({
                "source": name,
                "method": file.method,
                "name": child,
                "path": path.display().to_string(),
                "size": size,
                "sha256": hex::encode(digest),
            }));
            self.unpack(&file.data, &child, dir, depth + 1, args, entries)?;
        }
        Ok(())
    }

    /// Write `data` to a new file in `dir` named after `file`, and return its
    /// path. A file left by an earlier run is replaced, never written through:
    /// a sample's archive can plant a link here under a name it predicts.
    fn write(&mut self, dir: &Path, file: &str, data: &[u8]) -> Result<PathBuf, String> {
        loop {
            let path = self.unique(dir, file);
            let failed = |e: io::Error| format!("writing {}: {e}", path.display());
            let create = || std::fs::File::create_new(&path);
            let mut out = match create() {
                Err(e) if e.kind() == io::ErrorKind::AlreadyExists => {
                    // The file system can equate names `unique` holds apart,
                    // such as two Unicode normalizations of one word.
                    if std::fs::canonicalize(&path).is_ok_and(|p| self.created.contains(&p)) {
                        continue;
                    }
                    std::fs::remove_file(&path).map_err(failed)?;
                    create()
                }
                created => created,
            }
            .map_err(failed)?;
            out.write_all(data).map_err(failed)?;
            self.created
                .insert(std::fs::canonicalize(&path).map_err(failed)?);
            return Ok(path);
        }
    }

    /// A path for `file` in `dir` that nothing written this run holds, so
    /// one recovered file never overwrites another: `stem~N.ext` on a clash.
    fn unique(&mut self, dir: &Path, file: &str) -> PathBuf {
        let (stem, ext) = file.rsplit_once('.').unwrap_or((file, ""));
        let mut path = dir.join(file);
        let mut n = 0usize;
        while !self.paths.insert(path.to_string_lossy().to_lowercase()) {
            // Past a few clashes, skip ahead: a sample can repeat one name
            // many thousands of times.
            n = if n < 16 {
                n + 1
            } else {
                (n + 1).max(self.paths.len())
            };
            path = dir.join(if ext.is_empty() {
                format!("{stem}~{n}")
            } else {
                format!("{stem}~{n}.{ext}")
            });
        }
        path
    }
}

/// Longest file name written, in bytes: under the common 255-byte limit,
/// with room for a `~N` suffix. Names nest a layer at a time and carry
/// sample-chosen member names, so they can grow past it.
const MAX_FILE_NAME: usize = 200;

/// A file name for `name` that cannot leave the output directory or spoof
/// terminal output. An overlong name keeps its end, which names the
/// innermost layer and its extension.
fn sanitize(name: &str) -> String {
    let flat: String = name
        .chars()
        .map(|c| match c {
            '/' | '\\' | ':' => '_',
            c => printable(c),
        })
        .collect();
    let start = flat.len().saturating_sub(MAX_FILE_NAME);
    let start = (start..flat.len())
        .find(|&i| flat.is_char_boundary(i))
        .unwrap_or(flat.len());
    let file = flat
        .get(start..)
        .unwrap_or_default()
        .trim_start_matches('.');
    if file.is_empty() {
        "_".to_string()
    } else {
        file.to_string()
    }
}

fn run(args: &Args) -> Result<ExitCode, String> {
    let mut writer = Writer {
        written: 0,
        max_bytes: args.max_bytes,
        seen: BTreeSet::new(),
        paths: HashSet::new(),
        created: HashSet::new(),
        recovered: 0,
    };
    for input in &args.files {
        let data = std::fs::read(input).map_err(|e| format!("reading {}: {e}", input.display()))?;
        let dir = args.out.clone().unwrap_or_else(|| {
            let mut dir = input.clone().into_os_string();
            dir.push(".unpacked");
            PathBuf::from(dir)
        });
        // The default directory's name is predictable, so whoever supplied the
        // sample could have supplied a link there too. `--out` is the user's.
        if args.out.is_none() && dir.is_symlink() {
            return Err(format!(
                "{} is a symbolic link; use --out to write through it",
                dir.display()
            ));
        }
        let name = input.file_name().map_or_else(
            || input.display().to_string(),
            |n| n.to_string_lossy().into_owned(),
        );
        let mut entries = Vec::new();
        writer.unpack(&data, &name, &dir, 0, args, &mut entries)?;
        let doc = json!({"input": input.display().to_string(), "recovered": entries});
        let text = serde_json::to_string_pretty(&doc).map_err(|e| e.to_string())?;
        // The directory exists only when something was written to it.
        if dir.is_dir() {
            writer.write(&dir, "manifest.json", text.as_bytes())?;
        }
        if args.json {
            println!("{text}");
        } else {
            let mut summary = String::new();
            for entry in &entries {
                let line = if let Some(path) = entry.get("path").and_then(Value::as_str) {
                    format!("{path}  ({})", entry["method"])
                } else if let Some(reason) = entry.get("failed").and_then(Value::as_str) {
                    format!("{}: {} failed: {reason}", entry["source"], entry["method"])
                } else {
                    continue;
                };
                summary.extend(line.chars().map(printable));
                summary.push('\n');
            }
            print!("{summary}");
        }
    }
    Ok(if writer.recovered > 0 {
        ExitCode::SUCCESS
    } else {
        ExitCode::from(1)
    })
}

fn main() -> ExitCode {
    match parse(std::env::args_os().skip(1)) {
        Ok(Command::Help) => {
            println!("{USAGE}");
            ExitCode::SUCCESS
        }
        Ok(Command::List) => {
            for (method, what) in unpack::METHODS {
                println!("{method:<22} {what}");
            }
            ExitCode::SUCCESS
        }
        Ok(Command::Unpack(args)) => run(&args).unwrap_or_else(|error| {
            let error: String = error.chars().map(printable).collect();
            eprintln!("unpack: {error}");
            ExitCode::from(2)
        }),
        Err(error) => {
            let error: String = error.chars().map(printable).collect();
            eprintln!("unpack: {error}\n\n{USAGE}");
            ExitCode::from(2)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn args(list: &[&str]) -> Result<Command, String> {
        parse(list.iter().map(ToString::to_string))
    }

    #[test]
    fn parses_flags_and_files() {
        let Ok(Command::Unpack(a)) = args(&["-d", "2", "--json", "--no-nrv-image", "a.exe"]) else {
            panic!("expected an unpack command");
        };
        assert_eq!(a.depth, 2);
        assert!(a.json);
        assert!(!a.options.nrv_memory_image);
        assert_eq!(a.files, [PathBuf::from("a.exe")]);
        assert!(matches!(args(&["--list"]), Ok(Command::List)));
        assert!(args(&[]).is_err());
        assert!(args(&["--bogus", "a"]).is_err());
        assert!(args(&["--depth"]).is_err());
        assert!(args(&["--depth", "-1", "a"]).is_err());
        let Ok(Command::Unpack(a)) = args(&["--json", "--", "-o", "--list"]) else {
            panic!("expected an unpack command");
        };
        assert_eq!(a.files, [PathBuf::from("-o"), PathBuf::from("--list")]);
        assert!(args(&["--"]).is_err());
    }

    #[cfg(unix)]
    #[test]
    fn a_file_name_need_not_be_utf8() {
        use std::os::unix::ffi::OsStringExt as _;
        let name = OsString::from_vec(b"\xffa.exe".to_vec());
        let Ok(Command::Unpack(a)) = parse([name.clone()].into_iter()) else {
            panic!("expected an unpack command");
        };
        assert_eq!(a.files, [PathBuf::from(name)]);
    }

    /// Links planted where output goes are replaced, not written through,
    /// and names the file system equates do not overwrite one another.
    #[cfg(unix)]
    #[test]
    fn output_is_never_written_through_a_planted_link() {
        let dir = std::env::temp_dir().join(format!("unpack-links-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let out = dir.join("out");
        std::fs::create_dir_all(&out).unwrap();
        let victim = dir.join("victim");
        std::fs::write(&victim, "precious").unwrap();
        for name in ["manifest.json", "a!x"] {
            std::os::unix::fs::symlink(&victim, out.join(name)).unwrap();
        }
        let mut writer = Writer {
            written: 0,
            max_bytes: 0,
            seen: BTreeSet::new(),
            paths: HashSet::new(),
            created: HashSet::new(),
            recovered: 0,
        };
        let names = ["manifest.json", "a!x", "a!x", "caf\u{e9}", "cafe\u{301}"];
        let paths = names.map(|name| writer.write(&out, name, name.as_bytes()).unwrap());
        for (path, name) in paths.iter().zip(names) {
            assert!(!path.is_symlink());
            assert_eq!(std::fs::read(path).unwrap(), name.as_bytes());
        }
        assert_eq!(std::fs::read(&victim).unwrap(), b"precious");
        // A linked default output directory is refused.
        let sample = dir.join("s");
        std::fs::write(&sample, "plain text").unwrap();
        std::os::unix::fs::symlink(&out, dir.join("s.unpacked")).unwrap();
        let Ok(Command::Unpack(a)) = parse([sample].into_iter()) else {
            panic!("expected an unpack command");
        };
        assert!(run(&a).is_err());
        std::fs::remove_dir_all(&dir).unwrap();
    }

    #[test]
    fn recovered_names_stay_in_the_output_directory() {
        assert_eq!(
            sanitize("a.exe!mpress/resource-1.exe"),
            "a.exe!mpress_resource-1.exe"
        );
        assert_eq!(sanitize("../../etc/passwd"), "_.._etc_passwd");
        assert!(!sanitize("..\\x").contains('\\'));
        assert_eq!(sanitize("a\nb\x1b[2J\0"), "a_b_[2J_");
        assert_eq!(sanitize("..."), "_");
        assert_eq!(sanitize("a\u{202e}exe.txt\u{9b}2J"), "a_exe.txt_2J");
        let long = format!("{}!x.pyc", "é".repeat(300));
        let short = sanitize(&long);
        assert!(short.len() <= MAX_FILE_NAME && short.ends_with("!x.pyc"));
    }

    #[test]
    fn clashing_names_get_distinct_paths() {
        let mut writer = Writer {
            written: 0,
            max_bytes: 0,
            seen: BTreeSet::new(),
            paths: HashSet::new(),
            created: HashSet::new(),
            recovered: 0,
        };
        let dir = Path::new("out");
        let paths = ["a!x_y.pyc", "a!x_y.pyc", "A!X_Y.pyc", "manifest"]
            .map(|name| writer.unique(dir, name));
        assert_eq!(
            paths,
            ["a!x_y.pyc", "a!x_y~1.pyc", "A!X_Y~2.pyc", "manifest"].map(|n| dir.join(n))
        );
    }
}
