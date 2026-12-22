//! Recover the strings js-confuser conceals.
//!
//! js-confuser's String Concealing encodes each literal with basE91 under a
//! shuffled 91-character alphabet that the output carries as a literal of
//! its own; String Compression joins the literals with `|` and stores them as
//! one `LZString.compressToUTF16` blob. Both leave a fixed runtime behind: the
//! basE91 decoder's `8191`/`88` constants and LZString's
//! `decompressFromUTF16`. This module looks for those markers with a few
//! substring scans, then lexes the literals once, decodes the blobs and every
//! literal its alphabet can decode, and reports the readable results as a
//! JavaScript array. No JavaScript is executed and no control flow is
//! resolved, so the strings come out in source order, not in use order.
//!
//! Where the decoder, its tables and its accessors can be told apart by
//! shape, the `reduce` module also rewrites the program with every
//! constant accessor call replaced by the string it returns, so the result
//! reads as code. [`function_bodies`] recovers programs hidden in a
//! constant `Function("…")` body, and [`layers`] stacks all of these with
//! the obfuscator.io table reduction, so a program wrapped in several of
//! them comes out in full.
use memchr::memmem;
use std::collections::{HashSet, VecDeque};

mod lex;
mod reduce;
mod wrapper;
pub use wrapper::{FunctionBody, function_bodies};

/// Largest source scanned. Electron stealer bundles reach ~12 MiB.
const MAX_SOURCE: usize = 32 * 1024 * 1024;
/// Smallest source worth scanning: the LZString runtime alone is ~4 KiB.
const MIN_SOURCE: usize = 1024;
const MAX_LITERALS: usize = 262_144;
const MAX_ALPHABETS: usize = 256;
/// Characters decoded across all alphabet trials.
const MAX_WORK: usize = 64 * 1024 * 1024;
/// Characters an LZString blob may expand to.
const MAX_LZ_OUTPUT: usize = 16 * 1024 * 1024;
/// Strings taken from one LZString blob. A blob of a few kilobytes expands to
/// millions of separators, and each piece costs far more than its bytes.
const MAX_BLOB_PIECES: usize = 1 << 20;
const MAX_OUTPUT: usize = 4 * 1024 * 1024;
/// Readable recovered strings needed before anything is reported.
const MIN_READABLE: usize = 8;
const BASE91_LEN: usize = 91;
/// Smallest decoded string treated as an embedded program.
const MIN_PROGRAM: usize = 1024;
const MAX_PROGRAMS: usize = 8;

/// Strings recovered from a js-confuser output.
#[derive(Debug, PartialEq, Eq)]
pub struct Recovered {
    /// The program with its concealed constants put back, when they could
    /// be (see the `reduce` module), followed by a JavaScript array literal of the
    /// recovered strings, one per line.
    pub source: String,
    /// How many strings came from a basE91 alphabet or an LZString or LZW
    /// blob.
    pub decoded: usize,
    /// Decoded strings that are themselves programs, for a caller to
    /// de-obfuscate in turn.
    pub programs: Vec<String>,
}

/// The strings js-confuser concealed in `source`, or `None` when its runtime
/// is absent or decoding yields too little readable text.
pub fn recover(source: &[u8]) -> Option<Recovered> {
    recover_within(source, &mut reduce::Budget::default())
}

/// [`recover`], drawing the interpreter's work from `budget`.
fn recover_within(source: &[u8], budget: &mut reduce::Budget) -> Option<Recovered> {
    if !(MIN_SOURCE..=MAX_SOURCE).contains(&source.len()) {
        return None;
    }
    let lz = memmem::find(source, b"decompressFromUTF16").is_some();
    // basE91 needs its alphabet as a literal (a shuffled 91-character set);
    // the decoder's `8191`/`88` constants alone are in every Unicode table.
    if !lz && !has_lzw_runtime(source) && !has_alphabet_literal(source) {
        return None;
    }
    let source = std::str::from_utf8(source).ok()?;
    // One tokenization serves both readings. The tokenizer knows regular
    // expressions and templates, so a quote in one cannot shift every
    // literal after it; the plain scan is the fallback for a source that
    // does not tokenize.
    let lexed = lex::lex(source, reduce::MAX_TOKENS);
    let mut literals = lexed.as_ref().map_or_else(
        || literals(source),
        |lx| (0..lx.tokens.len()).filter_map(|i| lx.string(i)).collect(),
    );
    let reduction = lexed.and_then(|lexed| reduce::reduce_within(lexed, budget));
    literals.truncate(MAX_LITERALS);
    let mut pieces: Vec<(String, bool)> = Vec::with_capacity(literals.len());
    let mut lz_budget = MAX_LZ_OUTPUT;
    for literal in literals {
        if lz && looks_utf16_compressed(&literal) {
            if let Some(text) = decompress_utf16(&literal, &mut lz_budget) {
                // A piece of one character is never reported.
                pieces.extend(
                    text.split('|')
                        .filter(|piece| piece.len() > 1)
                        .take(MAX_BLOB_PIECES)
                        .map(|piece| (piece.to_string(), true)),
                );
                continue;
            }
        }
        pieces.push((literal, false));
    }
    if let Some(reduction) = &reduction {
        pieces.extend(reduction.strings.iter().map(|s| (s.clone(), true)));
    }
    let mut programs = Vec::new();
    let alphabets = alphabets(&pieces);
    let mut work = MAX_WORK;
    let mut seen = HashSet::new();
    let mut lines = Vec::new();
    let (mut decoded, mut readable, mut size) = (0, 0, 0);
    for (piece, from_blob) in pieces {
        // A blob's pieces are decoded already; a plain literal counts only
        // if an alphabet decodes it.
        let text = match decode_any(&piece, &alphabets, &mut work) {
            Some(text) => text,
            None if from_blob => piece,
            None => continue,
        };
        if text.chars().nth(1).is_none() || !seen.insert(text.clone()) {
            continue;
        }
        decoded += 1;
        if programs.len() < MAX_PROGRAMS && text.len() >= MIN_PROGRAM && looks_like_program(&text) {
            programs.push(text.clone());
        }
        if !readable_text(&text) {
            continue;
        }
        readable += 1;
        let line = serde_json::to_string(&text).ok()?;
        size += line.len() + 2;
        if size > MAX_OUTPUT {
            break;
        }
        lines.push(line);
    }
    if readable < MIN_READABLE && reduction.is_none() {
        return None;
    }
    let mut out = String::new();
    if let Some(reduction) = &reduction {
        out.push_str("// js-confuser constants put back, recovered statically\n");
        out.push_str(&reduction.source);
        out.push_str("\n;\n");
        decoded += reduction.decoded;
    }
    out.push_str("// strings js-confuser concealed, recovered statically\n[\n");
    for line in lines {
        out.push_str(&line);
        out.push_str(",\n");
    }
    out.push_str("]\n");
    Some(Recovered {
        source: out,
        decoded,
        programs,
    })
}

/// A string literal of 91 distinct printable characters: a basE91 alphabet
/// whose decoder hides its `8191` mask behind arithmetic. The scan is linear:
/// when a quote has no close before some position, no later quote of its kind
/// up to there has one either, since the failed scan passed over each as an
/// escaped character and read on just as a scan from that quote would.
fn has_alphabet_literal(source: &[u8]) -> bool {
    const MAX_RAW: usize = BASE91_LEN * 6 + 2;
    // Where the last failed scan for `"`, `'` and a backtick stopped.
    let mut unclosed = [0usize; 3];
    let mut i = 0;
    while let Some(n) = source
        .get(i..)
        .and_then(|rest| memchr::memchr3(b'"', b'\'', b'`', rest))
    {
        let start = i + n;
        let quote = source.get(start).copied().unwrap_or(b'"');
        let [double, single, template] = &mut unclosed;
        let unclosed_until = match quote {
            b'"' => double,
            b'\'' => single,
            _ => template,
        };
        i = start + 1;
        if start < *unclosed_until {
            continue;
        }
        let end = if quote == b'`' {
            // Skip a template whole, so its quotes do not pair with others.
            template_close(source, start + 1).ok_or(source.len())
        } else {
            lex::string_end(source, start, quote)
        };
        let end = match end {
            Ok(end) => end,
            Err(stop) => {
                *unclosed_until = stop;
                continue;
            }
        };
        let raw = end - start - 2;
        if quote != b'`'
            && (BASE91_LEN..=MAX_RAW).contains(&raw)
            && let Some(body) = source.get(start + 1..end - 1)
            && let Ok(body) = std::str::from_utf8(body)
            && alphabet(&crate::script::decode_escapes(body)).is_some()
        {
            return true;
        }
        i = end;
    }
    false
}

/// The index after the backtick closing a template body that starts at `i`.
fn template_close(source: &[u8], mut i: usize) -> Option<usize> {
    loop {
        let n = memchr::memchr2(b'`', b'\\', source.get(i..)?)?;
        i += n;
        if source.get(i) == Some(&b'\\') {
            i += 2;
        } else {
            return Some(i + 1);
        }
    }
}

/// js-confuser's LZW String Compression runtime ends its decompressor with
/// `out.join("").split("|")`.
fn has_lzw_runtime(source: &[u8]) -> bool {
    [&b"join('').split("[..], b"join(\"\").split("]
        .iter()
        .any(|marker| memmem::find(source, marker).is_some())
}

/// Statements and calls in a proportion text does not have.
fn looks_like_program(text: &str) -> bool {
    let head = text.get(..text.len().min(64)).unwrap_or(text);
    let keyword = [
        "var ",
        "let ",
        "const ",
        "function",
        "(function",
        "!function",
        "\"use strict",
    ]
    .iter()
    .any(|k| head.trim_start().starts_with(k));
    let punctuation = text
        .bytes()
        .filter(|b| matches!(b, b';' | b'(' | b'{' | b'='))
        .count();
    keyword && punctuation * 40 >= text.len()
}

/// One layer the JavaScript de-obfuscators recovered.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Layer {
    /// The method that produced this layer: `js-function-body`,
    /// `js-confuser-strings`, `js-confuser-program` or
    /// `js-constant-string-table`.
    pub method: &'static str,
    /// Every method from the original source to this layer, outermost
    /// first; the last is [`Layer::method`].
    pub chain: Vec<&'static str>,
    /// Where the layer starts in its parent, when a method knows.
    pub offset: usize,
    /// The recovered source.
    pub text: String,
}

/// Layers stacked deeper than this are not recovered.
const MAX_DEPTH: usize = 4;
const MAX_LAYERS: usize = 16;
/// Bytes of layers recovered from one source.
const MAX_LAYER_BYTES: usize = 96 * 1024 * 1024;

/// Every layer the JavaScript de-obfuscators recover from `source`, applied
/// in turn to each other's output: a `Function` body is unwrapped, an
/// obfuscator.io table reduced, js-confuser constants put back, and a
/// program found among the decoded strings recovered again, up to
/// four layers deep. `string_table` is the caller's own
/// [`crate::js_string_table::decode`] of `source`, if it made one: it is
/// not reported again, only built on.
pub fn layers(source: &str, string_table: Option<&str>) -> Vec<Layer> {
    // Every layer draws on one interpreter budget: a source can carry many
    // layers, each able to spend all of its own.
    let mut stack = Stack::default();
    stack.seen.insert(fingerprint(source));
    // The root: its table reduction, when the caller made one, replaces it
    // and is recovered from without being reported again.
    if let Some(table) = string_table {
        if stack.seen.insert(fingerprint(table)) {
            stack.queue.push_back(Pending {
                text: table.to_string(),
                chain: vec!["js-constant-string-table"],
                reduced: false,
            });
        }
    } else {
        stack.confuser(source, &[]);
        stack.bodies(source, &[]);
    }
    while let Some(item) = stack.queue.pop_front() {
        // Reduced output has nothing left for either reduction to find.
        if !item.reduced {
            match string_table_of(&item.text) {
                Some(table) => {
                    stack.emit(&item.chain, "js-constant-string-table", 0, table, false);
                }
                None => stack.confuser(&item.text, &item.chain),
            }
        }
        stack.bodies(&item.text, &item.chain);
    }
    stack.out
}

/// A layer waiting to be de-obfuscated in turn.
struct Pending {
    text: String,
    chain: Vec<&'static str>,
    /// Already js-confuser output: only its `Function` bodies remain.
    reduced: bool,
}

#[derive(Default)]
struct Stack {
    out: Vec<Layer>,
    queue: VecDeque<Pending>,
    seen: HashSet<u64>,
    bytes: usize,
    budget: reduce::Budget,
}

impl Stack {
    /// Recover the js-confuser constants of `text` and the programs among
    /// its decoded strings.
    fn confuser(&mut self, text: &str, chain: &[&'static str]) {
        if let Some(found) = recover_within(text.as_bytes(), &mut self.budget) {
            self.emit(chain, "js-confuser-strings", 0, found.source, true);
            for program in found.programs {
                self.emit(chain, "js-confuser-program", 0, program, false);
            }
        }
    }

    fn bodies(&mut self, text: &str, chain: &[&'static str]) {
        for body in function_bodies(text) {
            self.emit(chain, "js-function-body", body.offset, body.text, false);
        }
    }

    fn emit(
        &mut self,
        parent: &[&'static str],
        method: &'static str,
        offset: usize,
        text: String,
        reduced: bool,
    ) {
        if self.out.len() >= MAX_LAYERS
            || self.bytes + text.len() > MAX_LAYER_BYTES
            || !self.seen.insert(fingerprint(&text))
        {
            return;
        }
        self.bytes += text.len();
        let mut chain = parent.to_vec();
        chain.push(method);
        if chain.len() < MAX_DEPTH {
            self.queue.push_back(Pending {
                text: text.clone(),
                chain: chain.clone(),
                reduced,
            });
        }
        self.out.push(Layer {
            method,
            chain,
            offset,
            text,
        });
    }
}

fn fingerprint(text: &str) -> u64 {
    use std::hash::{Hash, Hasher};
    let mut hasher = std::collections::hash_map::DefaultHasher::new();
    text.hash(&mut hasher);
    hasher.finish()
}

/// The obfuscator.io table reduction of a recovered layer, parsed here
/// because no caller has a tree for it.
fn string_table_of(text: &str) -> Option<String> {
    if !crate::js_string_table::worth_parsing(text) {
        return None;
    }
    let tree = crate::script::javascript(text)?;
    crate::js_string_table::decode(text, &tree)
}

/// String, and template literal bodies in source order, escapes decoded.
/// A literal broken by a raw newline, or one past the end of the source, is
/// dropped; a regex literal containing a quote can desynchronize the lexer,
/// which costs recall but never correctness of what is decoded.
fn literals(source: &str) -> Vec<String> {
    let bytes = source.as_bytes();
    let mut out = Vec::new();
    let mut i = 0;
    while let Some(&c) = bytes.get(i) {
        match c {
            b'"' | b'\'' | b'`' => {
                let start = i + 1;
                let mut j = start;
                let mut closed = false;
                while let Some(&d) = bytes.get(j) {
                    if d == b'\\' {
                        j += 2;
                        continue;
                    }
                    if d == c {
                        closed = true;
                        break;
                    }
                    if d == b'\n' && c != b'`' {
                        break;
                    }
                    j += 1;
                }
                if closed && let Some(body) = source.get(start..j) {
                    out.push(crate::script::decode_escapes(body));
                    if out.len() >= MAX_LITERALS {
                        break;
                    }
                }
                i = j + 1;
            }
            b'/' if bytes.get(i + 1) == Some(&b'/') => {
                i = memchr::memchr(b'\n', bytes.get(i..).unwrap_or_default())
                    .map_or(bytes.len(), |n| i + n);
            }
            b'/' if bytes.get(i + 1) == Some(&b'*') => {
                i = memmem::find(bytes.get(i + 2..).unwrap_or_default(), b"*/")
                    .map_or(bytes.len(), |n| i + 2 + n + 2);
            }
            _ => i += 1,
        }
    }
    out
}

/// A basE91 alphabet: an index for each of 91 distinct printable ASCII
/// characters, and the set of those characters as a bit mask.
struct Alphabet {
    index: [u8; 128],
    mask: u128,
}

fn alphabet(text: &str) -> Option<Alphabet> {
    if text.len() != BASE91_LEN {
        return None;
    }
    let mut index = [u8::MAX; 128];
    let mut mask = 0u128;
    for (position, byte) in text.bytes().enumerate() {
        if !(0x20..0x7f).contains(&byte) || mask & (1 << byte) != 0 {
            return None;
        }
        mask |= 1 << byte;
        *index.get_mut(usize::from(byte))? = u8::try_from(position).ok()?;
    }
    Some(Alphabet { index, mask })
}

fn alphabets(pieces: &[(String, bool)]) -> Vec<Alphabet> {
    let mut seen = HashSet::new();
    pieces
        .iter()
        .filter(|(text, _)| text.len() == BASE91_LEN && seen.insert(text.as_str()))
        .filter_map(|(text, _)| alphabet(text))
        .take(MAX_ALPHABETS)
        .collect()
}

fn ascii_mask(text: &str) -> Option<u128> {
    text.bytes()
        .try_fold(0u128, |mask, b| (b < 0x80).then(|| mask | (1 << b)))
}

/// The most readable decoding of `text` under any alphabet that covers it.
/// A long literal is scored on its first `PROBE` characters under each
/// alphabet and decoded in full only under the best, so a megabyte-sized
/// concealed stage costs one decode, not one per alphabet.
fn decode_any(text: &str, alphabets: &[Alphabet], work: &mut usize) -> Option<String> {
    const PROBE: usize = 8192;
    if text.len() < 2 || text.len() == BASE91_LEN || alphabets.is_empty() {
        return None;
    }
    let mask = ascii_mask(text)?;
    let probe = text.get(..text.len().min(PROBE))?;
    let mut best: Option<(u32, &Alphabet, String)> = None;
    for alphabet in alphabets.iter().filter(|a| a.mask & mask == mask) {
        *work = work.checked_sub(probe.len())?;
        let Ok(decoded) = String::from_utf8(base91(probe.as_bytes(), alphabet)) else {
            continue;
        };
        let score = printable_permille(&decoded);
        if score >= 980 && best.as_ref().is_none_or(|(s, _, _)| score > *s) {
            best = Some((score, alphabet, decoded));
        }
    }
    let (_, alphabet, decoded) = best?;
    if probe.len() == text.len() {
        return Some(decoded);
    }
    *work = work.checked_sub(text.len())?;
    String::from_utf8(base91(text.as_bytes(), alphabet)).ok()
}

/// basE91 decoding, as in js-confuser's runtime and the reference decoder.
fn base91(text: &[u8], alphabet: &Alphabet) -> Vec<u8> {
    let mut out = Vec::with_capacity(text.len() * 13 / 16 + 1);
    let (mut bits, mut count, mut value): (u32, u32, Option<u32>) = (0, 0, None);
    for &byte in text {
        let Some(&digit) = alphabet.index.get(usize::from(byte)) else {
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
    out
}

/// Printable ASCII and common whitespace, in thousandths of the characters.
fn printable_permille(text: &str) -> u32 {
    let (mut good, mut total) = (0u32, 0u32);
    for c in text.chars() {
        total += 1;
        if (' '..='~').contains(&c) || matches!(c, '\n' | '\r' | '\t') {
            good += 1;
        }
    }
    (good * 1000).checked_div(total).unwrap_or(0)
}

/// Text a person would read: not a random identifier js-confuser emits as a
/// decoy (mixed-case letters with digits and nothing else).
fn readable_text(text: &str) -> bool {
    let total = text.chars().count();
    if total < 4 || text.contains('\r') && !text.contains('\n') {
        return false;
    }
    // A wrong alphabet turns short literals into punctuation soup; text a
    // program uses is mostly letters, digits and spaces.
    let wordish = text
        .chars()
        .filter(|c| c.is_ascii_alphanumeric() || *c == ' ')
        .count();
    if wordish * 10 < total * 6 {
        return false;
    }
    // Short decodes under the wrong alphabet still pass the ratio; short
    // real strings are words and path pieces.
    if total < 6
        && !(text.chars().any(|c| c.is_ascii_lowercase())
            && text
                .chars()
                .all(|c| c.is_ascii_alphanumeric() || " ._-/\\".contains(c)))
    {
        return false;
    }
    let alnum = text.chars().all(|c| c.is_ascii_alphanumeric());
    let digit = text.chars().any(|c| c.is_ascii_digit());
    let upper = text.chars().any(|c| c.is_ascii_uppercase());
    let lower = text.chars().any(|c| c.is_ascii_lowercase());
    !(alnum && upper && lower && (digit || text.len() > 12))
}

/// `LZString.compressToUTF16` output: every unit is 32 plus a 15-bit value,
/// and enough of them sit above Latin-1 that this is not ordinary text.
fn looks_utf16_compressed(text: &str) -> bool {
    let mut total = 0usize;
    let mut wide = 0usize;
    for c in text.chars() {
        let code = u32::from(c);
        if !(0x20..0x20 + 0x8000).contains(&code) {
            return false;
        }
        total += 1;
        wide += usize::from(code > 0xff);
    }
    total >= 32 && wide * 3 >= total
}

/// `LZString.decompressFromUTF16`, bounded by `budget` output characters.
/// The interpreter hands this any string, so a unit below the 32 offset
/// fails rather than wraps.
fn decompress_utf16(text: &str, budget: &mut usize) -> Option<String> {
    let units = text
        .chars()
        .map(|c| u32::from(c).checked_sub(32))
        .collect::<Option<Vec<_>>>()?;
    lz_decompress(&units, 16384, budget)
}

/// The LZString core decompressor; `reset` is the top bit of an input unit.
fn lz_decompress(units: &[u32], reset: u32, budget: &mut usize) -> Option<String> {
    struct Bits<'a> {
        units: &'a [u32],
        value: u32,
        position: u32,
        index: usize,
        reset: u32,
    }
    impl Bits<'_> {
        fn read(&mut self, n: u32) -> Option<u32> {
            let mut out = 0u32;
            for power in 0..n {
                let bit = self.value & self.position;
                self.position >>= 1;
                if self.position == 0 {
                    self.position = self.reset;
                    self.value = *self.units.get(self.index)?;
                    self.index += 1;
                }
                if bit != 0 {
                    out |= 1 << power;
                }
            }
            Some(out)
        }
    }
    let mut bits = Bits {
        units,
        value: *units.first()?,
        position: reset,
        index: 1,
        reset,
    };
    // Every entry is a byte span of `result`, as in the LZW decoder, so
    // memory stays linear in the output (which `budget` bounds) rather than
    // one allocation per code. Codes 0-2 are control codes, never looked up.
    let mut dictionary: Vec<(usize, usize)> = vec![(0, 0); 3];
    let first = match bits.read(2)? {
        0 => char::from_u32(bits.read(8)?)?,
        1 => char::from_u32(bits.read(16)?)?,
        _ => return Some(String::new()),
    };
    let mut result = String::from(first);
    dictionary.push((0, first.len_utf8()));
    let mut w = (0, first.len_utf8());
    let (mut enlarge, mut num_bits) = (4u32, 3u32);
    loop {
        let code = bits.read(num_bits)?;
        let start = result.len();
        let lookup = match code {
            0 | 1 => {
                let c = char::from_u32(bits.read(if code == 0 { 8 } else { 16 })?)?;
                *budget = budget.checked_sub(c.len_utf8())?;
                result.push(c);
                dictionary.push((start, c.len_utf8()));
                enlarge = enlarge.checked_sub(1)?;
                None
            }
            2 => return Some(result),
            _ => Some(usize::try_from(code).ok()?),
        };
        if enlarge == 0 {
            enlarge = 1u32.checked_shl(num_bits)?;
            num_bits += 1;
        }
        if let Some(code) = lookup {
            let (from, len) = match dictionary.get(code) {
                Some(&span) => span,
                // The entry being defined: the previous phrase plus its own
                // first character.
                None if code == dictionary.len() => w,
                None => return None,
            };
            result.get(from..from + len)?;
            *budget = budget.checked_sub(len)?;
            result.extend_from_within(from..from + len);
            if code == dictionary.len() {
                let first = result.get(w.0..)?.chars().next()?.len_utf8();
                *budget = budget.checked_sub(first)?;
                result.extend_from_within(w.0..w.0 + first);
            }
        }
        // The previous phrase plus this one's first character: contiguous,
        // since this phrase was appended right after it.
        let first = result.get(start..)?.chars().next()?.len_utf8();
        dictionary.push((w.0, w.1 + first));
        enlarge = enlarge.checked_sub(1)?;
        w = (start, result.len() - start);
        if enlarge == 0 {
            enlarge = 1u32.checked_shl(num_bits)?;
            num_bits += 1;
        }
        if num_bits > 24 {
            return None;
        }
    }
}

#[cfg(test)]
#[allow(clippy::unwrap_used)]
mod tests;
