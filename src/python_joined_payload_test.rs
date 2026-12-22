use std::io::Write as _;

use super::*;

const PROGRAM: &str = "import os\nos.system('id')\n";

fn run(source: &str) -> Vec<Payload> {
    let tree = crate::script::python(source).expect("parses");
    decode(source, &tree)
}

fn zlib_b64(text: &str) -> String {
    let mut encoder = flate2::write::ZlibEncoder::new(Vec::new(), flate2::Compression::default());
    encoder.write_all(text.as_bytes()).unwrap();
    base64::engine::general_purpose::STANDARD.encode(encoder.finish().unwrap())
}

fn chunks(text: &str, size: usize) -> Vec<&str> {
    text.as_bytes()
        .chunks(size)
        .map(|c| std::str::from_utf8(c).unwrap())
        .collect()
}

fn one(source: &str) -> Payload {
    let found = run(source);
    let [payload] = found.as_slice() else {
        panic!("expected one payload, got {found:?}");
    };
    payload.clone()
}

#[test]
fn augmented_chunks_then_separate_decode_and_inflate() {
    let encoded = zlib_b64(&PROGRAM.repeat(20));
    let mut source = String::from("import zlib\nimport base64\n\nX = ''\n");
    for chunk in chunks(&encoded, 16) {
        source += &format!("X += '{chunk}'\n");
    }
    source += "\nX = base64.b64decode(X)\nX = zlib.decompress(X)\nif X:\n    exec(X)\n";
    let payload = one(&source);
    assert_eq!(payload.data, PROGRAM.repeat(20).as_bytes());
    assert_eq!(payload.chain, ["base64", "zlib"]);
    assert!(payload.text);
    assert!(payload.pieces >= 2);
    // The first piece, not the empty seed.
    assert!(source[payload.offset..].starts_with('\''));
    assert!(source[..payload.offset].ends_with("X += "));
}

#[test]
fn list_join_append_and_function_scope() {
    let encoded = base64::engine::general_purpose::STANDARD.encode(PROGRAM);
    let parts = chunks(&encoded, 8);
    let list = parts
        .iter()
        .map(|p| format!("'{p}'"))
        .collect::<Vec<_>>()
        .join(", ");
    // A list literal joined in the call.
    let direct = format!("import base64\nP = [{list}]\nexec(base64.b64decode(''.join(P)))\n");
    assert_eq!(one(&direct).data, PROGRAM.as_bytes());
    // A list grown with append inside a function, joined into a variable.
    let mut grown = String::from("from base64 import b64decode\ndef load():\n    parts = []\n");
    for part in &parts {
        grown += &format!("    parts.append(\"{part}\")\n");
    }
    grown += "    blob = \"\".join(parts)\n    return b64decode(blob.encode())\n";
    assert_eq!(one(&grown).data, PROGRAM.as_bytes());
    // A module-level binding read inside a function, built with `+`.
    let (a, b) = encoded.split_at(10);
    let global = format!(
        "import base64\nK = ('{a}'\n     + '{b}')\ndef run():\n    exec(base64.b64decode(K))\n"
    );
    assert_eq!(one(&global).data, PROGRAM.as_bytes());
    // Adjacent literals and extend.
    let adjacent = format!(
        "import base64\nL = ['{a}']\nL.extend(['{b}'])\nY = base64.b64decode(''.join(L))\n"
    );
    assert_eq!(one(&adjacent).data, PROGRAM.as_bytes());
    let implicit = format!("import base64\nY = base64.b64decode('{a}' '{b}')\n");
    assert_eq!(one(&implicit).data, PROGRAM.as_bytes());
}

#[test]
fn other_alphabets_and_containers() {
    let b32 = data_encoding::BASE32.encode(PROGRAM.as_bytes());
    let (a, b) = b32.split_at(16);
    let source = format!("import base64\nexec(base64.b32decode('{a}' + '{b}'))\n");
    let payload = one(&source);
    assert_eq!(payload.chain, ["base32"]);
    let mut gz = flate2::write::GzEncoder::new(Vec::new(), flate2::Compression::default());
    gz.write_all(PROGRAM.as_bytes()).unwrap();
    let encoded = base64::engine::general_purpose::STANDARD.encode(gz.finish().unwrap());
    let (a, b) = encoded.split_at(12);
    let source = format!(
        "import base64, gzip\nZ = '{a}'\nZ += '{b}'\nexec(gzip.decompress(base64.b64decode(Z)))\n"
    );
    assert_eq!(one(&source).chain, ["base64", "gzip"]);
}

/// The tail of the jeIlyfish typosquat's `_jellyfish.py` (PyPI, 2019):
/// fifteen `ZAUTHSS += '…'` chunks, then b64decode, zlib.decompress, exec.
#[test]
fn jeilyfish_regression() {
    let Some(source) = crate::test_corpus::script("script/jeilyfish-tail.py.zst") else {
        return;
    };
    let payload = one(&source);
    assert_eq!(payload.chain, ["base64", "zlib"]);
    assert_eq!(payload.pieces, 15);
    let text = String::from_utf8(payload.data).unwrap();
    assert!(text.contains("urlopen("), "{text}");
    assert!(text.contains("base64.b16decode"), "{text}");
    let outcome = crate::try_all(source.as_bytes(), &crate::Options::default());
    assert!(
        outcome
            .unpacked
            .iter()
            .any(|file| file.method == "python-joined-payload"),
        "{outcome:?}"
    );
}

#[test]
fn single_literals_and_unknown_pieces_yield_nothing() {
    let encoded = zlib_b64(PROGRAM);
    let (a, b) = encoded.split_at(10);
    for source in [
        // One literal: the string extractors' job.
        format!("import base64\nexec(base64.b64decode('{encoded}'))\nx = 1 + 2\n"),
        format!("import base64\nX = ''\nX += '{encoded}'\nbase64.b64decode(X)\n"),
        // A piece that is not a literal poisons the value.
        format!("import base64\nX = '{a}'\nX += input()\nX += '{b}'\nbase64.b64decode(X)\n"),
        format!("import base64\nX = '{a}'\nX = foo(X)\nX += '{b}'\nbase64.b64decode(X)\n"),
        // f-strings are not evaluated.
        format!("import base64\nX = f'{a}' + '{b}'\nbase64.b64decode(X)\n"),
        // Not base64 once joined; not text and no compression header.
        "import base64\nX = 'AAAA' + 'AAAA'\nbase64.b64decode(X)\n".to_owned(),
        "import base64\nX = 'not' + 'base64!'\nbase64.b64decode(X)\n".to_owned(),
        // Nothing to decode.
        "x = 'a' + 'b'\nprint(x)\n".to_owned(),
    ] {
        assert_eq!(run(&source), [], "{source}");
    }
}

#[test]
fn corrupt_compressed_stream_is_rejected() {
    let encoded = zlib_b64(&PROGRAM.repeat(10));
    let mut bytes = base64::engine::general_purpose::STANDARD
        .decode(&encoded)
        .unwrap();
    let last = bytes.len() - 1;
    bytes[last] ^= 0xff; // breaks the Adler-32
    let broken = base64::engine::general_purpose::STANDARD.encode(bytes);
    let (a, b) = broken.split_at(8);
    let source = format!("import base64\nX = '{a}' + '{b}'\nbase64.b64decode(X)\n");
    assert_eq!(run(&source), []);
}

#[test]
fn adversarial_growth_stays_bounded() {
    // Doubling `X += X`: stops at the value cap, no payload, no blow-up.
    let mut doubling = String::from("import base64\nX = 'QUFB' + 'QUFB'\n");
    doubling += &"X += X\n".repeat(64);
    doubling += "base64.b64decode(X)\n";
    let start = std::time::Instant::now();
    let _ = run(&doubling);
    // Quadratic copying: `X = X + 'a'` many times.
    let mut copying = String::from("import base64\nX = ''\n");
    copying += &"X = X + 'QUFBQUFBQUFBQUFBQUFBQUFBQUFB'\n".repeat(20_000);
    copying += &"base64.b64decode(X)\n".repeat(40);
    let _ = run(&copying);
    // Deep nesting.
    let deep = format!(
        "import base64\nX = {}'QQ=='{}\nbase64.b64decode(X + 'QQ==')\n",
        "(".repeat(500),
        ")".repeat(500)
    );
    let _ = run(&deep);
    assert!(start.elapsed().as_secs() < 10, "{:?}", start.elapsed());
}

#[test]
fn gate_needs_a_decoder_and_a_join() {
    assert!(!worth_parsing("x = 'a' + 'b'"));
    assert!(!worth_parsing("import base64\nbase64.b64decode(blob)\n"));
    assert!(!worth_parsing("base64.b64decode(blob)"));
    assert!(worth_parsing("X += 'a'\nbase64.b64decode(X)"));
    assert!(worth_parsing("b64decode(''.join(p))"));
}

/// Doubling a list of empty strings adds no text, only memory: forty
/// doublings ask for terabytes.
#[test]
fn doubled_lists_stay_bounded() {
    for grow in ["a.extend(a)\n", "a += a\n", "a = a + a\n"] {
        let source = format!("a = ['']\n{}b64decode(''.join(a))\n", grow.repeat(40));
        assert!(run(&source).is_empty(), "{grow}");
    }
}

/// The largest standard preset must fit in the xz decoder's memory limit.
#[test]
fn xz_payloads_decode_within_the_memory_limit() {
    let mut xz = xz2::write::XzEncoder::new(Vec::new(), 9);
    xz.write_all(PROGRAM.as_bytes()).unwrap();
    let encoded = base64::engine::general_purpose::STANDARD.encode(xz.finish().unwrap());
    let (head, tail) = encoded.split_at(40);
    let payload = one(&format!("X = '{head}'\nX += '{tail}'\nb64decode(X)\n"));
    assert_eq!(payload.data, PROGRAM.as_bytes());
    assert_eq!(payload.chain, ["base64", "xz"]);
}
