use super::*;

/// A deterministic shuffle of the 91 printable characters basE91 uses.
fn shuffled_alphabet(seed: u32) -> String {
    let mut chars: Vec<char> = (0x21u8..0x7f)
        .filter(|&b| b != b'\\' && b != b'\'' && b != b'-')
        .map(char::from)
        .collect();
    chars.truncate(BASE91_LEN);
    let mut state = seed;
    for i in (1..chars.len()).rev() {
        state = state.wrapping_mul(1_103_515_245).wrapping_add(12345);
        chars.swap(i, (state >> 8) as usize % (i + 1));
    }
    chars.into_iter().collect()
}

/// The reference basE91 encoder.
fn encode91(data: &[u8], alphabet: &str) -> String {
    let table: Vec<char> = alphabet.chars().collect();
    let (mut bits, mut count, mut out) = (0u32, 0u32, String::new());
    for &byte in data {
        bits |= u32::from(byte) << count;
        count += 8;
        if count > 13 {
            let mut v = bits & 8191;
            if v > 88 {
                bits >>= 13;
                count -= 13;
            } else {
                v = bits & 16383;
                bits >>= 14;
                count -= 14;
            }
            out.push(table[(v % 91) as usize]);
            out.push(table[(v / 91) as usize]);
        }
    }
    if count > 0 {
        out.push(table[(bits % 91) as usize]);
        if count > 7 || bits > 90 {
            out.push(table[(bits / 91) as usize]);
        }
    }
    out
}

/// `LZString.compressToUTF16`, ported from the reference implementation.
fn compress_utf16(input: &str) -> String {
    use std::collections::{HashMap, HashSet};
    struct Writer {
        data: Vec<u32>,
        value: u32,
        position: u32,
    }
    impl Writer {
        fn bits(&mut self, mut v: u32, n: u32) {
            for _ in 0..n {
                self.value = (self.value << 1) | (v & 1);
                v >>= 1;
                if self.position == 14 {
                    self.position = 0;
                    self.data.push(self.value);
                    self.value = 0;
                } else {
                    self.position += 1;
                }
            }
        }
    }
    let mut out = Writer {
        data: Vec::new(),
        value: 0,
        position: 0,
    };
    let mut dictionary: HashMap<String, u32> = HashMap::new();
    let mut to_create: HashSet<String> = HashSet::new();
    let (mut w, mut enlarge, mut dict_size, mut num_bits) = (String::new(), 2u32, 3u32, 2u32);
    let write_w = |w: &str,
                   dictionary: &HashMap<String, u32>,
                   to_create: &mut HashSet<String>,
                   enlarge: &mut u32,
                   num_bits: &mut u32,
                   out: &mut Writer| {
        if to_create.remove(w) {
            let code = w.chars().next().unwrap() as u32;
            if code < 256 {
                out.bits(0, *num_bits);
                out.bits(code, 8);
            } else {
                out.bits(1, *num_bits);
                out.bits(code, 16);
            }
            *enlarge -= 1;
            if *enlarge == 0 {
                *enlarge = 1 << *num_bits;
                *num_bits += 1;
            }
        } else {
            out.bits(dictionary[w], *num_bits);
        }
        *enlarge -= 1;
        if *enlarge == 0 {
            *enlarge = 1 << *num_bits;
            *num_bits += 1;
        }
    };
    for c in input.chars() {
        let cs = c.to_string();
        if !dictionary.contains_key(&cs) {
            dictionary.insert(cs.clone(), dict_size);
            dict_size += 1;
            to_create.insert(cs.clone());
        }
        let wc = format!("{w}{c}");
        if dictionary.contains_key(&wc) {
            w = wc;
        } else {
            write_w(
                &w,
                &dictionary,
                &mut to_create,
                &mut enlarge,
                &mut num_bits,
                &mut out,
            );
            dictionary.insert(wc, dict_size);
            dict_size += 1;
            w = cs;
        }
    }
    if !w.is_empty() {
        write_w(
            &w,
            &dictionary,
            &mut to_create,
            &mut enlarge,
            &mut num_bits,
            &mut out,
        );
    }
    out.bits(2, num_bits);
    loop {
        out.value <<= 1;
        if out.position == 14 {
            out.data.push(out.value);
            break;
        }
        out.position += 1;
    }
    out.data
        .into_iter()
        .map(|unit| char::from_u32(unit + 32).unwrap())
        .collect()
}

const SECRETS: &[&str] = &[
    "\\Local State",
    "\\Login Data",
    "os_crypt",
    "encrypted_key",
    "SELECT origin_url, username_value, password_value FROM logins",
    "discord_desktop_core",
    "https://discord.com/api/webhooks/",
    "taskkill /F /IM chrome.exe",
    "child_process",
];

/// A js-confuser-shaped String Concealing output: the decoder runtime, the
/// alphabet literal, encoded literals and a few decoy identifiers.
fn concealed(alphabet: &str) -> String {
    let mut out = String::from(
        "function utf8ArrayToStr(a){return String.fromCharCode.apply(null,a)}\n\
         function __p_decode(str){var table=ALPHABET,raw=''+(str||''),len=raw.length,ret=[],b=0,n=0,v=-1;\
         for(var i=0;i<len;i++){var p=table.indexOf(raw[i]);if(p===-1)continue;if(v<0){v=p}else{v+=p*91;b|=v<<n;\
         n+=(v&8191)>88?13:14;do{ret.push(b&0xff);b>>=8;n-=8}while(n>7);v=-1}}\
         if(v>-1){ret.push((b|v<<n)&0xff)}return utf8ArrayToStr(ret)}\n",
    )
    .replace("ALPHABET", &serde_json::to_string(alphabet).unwrap());
    out.push_str("var __p_array=[");
    for secret in SECRETS {
        out.push_str(&serde_json::to_string(&encode91(secret.as_bytes(), alphabet)).unwrap());
        out.push(',');
    }
    out.push_str("\"Zk3Qa9Lm2Pq7Xw\",\"length\"];\n");
    out.push_str(&"/* padding */ var x = 1;\n".repeat(40));
    out
}

#[test]
fn base91_matches_the_reference_encoder() {
    let alphabet = shuffled_alphabet(7);
    let table = super::alphabet(&alphabet).unwrap();
    for text in SECRETS {
        let encoded = encode91(text.as_bytes(), &alphabet);
        assert_eq!(base91(encoded.as_bytes(), &table), text.as_bytes());
    }
}

#[test]
fn recovers_concealed_strings_without_running_code() {
    let alphabet = shuffled_alphabet(1);
    let found = recover(concealed(&alphabet).as_bytes()).expect("concealed strings");
    for secret in SECRETS {
        let line = serde_json::to_string(secret).unwrap();
        assert!(
            found.source.contains(&line),
            "{secret} missing: {}",
            found.source
        );
    }
    // The decoy identifier is not reported as text.
    assert!(!found.source.contains("Zk3Qa9Lm2Pq7Xw"));
    // Deterministic.
    assert_eq!(recover(concealed(&alphabet).as_bytes()), Some(found));
}

#[test]
fn picks_the_alphabet_each_literal_was_encoded_with() {
    let (first, second) = (shuffled_alphabet(3), shuffled_alphabet(11));
    let mut source = concealed(&first);
    source.push_str(&format!(
        "var other={};var more=[{}];",
        serde_json::to_string(&second).unwrap(),
        serde_json::to_string(&encode91(b"\\Network\\Cookies", &second)).unwrap()
    ));
    let found = recover(source.as_bytes()).unwrap();
    assert!(found.source.contains(r#""\\Network\\Cookies""#));
}

#[test]
fn recovers_compressed_strings() {
    let alphabet = shuffled_alphabet(5);
    let joined: Vec<String> = SECRETS
        .iter()
        .map(|s| encode91(s.as_bytes(), &alphabet))
        .chain(["require".into(), "aes-256-gcm".into()])
        .collect();
    let blob = compress_utf16(&joined.join("|"));
    let mut budget = MAX_LZ_OUTPUT;
    assert_eq!(
        decompress_utf16(&blob, &mut budget).as_deref(),
        Some(joined.join("|").as_str())
    );
    let source = format!(
        "var LZString={{decompressFromUTF16:function(s){{return s}}}};\nvar a={};\nvar b={};\nvar c=LZString.decompressFromUTF16(b).split('|');\n{}",
        serde_json::to_string(&alphabet).unwrap(),
        serde_json::to_string(&blob).unwrap(),
        "// pad\n".repeat(200)
    );
    let found = recover(source.as_bytes()).expect("compressed strings");
    assert!(found.source.contains(r#""\\Login Data""#));
    assert!(found.source.contains(r#""aes-256-gcm""#));
}

#[test]
fn ignores_sources_without_the_runtime_or_readable_output() {
    // A basE91 library with its standard alphabet and nothing encoded.
    let library = format!(
        "var table={};function decode(s){{n+=(v&8191)>88?13:14}}\n{}",
        serde_json::to_string(&shuffled_alphabet(9)).unwrap(),
        "var y = 'hello world';\n".repeat(100)
    );
    assert_eq!(recover(library.as_bytes()), None);
    // Neither the runtime's mask nor an alphabet literal: nothing is lexed.
    let alphabet = shuffled_alphabet(1);
    let literal = serde_json::to_string(&alphabet).unwrap();
    let plain = concealed(&alphabet)
        .replace("8191", "8190")
        .replace(&literal, "\"\"");
    assert_eq!(recover(plain.as_bytes()), None);
    assert_eq!(recover(b"short"), None);
}

#[test]
fn recovers_a_decoder_that_hides_its_mask() {
    // The `8191` mask computed at run time: the alphabet literal alone
    // marks the runtime.
    let alphabet = shuffled_alphabet(1);
    let hidden = concealed(&alphabet).replace("8191", "(8192-1)");
    let found = recover(hidden.as_bytes()).expect("alphabet literal recognised");
    assert_eq!(found.decoded, SECRETS.len());
    for secret in SECRETS {
        let quoted = serde_json::to_string(secret).unwrap();
        assert!(found.source.contains(&quoted), "missing {quoted}");
    }
}

#[test]
fn survives_truncated_and_garbage_input() {
    let alphabet = shuffled_alphabet(2);
    let mut source = concealed(&alphabet);
    let blob = compress_utf16(&SECRETS.join("|"));
    source.push_str(&format!(
        "var LZ='decompressFromUTF16';var z={};",
        serde_json::to_string(&blob).unwrap()
    ));
    let bytes = source.as_bytes();
    for end in (0..bytes.len()).step_by(7) {
        let _ = recover(&bytes[..end]);
    }
    let mut state = 0x2545_f491u32;
    let mut garbage = bytes.to_vec();
    for _ in 0..200 {
        state ^= state << 13;
        state ^= state >> 17;
        state ^= state << 5;
        let at = state as usize % garbage.len();
        garbage[at] = (state >> 24) as u8;
        let _ = recover(&garbage);
    }
    // Corrupted LZString units fail closed.
    let units: Vec<u32> = (0..400u32)
        .map(|i| i.wrapping_mul(2_654_435_761) >> 17)
        .collect();
    let mut budget = MAX_LZ_OUTPUT;
    let _ = lz_decompress(&units, 16384, &mut budget);
}

/// Throughput on real files: `UNPACK_BENCH=a.js:b.js cargo test --release
/// --lib js_confuser::tests::timing -- --ignored --nocapture`.
#[test]
#[ignore = "timing; needs UNPACK_BENCH"]
fn timing() {
    let Ok(paths) = std::env::var("UNPACK_BENCH") else {
        return;
    };
    for path in paths.split(':') {
        let data = std::fs::read(path).unwrap();
        let rounds = 5;
        let start = std::time::Instant::now();
        let mut fired = false;
        for _ in 0..rounds {
            fired = recover(&data).is_some();
        }
        let secs = start.elapsed().as_secs_f64() / f64::from(rounds);
        println!(
            "{path}: {} bytes, {:.2} ms, {:.0} MiB/s, fired={fired}",
            data.len(),
            secs * 1e3,
            data.len() as f64 / secs / 1_048_576.0
        );
    }
}

/// Diagnostics on a real file: `UNPACK_DIAG=a.js cargo test --release --lib
/// js_confuser::tests::diagnose -- --ignored --nocapture`.
#[test]
#[ignore = "diagnostics; needs UNPACK_DIAG"]
fn diagnose() {
    let Ok(path) = std::env::var("UNPACK_DIAG") else {
        return;
    };
    let data = std::fs::read(&path).unwrap();
    let text = std::str::from_utf8(&data).unwrap();
    let start = std::time::Instant::now();
    let lexed = lex::lex(text, 8_000_000);
    println!(
        "lex: {:?} tokens in {:?}",
        lexed.as_ref().map(|l| l.tokens.len()),
        start.elapsed()
    );
    if let Some(l) = &lexed {
        let mut big: Vec<_> = l
            .tokens
            .iter()
            .map(|t| (t.end - t.start, t.start, t.kind))
            .collect();
        big.sort_unstable_by_key(|a| std::cmp::Reverse((a.0, a.1)));
        println!("largest tokens {:?}", &big[..big.len().min(5)]);
    }
    println!("{}", reduce::describe(text));
    let start = std::time::Instant::now();
    let reduced = reduce::reduce(text);
    println!(
        "reduce: {:?} in {:?}",
        reduced
            .as_ref()
            .map(|r| (r.source.len(), r.decoded, r.strings.len())),
        start.elapsed()
    );
    let lits = literals(text);
    let pieces: Vec<(String, bool)> = lits.iter().map(|l| (l.clone(), false)).collect();
    let alpha = alphabets(&pieces);
    println!("literals {} alphabets {}", lits.len(), alpha.len());
    if let Some(a) = alpha.first() {
        let mut work = usize::MAX;
        let n = pieces
            .iter()
            .filter(|(p, _)| decode_any(p, std::slice::from_ref(a), &mut work).is_some())
            .count();
        println!("decodable under first alphabet: {n}");
    }
    for (piece, decoded) in &pieces {
        if piece.len() > 100_000 {
            println!("long literal {} decoded={decoded} program={}", piece.len(), looks_like_program(piece));
        }
    }
    let found = recover(&data);
    println!(
        "recover: {:?}",
        found
            .as_ref()
            .map(|f| (f.source.len(), f.decoded, f.programs.len()))
    );
    if let Ok(out) = std::env::var("UNPACK_DIAG_OUT")
        && let Some(found) = found
    {
        std::fs::write(out, found.source).unwrap();
    }
}
