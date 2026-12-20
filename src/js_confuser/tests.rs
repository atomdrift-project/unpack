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
    // A control character is below the 32 offset: rejected, not wrapped.
    assert_eq!(decompress_utf16("\n\u{1}abc", &mut budget), None);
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

/// A js-confuser 2 program in the shape the samples use: a duplicate-literals
/// table behind a ternary index accessor, a basE91 decoder over a shuffled
/// alphabet, a cached `...rest` accessor, String Splitting, and uses of all
/// of them. Reducing it must put every concealed string back in place.
fn program(alphabet: &str) -> String {
    let encoded: Vec<String> = SECRETS
        .iter()
        .map(|s| serde_json::to_string(&encode91(s.as_bytes(), alphabet)).unwrap())
        .collect();
    let uses: String = (0..SECRETS.len())
        .map(|i| format!("sink(__p_get(__p_idx({})));\n", i as i64 - 83))
        .collect();
    format!(
        "var __p_dlr=[{dlr}];\n\
         function __p_idx(p){{return __p_dlr[p<-72?p- -83:p-11]}}\n\
         function __p_utf8(a){{return String.fromCharCode.apply(null,a)}}\n\
         function __p_decode(str){{var table={alphabet},raw=''+(str||''),len=raw.length,ret=[],b=0,n=0,v=-1;\
         for(var i=0;i<len;i++){{var p=table.indexOf(raw[i]);if(p===-1)continue;if(v<0){{v=p}}else{{v+=p*91;b|=v<<n;\
         n+=(v&8191)>88?13:14;do{{ret.push(b&0xff);b>>=8;n-=8}}while(n>7);v=-1}}}}\
         if(v>-1){{ret.push((b|v<<n)&0xff)}}return __p_utf8(ret)}}\n\
         function __p_get(...args){{args[\"length\"]=1;if(typeof __p_cache[args[0]]===\"undefined\"){{return __p_cache[args[0]]=__p_decode(__p_array[args[0]])}}return __p_cache[args[0]]}}\n\
         var __p_cache={{}},__p_array=[{array}];\n\
         {uses}var split=\"child_\"+\"process\";\n{pad}",
        dlr = (0..SECRETS.len())
            .map(|i| i.to_string())
            .collect::<Vec<_>>()
            .join(","),
        alphabet = serde_json::to_string(alphabet).unwrap(),
        array = encoded.join(","),
        pad = "/* padding */ var x = 1;\n".repeat(40),
    )
}

#[test]
fn reduces_accessor_calls_in_place() {
    let alphabet = shuffled_alphabet(4);
    let found = recover(program(&alphabet).as_bytes()).expect("reduced");
    for secret in SECRETS {
        let call = format!("sink({})", serde_json::to_string(secret).unwrap());
        assert!(
            found.source.contains(&call),
            "{call} missing:\n{}",
            found.source
        );
    }
    // String Splitting folded back.
    assert!(found.source.contains(r#"split="child_process""#));
    assert!(!found.source.contains("sink(__p_get"));
}

#[test]
fn index_accessor_arithmetic_is_evaluated() {
    // A shadowed copy of the accessor, local to a function, with its own
    // offsets: each call resolves against the binding in scope.
    let alphabet = shuffled_alphabet(6);
    let source = program(&alphabet).replace(
        "var split=",
        "function inner(){function __p_idx(q){return __p_dlr[q>5?q-6:q]}sink(__p_get(__p_idx(6)))}\nvar split=",
    );
    let found = recover(source.as_bytes()).expect("reduced");
    let first = serde_json::to_string(SECRETS[0]).unwrap();
    assert!(
        found.source.contains(&format!("}}sink({first})}}")),
        "{}",
        found.source
    );
}

#[test]
fn accessor_with_a_loop_fails_closed() {
    // The interpreter runs no loops: an accessor that spins is left alone,
    // quickly, and the literal list still carries the strings.
    let alphabet = shuffled_alphabet(4);
    let source = program(&alphabet).replace(
        "function __p_idx(p){return",
        "function __p_idx(p){for(;;){}return",
    );
    let start = std::time::Instant::now();
    let found = recover(source.as_bytes()).expect("literal list");
    assert!(start.elapsed() < std::time::Duration::from_secs(5));
    let secret = serde_json::to_string(SECRETS[1]).unwrap();
    assert!(!found.source.contains(&format!("sink({secret})")));
    assert!(found.source.contains(&secret));
}

#[test]
fn reduces_lzstring_tables_named_in_a_with_scope() {
    // Control-flow flattening keeps the split table on a scope object: no
    // declaration names it, only the assignment from the one blob.
    let words: Vec<String> = (0..80).map(|i| format!("word{i}")).collect();
    let mut joined = words.clone();
    joined[3] = "child_process".into();
    let blob = compress_utf16(&joined.join("|"));
    let source = format!(
        "var LZString={{decompressFromUTF16:function(s){{return s}}}};\n\
         function f(){{with(scope){{S=LZString.decompressFromUTF16(B);T=S.split(\"|\")}}}}\n\
         var B={};\nrequire(T[3]);\n{}",
        serde_json::to_string(&blob).unwrap(),
        "// pad\n".repeat(200)
    );
    let found = recover(source.as_bytes()).expect("reduced");
    assert!(
        found.source.contains(r#"require("child_process")"#),
        "{}",
        found.source
    );
}

#[test]
fn function_bodies_are_unwrapped() {
    let body = format!("var a=1;{}", "a+=1;".repeat(80));
    let quoted = serde_json::to_string(&body).unwrap();
    let source = format!(
        "x=Function({quoted})();y=new Function(\"p\",\"q\",{h}+{t});z=Function(\"return this\")();Function(v);myFunction({quoted});",
        h = serde_json::to_string(&body[..100]).unwrap(),
        t = serde_json::to_string(&body[100..]).unwrap(),
    );
    let bodies = function_bodies(&source);
    assert_eq!(bodies.len(), 2, "{bodies:?}");
    assert!(bodies.iter().all(|b| b.text == body));
    assert_eq!(bodies[0].offset, 2);
    // Unterminated, truncated and argument-free calls are skipped.
    for bad in [
        "Function(\"abc",
        "Function(",
        "Function()",
        "Function('a',",
        "Function('a'+)",
    ] {
        assert!(function_bodies(bad).is_empty(), "{bad}");
    }
}

#[test]
fn function_bodies_scan_is_linear_and_capped() {
    // Many calls, each with a body: at most MAX_BODIES are kept.
    let body = serde_json::to_string(&"q;".repeat(200)).unwrap();
    let source = format!("Function({body});").repeat(1000);
    assert_eq!(function_bodies(&source).len(), 16);
    // A megabyte of near-misses costs one pass.
    let misses = "Function(x)".repeat(100_000);
    let start = std::time::Instant::now();
    assert!(function_bodies(&misses).is_empty());
    assert!(start.elapsed() < std::time::Duration::from_secs(2));
}

#[test]
fn layers_stack_wrappers_and_strings_with_bounded_depth() {
    let alphabet = shuffled_alphabet(4);
    let inner = program(&alphabet);
    // Function(Function(Function(...(program)))) nested ten deep.
    let mut wrapped = inner.clone();
    for _ in 0..10 {
        wrapped = format!("Function({})();", serde_json::to_string(&wrapped).unwrap());
    }
    let deep = layers(&wrapped, None);
    assert!(!deep.is_empty() && deep.len() <= 16);
    // Depth is bounded: the program ten wrappers down is not reached.
    assert!(deep.iter().all(|l| l.chain.len() <= 4), "{deep:?}");
    // One wrapper: body, then its strings.
    let once = format!("Function({})();", serde_json::to_string(&inner).unwrap());
    let found = layers(&once, None);
    let chains: Vec<Vec<&str>> = found.iter().map(|l| l.chain.clone()).collect();
    assert_eq!(
        chains,
        vec![
            vec!["js-function-body"],
            vec!["js-function-body", "js-confuser-strings"]
        ]
    );
    let secret = serde_json::to_string(SECRETS[0]).unwrap();
    assert!(found[1].text.contains(&format!("sink({secret})")));
}

#[test]
fn layers_reduce_an_obfuscator_io_table_first() {
    // obfuscator.io outer layer over a js-confuser program: the caller's
    // table reduction is recovered from, not reported again.
    let alphabet = shuffled_alphabet(4);
    let inner = program(&alphabet);
    let found = layers("var _0x1=['a'];", Some(&inner));
    assert_eq!(found.len(), 1, "{found:?}");
    assert_eq!(
        found[0].chain,
        vec!["js-constant-string-table", "js-confuser-strings"]
    );
}

#[test]
fn reduce_survives_adversarial_input() {
    let alphabet = shuffled_alphabet(4);
    let source = program(&alphabet);
    let bytes = source.as_bytes();
    for end in (0..bytes.len()).step_by(11) {
        let _ = recover(&bytes[..end]);
        if let Ok(text) = std::str::from_utf8(&bytes[..end]) {
            let _ = layers(text, None);
        }
    }
    // Deep nesting and unbalanced brackets do not tokenize.
    let deep = format!("{}{}", "(".repeat(100_000), ")".repeat(100_000));
    let _ = lex::lex(&deep, reduce::MAX_TOKENS).and_then(reduce::reduce);
    assert!(lex::lex(&"[".repeat(10_000), reduce::MAX_TOKENS).is_none());
    // An accessor that recurses into itself hits the depth cap.
    let recursive = source.replace(
        "function __p_idx(p){return __p_dlr[",
        "function __p_idx(p){return __p_idx(p)+__p_dlr[",
    );
    let _ = recover(recursive.as_bytes());
    // Unterminated literals and comments.
    for tail in ["\"abc", "'abc", "`abc${", "/* abc", "/abc"] {
        let _ = recover(format!("{source}{tail}").as_bytes());
    }
}

#[test]
fn reduces_a_sample_excerpt() {
    // The table, decoder, cache and accessor of a js-confuser 2 stealer
    // (MSI-packed Electron app), followed by forty of its call sites:
    // `__p_rN9C_MAIN_STR(__p_3lGh_dlrArray[0x…])`, cached basE91 under a
    // shuffled alphabet behind a `...varMask` accessor.
    let Some(source) = crate::test_corpus::script("script/js-confuser-main-str-excerpt.js.zst")
    else {
        return;
    };
    let found = recover(source.as_bytes()).expect("reduced");
    for want in [
        r#"sink("create")"#,
        r#"sink("platfo")"#,
        r#"sink("modifi")"#,
    ] {
        assert!(found.source.contains(want), "{want} missing");
    }
    assert!(!found.source.contains("sink(__p_rN9C_MAIN_STR"));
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
        // The whole stacking driver: gates, `Function(` scan, tables.
        if let Ok(text) = std::str::from_utf8(&data) {
            let start = std::time::Instant::now();
            let found = layers(text, None).len();
            let secs = start.elapsed().as_secs_f64();
            println!(
                "  layers: {:.2} ms, {:.0} MiB/s, {found} layers",
                secs * 1e3,
                data.len() as f64 / secs / 1_048_576.0
            );
        }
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
    let reduced = lexed.and_then(reduce::reduce);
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
            println!(
                "long literal {} decoded={decoded} program={}",
                piece.len(),
                looks_like_program(piece)
            );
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

/// Fails if the work started at `started` was not cheap: generous enough for
/// a debug build on a loaded host, far below what a super-linear regression
/// costs on these inputs (minutes to hours).
#[track_caller]
fn assert_cheap(started: std::time::Instant) {
    let elapsed = started.elapsed();
    assert!(
        elapsed < std::time::Duration::from_secs(10),
        "took {elapsed:?}"
    );
}

#[test]
fn hostile_nesting_fails_closed() {
    // Each would recurse once per level; unbounded, they overflow the stack
    // and abort the process.
    let alphabet = shuffled_alphabet(4);
    let depth = 100_000;
    for (open, close) in [("(", ")"), ("!", ""), ("[", "]"), ("-", "")] {
        let site = format!(
            "sink(__p_get({}0{}));\n",
            open.repeat(depth),
            close.repeat(depth)
        );
        // The site is left alone; the rest still reduces.
        let found = recover((program(&alphabet) + &site).as_bytes()).expect("reduced");
        let first = format!("sink({})", serde_json::to_string(SECRETS[0]).unwrap());
        assert!(found.source.contains(&first), "{open}");
    }
    // Statements: nested blocks, and an `if` chain the interpreter skips
    // over without running, inside a function small enough to call.
    let blocks = format!(
        "function deep(){{{}return 1{}}}\nsink(deep());\n",
        "{".repeat(1900),
        "}".repeat(1900)
    );
    let ifs = format!(
        "function chain(){{if(0){}0;return 1}}\nsink(chain());\n",
        "if(1)".repeat(700)
    );
    for tail in [blocks, ifs] {
        assert!(recover((program(&alphabet) + &tail).as_bytes()).is_some());
    }
}

#[test]
fn distinct_bindings_resolve_in_linear_time() {
    // One binding per function, each assigned an object: resolving each
    // use by rescanning every same-named identifier was quadratic.
    let alphabet = shuffled_alphabet(4);
    let source = program(&alphabet) + &"function q(){var x;x={}}\n".repeat(20_000);
    let started = std::time::Instant::now();
    assert!(recover(source.as_bytes()).is_some());
    assert_cheap(started);
}

#[test]
fn scope_analysis_is_linear_in_the_source() {
    // Shapes that made each token rescan the rest of its expression or
    // parameter list: assignment and arrow chains, calls followed by blocks
    // nested inside each other's arguments, and functions nested in default
    // parameter values.
    let alphabet = shuffled_alphabet(4);
    let depth = 40_000;
    let shapes = [
        format!("var c={}1;\n", "a=".repeat(depth * 2)),
        format!("var d={}1;\n", "x=>".repeat(depth * 2)),
        format!("{}0{};\n", "f(".repeat(depth), "){}".repeat(depth)),
        format!(
            "{}0{};\n",
            "function(a=".repeat(depth / 8),
            "){}".repeat(depth / 8)
        ),
        format!("var e=1{};\n", "+a=1".repeat(depth * 2)),
    ];
    for shape in shapes {
        let started = std::time::Instant::now();
        let _ = recover((program(&alphabet) + &shape).as_bytes());
        assert_cheap(started);
    }
}

#[test]
fn string_work_is_bounded_per_run() {
    // Every call doubles a string to 16 MiB: each site is one cheap
    // interpreter step that copies megabytes, until the work budget runs out.
    let alphabet = shuffled_alphabet(4);
    let big = format!(
        "function big(){{var s=\"xxxxxxxxxxxxxxxx\";{}return s.length}}\n",
        "s=s+s;".repeat(20)
    );
    let source = program(&alphabet) + &big + &"sink(big());\n".repeat(2_000);
    let started = std::time::Instant::now();
    assert!(recover(source.as_bytes()).is_some());
    assert_cheap(started);
}

#[test]
fn tables_written_at_run_time_are_not_put_back() {
    // Each line changes `__p_dlr` or `__p_array`, or rebinds the accessor,
    // so the values read statically are not the ones the program uses.
    let alphabet = shuffled_alphabet(4);
    let first = format!("sink({})", serde_json::to_string(SECRETS[0]).unwrap());
    for mutation in [
        "++__p_dlr[0];",
        "__p_dlr[0]--;",
        "delete __p_dlr[0];",
        "__p_array[\"reverse\"]();",
        "__p_array[\"sort\"]?.();",
        "[__p_dlr[0]] = [5];",
        "({a: __p_dlr[0]} = {a: 5});",
        "for (__p_dlr[0] of [5]);",
        "for (__p_dlr[0] in {a: 1});",
        "__p_idx = function(p){return 0};",
        "__p_idx += 1;",
    ] {
        let source = program(&alphabet).replace("var split=", &format!("{mutation}\nvar split="));
        if let Some(found) = recover(source.as_bytes()) {
            assert!(!found.source.contains(&first), "{mutation}");
        }
    }
    // Reads, subscript writes into other objects, and `in` tests keep it.
    for read in [
        "if (__p_dlr[0] in {}) {}",
        "o[__p_dlr[0]] = 1;",
        "var w = __p_array[1].length;",
    ] {
        let source = program(&alphabet).replace("var split=", &format!("{read}\nvar split="));
        let found = recover(source.as_bytes()).expect("reduced");
        assert!(found.source.contains(&first), "{read}");
    }
}

#[test]
fn reads_in_a_pattern_subscript_index_keep_the_table() {
    // `[o[T[0]]] = v` writes `o`; the table is only read to find the key.
    // A pattern nested inside that index still writes what it names.
    let alphabet = shuffled_alphabet(4);
    let first = format!("sink({})", serde_json::to_string(SECRETS[0]).unwrap());
    for read in [
        "[o[__p_dlr[0]]] = [1];",
        "({k: o[-__p_dlr[1]]} = {k: 1});",
        "({a: b, [__p_dlr[0]]: c} = {});",
        "class K extends o.p { x = 1; [__p_dlr[0]] = 2; static [__p_dlr[1]] = 3 }",
        "({k: a = __p_dlr[0], b = __p_dlr[1]} = {});",
        "[a = __p_dlr[0], [b = __p_dlr[1]] = []] = [];",
    ] {
        let source = program(&alphabet).replace("var split=", &format!("{read}\nvar split="));
        let found = recover(source.as_bytes()).expect("reduced");
        assert!(found.source.contains(&first), "{read}");
    }
    for nested in [
        "[o[[__p_dlr[0]] = [5]]] = [1];",
        "({[k]: __p_dlr[0]} = {});",
        "x = o.class\n{ [__p_dlr[0]] = [5] }",
        "class K { m() { [__p_dlr[0]] = [5] } }",
        "[a = 1, __p_dlr[0]] = [1, 5];",
        "({a = 1, b: __p_dlr[0]} = {b: 5});",
        "[a = [__p_dlr[0]] = [5]] = [];",
    ] {
        let source = program(&alphabet).replace("var split=", &format!("{nested}\nvar split="));
        if let Some(found) = recover(source.as_bytes()) {
            assert!(!found.source.contains(&first), "{nested}");
        }
    }
}

#[test]
fn unary_plus_is_not_folded_into_a_join() {
    let alphabet = shuffled_alphabet(4);
    let source = program(&alphabet).replace(
        "var split=",
        "var n=+\"1\"+\"2\";var m=(+\"3\"+\"4\");var k=a+\"5\"+\"6\";var split=",
    );
    let found = recover(source.as_bytes()).expect("reduced");
    assert!(found.source.contains(r#"n=+"1"+"2""#), "{}", found.source);
    assert!(found.source.contains(r#"m=(+"3"+"4")"#));
    assert!(found.source.contains(r#"k=a+"56""#));
}
