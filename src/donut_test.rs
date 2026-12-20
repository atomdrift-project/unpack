use super::*;

const DLLS: &[u8] = b"ole32;oleaut32;wininet;mscoree;shell32";
const KEY: [u8; 16] = *b"0123456789abcdef";
const COUNTER: [u8; 16] = [
    0xd0, 1, 0x36, 0x9b, 0xef, 0x6a, 0xa1, 5, 0, 0, 0, 0, 0, 0, 0xff, 0xfe,
];

/// The smallest PE `is_module` accepts, padded with a recognizable body.
fn pe(body: usize) -> Vec<u8> {
    let mut image = vec![0u8; 0x80 + body];
    image[..2].copy_from_slice(b"MZ");
    image[0x3c] = 0x40;
    image[0x40..0x44].copy_from_slice(b"PE\0\0");
    for (i, b) in image[0x80..].iter_mut().enumerate() {
        *b = (i % 251) as u8;
    }
    image
}

struct Spec<'a> {
    layout: Layout,
    entropy: u32,
    kind: u32,
    raw_kind: u32,
    compress: u32,
    stored: &'a [u8],
    len: usize,
    class: &'a str,
    method: &'a str,
    server: &'a str,
}

impl<'a> Spec<'a> {
    fn new(stored: &'a [u8]) -> Self {
        Self {
            layout: LAYOUTS[0],
            entropy: 3,
            kind: 1,
            raw_kind: 4,
            compress: 1,
            stored,
            len: stored.len(),
            class: "",
            method: "",
            server: "",
        }
    }

    /// A loader as Donut's generator writes it: `call`, instance, `pop ecx`,
    /// the dual-mode prologue and a stand-in loader body.
    fn build(&self) -> Vec<u8> {
        let l = self.layout;
        let mod_len = MODULE_DATA + self.stored.len();
        // A staged module is not in the instance; its length still is.
        let embedded = self.kind == 1;
        let inst_len = if embedded { l.size + mod_len } else { l.size };
        let mut inst = vec![0u8; inst_len];
        inst[..4].copy_from_slice(&(inst_len as u32).to_le_bytes());
        inst[KEY_AT..KEY_AT + 16].copy_from_slice(&KEY);
        inst[KEY_AT + 16..KEY_AT + 32].copy_from_slice(&COUNTER);
        inst[560..564].copy_from_slice(&1u32.to_le_bytes());
        inst[ENTROPY_AT..ENTROPY_AT + 4].copy_from_slice(&self.entropy.to_le_bytes());
        inst[l.api_cnt..l.api_cnt + 4].copy_from_slice(&57u32.to_le_bytes());
        inst[l.api_cnt + 4..l.api_cnt + 4 + DLLS.len()].copy_from_slice(DLLS);
        inst[l.kind..l.kind + 4].copy_from_slice(&self.kind.to_le_bytes());
        inst[l.kind + 4..l.kind + 4 + self.server.len()].copy_from_slice(self.server.as_bytes());
        inst[l.module - 8..l.module].copy_from_slice(&(mod_len as u64).to_le_bytes());
        if embedded {
            let m = l.module;
            inst[m..m + 4].copy_from_slice(&self.raw_kind.to_le_bytes());
            inst[m + 8..m + 12].copy_from_slice(&self.compress.to_le_bytes());
            inst[m + 524..m + 524 + self.class.len()].copy_from_slice(self.class.as_bytes());
            inst[m + 780..m + 780 + self.method.len()].copy_from_slice(self.method.as_bytes());
            inst[m + MODULE_ZLEN..m + MODULE_ZLEN + 4]
                .copy_from_slice(&(self.stored.len() as u32).to_le_bytes());
            inst[m + MODULE_LEN..m + MODULE_LEN + 4]
                .copy_from_slice(&(self.len as u32).to_le_bytes());
            inst[m + MODULE_DATA..m + MODULE_DATA + self.stored.len()].copy_from_slice(self.stored);
        }
        if self.entropy == 3 {
            chaskey_ctr(&KEY, COUNTER, &mut inst[l.api_cnt..]);
        }
        let mut out = vec![0xe8];
        out.extend_from_slice(&(inst_len as u32).to_le_bytes());
        out.extend_from_slice(&inst);
        out.extend_from_slice(&[0x59, 0x31, 0xc0, 0x48, 0x0f, 0x88, 0, 0, 0, 0, 0xc3]);
        out
    }
}

fn module(loader: Result<Option<Loader>, Error>) -> (Loader, Kind, Compression, Vec<u8>) {
    let loader = loader.expect("decodes").expect("recognized");
    let Payload::Module {
        kind,
        compression,
        data,
        ..
    } = loader.payload.clone()
    else {
        panic!("expected a module, got {:?}", loader.payload);
    };
    (loader, kind, compression, data)
}

#[test]
fn chaskey_matches_donut_test_vector() {
    // encrypt.c's key_tv, plain_tv and cipher_tv.
    let key = [
        0x56, 0x09, 0xe9, 0x68, 0x5f, 0x58, 0xe3, 0x29, 0x40, 0xec, 0xec, 0x98, 0xc5, 0x22, 0x98,
        0x2f,
    ];
    let plain = [
        0xb8, 0x23, 0x28, 0x26, 0xfd, 0x5e, 0x40, 0x5e, 0x69, 0xa3, 0x01, 0xa9, 0x78, 0xea, 0x7a,
        0xd8,
    ];
    let cipher = [
        0xd5, 0x60, 0x8d, 0x4d, 0xa2, 0xbf, 0x34, 0x7b, 0xab, 0xf8, 0x77, 0x2f, 0xdf, 0xed, 0xde,
        0x07,
    ];
    let mut block = words(&plain);
    chaskey(&words(&key), &mut block);
    assert_eq!(block.map(u32::to_le_bytes).as_flattened(), cipher);
}

#[test]
fn counter_carries_across_bytes() {
    // A zero block XORed with the stream reveals it; the second block must
    // use the counter incremented with carry (…ff fe → …ff ff → next).
    let mut two = [0u8; 32];
    chaskey_ctr(&KEY, COUNTER, &mut two);
    let mut next = COUNTER;
    next[15] = 0xff;
    let mut one = [0u8; 16];
    chaskey_ctr(&KEY, next, &mut one);
    assert_eq!(two[16..], one);
    assert_ne!(two[..16], one);
}

#[test]
fn recovers_encrypted_v1_exe() {
    let image = pe(3000);
    let spec = Spec::new(&image);
    let (loader, kind, compression, data) = module(recover(&spec.build()));
    assert_eq!(loader.version, "1.0");
    assert!(loader.encrypted);
    assert_eq!((kind, compression), (Kind::Exe, Compression::None));
    assert_eq!(data, image);
    let outcome = crate::try_all(&spec.build(), &crate::Options::default());
    let [file] = outcome.unpacked.as_slice() else {
        panic!("{outcome:?}");
    };
    assert_eq!(
        (file.name.as_str(), file.method),
        ("donut/module.exe", "donut")
    );
}

#[test]
fn stored_module_with_zero_zlen() {
    // Real generators leave `zlen` zero when nothing was compressed.
    let image = pe(100);
    let mut built = Spec::new(&image).build();
    let l = LAYOUTS[0];
    let at = 5 + l.module + MODULE_ZLEN;
    // CTR: XOR the plaintext zlen out of the ciphertext in place.
    let zlen = (image.len() as u32).to_le_bytes();
    for (b, z) in built[at..at + 4].iter_mut().zip(zlen) {
        *b ^= z;
    }
    let (_, _, _, data) = module(recover(&built));
    assert_eq!(data, image);
}

#[test]
fn recovers_v093_and_clear_instances() {
    let image = pe(500);
    let mut spec = Spec::new(&image);
    spec.layout = LAYOUTS[1];
    let (loader, ..) = module(recover(&spec.build()));
    assert_eq!(loader.version, "0.9.3");
    spec.entropy = 1;
    let (loader, _, _, data) = module(recover(&spec.build()));
    assert!(!loader.encrypted);
    assert_eq!(data, image);
}

#[test]
fn names_dotnet_class_and_method() {
    let image = pe(200);
    let mut spec = Spec::new(&image);
    spec.raw_kind = 1;
    spec.class = "Loader.Program";
    spec.method = "Run";
    let loader = recover(&spec.build()).unwrap().unwrap();
    let Payload::Module { kind, method, .. } = loader.payload else {
        panic!()
    };
    assert_eq!(kind, Kind::DotNetDll);
    assert_eq!(method.as_deref(), Some("Loader.Program.Run"));
}

#[test]
fn recovers_script_module_and_rejects_binary_script() {
    let script = b"var s = new ActiveXObject('WScript.Shell');\r\ns.Run('calc');\r\n";
    let mut spec = Spec::new(script);
    spec.raw_kind = 6;
    let (_, kind, _, data) = module(recover(&spec.build()));
    assert_eq!(kind, Kind::JScript);
    assert_eq!(data, script);
    let binary = [0u8, 1, 2, 3, 4, 5, 6, 7];
    let mut spec = Spec::new(&binary);
    spec.raw_kind = 5;
    assert_eq!(recover(&spec.build()), Err(Error::BadPayload));
}

#[test]
fn reports_staging_server() {
    let mut spec = Spec::new(b"");
    spec.kind = 2;
    spec.server = "https://staging.example/abc";
    let loader = recover(&spec.build()).unwrap().unwrap();
    assert_eq!(
        loader.payload,
        Payload::Staged {
            server: "https://staging.example/abc".into()
        }
    );
}

/// A test-only aPLib packer: literals, 7-bit short matches, gamma matches
/// and the end marker, enough to drive every decoder branch but the
/// 4-bit and repeat-offset ones (covered separately).
fn aplib_pack(data: &[u8]) -> Vec<u8> {
    struct W {
        out: Vec<u8>,
        tag: usize,
        left: u8,
    }
    impl W {
        fn bit(&mut self, b: u8) {
            if self.left == 0 {
                self.tag = self.out.len();
                self.out.push(0);
                self.left = 8;
            }
            self.left -= 1;
            self.out[self.tag] |= b << self.left;
        }
        fn gamma(&mut self, n: usize) {
            let top = usize::BITS - 1 - n.leading_zeros();
            for i in (0..top).rev() {
                self.bit(((n >> i) & 1) as u8);
                self.bit(u8::from(i != 0));
            }
        }
    }
    let mut w = W {
        out: vec![data[0]],
        tag: 0,
        left: 0,
    };
    let (mut i, mut after_match) = (1, false);
    while i < data.len() {
        let (mut best, mut dist) = (0, 0);
        for d in 1..=i.min(127) {
            let n = (0..data.len() - i)
                .take_while(|&k| data[i + k] == data[i + k - d])
                .count();
            if n > best {
                (best, dist) = (n, d);
            }
        }
        if best >= 4 {
            w.bit(1);
            w.bit(0);
            w.gamma(if after_match { 2 } else { 3 });
            w.out.push(dist as u8);
            w.gamma(best - 2);
            i += best;
            after_match = true;
        } else if best >= 2 {
            let n = best.min(3);
            w.bit(1);
            w.bit(1);
            w.bit(0);
            w.out.push(((dist << 1) | (n - 2)) as u8);
            i += n;
            after_match = true;
        } else {
            w.bit(0);
            w.out.push(data[i]);
            i += 1;
            after_match = false;
        }
    }
    w.bit(1);
    w.bit(1);
    w.bit(0);
    w.out.push(0);
    w.out
}

#[test]
fn recovers_aplib_module() {
    let mut image = pe(0);
    image.extend(b"This program cannot be run in DOS mode.\r\n".repeat(80));
    let packed = aplib_pack(&image);
    assert!(packed.len() < image.len());
    let mut spec = Spec::new(&packed);
    spec.compress = 2;
    spec.len = image.len();
    let (_, _, compression, data) = module(recover(&spec.build()));
    assert_eq!(compression, Compression::Aplib);
    assert_eq!(data, image);
}

#[test]
fn aplib_four_bit_gamma_and_repeat_offset() {
    // Bits, in tag order: 111 0001 (4-bit offset 1), 111 0000 (zero
    // byte), 10 + gamma 3 (offset high 0) + gamma 2 (length 2+2), 0
    // (literal), 10 + gamma 2 (repeat offset) + gamma 2 (length 2).
    // Tag bytes are fetched where the decoder first needs a bit; plain
    // bytes where it needs a byte.
    let stream = [b'a', 0xe3, 0xc2, 0x84, 0x02, b'b', 0x00];
    assert_eq!(aplib(&stream, 10).expect("decodes"), b"aa\0a\0a\0b\0b");
    assert_eq!(aplib(&stream, 11), None);
}

#[test]
fn lznt1_compressed_and_raw_chunks() {
    let compressed = [0x05, 0xb0, 0x08, b'a', b'b', b'c', 0x06, 0x20];
    assert_eq!(lznt1(&compressed, 12).unwrap(), b"abcabcabcabc");
    let mut raw = vec![0x03, 0x30];
    raw.extend_from_slice(b"wxyz");
    assert_eq!(lznt1(&raw, 4).unwrap(), b"wxyz");
    // A distance reaching before the chunk start fails.
    let bad = [0x03, 0xb0, 0x01, 0x06, 0x20, 0];
    assert_eq!(lznt1(&bad, 12), None);
}

#[test]
fn rejects_without_cost_when_not_donut() {
    for data in [
        &b""[..],
        b"\xe8",
        b"MZ\x90\0",
        b"\xe8\x00\x10\x00\x00\x00\x10\x00\x00",
        b"#!/bin/sh\n",
    ] {
        assert!(!is_loader(data));
        assert_eq!(recover(data), Ok(None));
    }
    // Lengths match but no `pop ecx` after the instance.
    let mut built = Spec::new(&pe(10)).build();
    *built.iter_mut().rev().nth(10).unwrap() = 0x90;
    assert_eq!(recover(&built), Ok(None));
    // Lengths disagree.
    let mut built = Spec::new(&pe(10)).build();
    built[5] ^= 1;
    assert_eq!(recover(&built), Ok(None));
    // A huge declared length is rejected before any read.
    let huge = [0xe8, 0xff, 0xff, 0xff, 0x7f, 0xff, 0xff, 0xff, 0x7f];
    assert_eq!(recover(&huge), Ok(None));
}

#[test]
fn wrong_key_and_bad_module_fail_cleanly() {
    let image = pe(64);
    let mut built = Spec::new(&image).build();
    built[5 + KEY_AT] ^= 0x55;
    assert_eq!(recover(&built), Err(Error::UnknownLayout));
    // Stored length disagreeing with the real length.
    let mut spec = Spec::new(&image);
    spec.len = image.len() + 1;
    assert_eq!(recover(&spec.build()), Err(Error::BadModule));
    // Unknown module type, Xpress compression, and a non-PE "EXE".
    let mut spec = Spec::new(&image);
    spec.raw_kind = 9;
    assert_eq!(recover(&spec.build()), Err(Error::BadModule));
    spec.raw_kind = 4;
    spec.compress = 4;
    assert_eq!(recover(&spec.build()), Err(Error::UnsupportedCompression));
    let text = vec![b'A'; 300];
    let spec = Spec::new(&text);
    assert_eq!(recover(&spec.build()), Err(Error::BadPayload));
    // An aPLib bomb claims more than it holds and stops at the claim.
    let packed = aplib_pack(&vec![0u8; 5000]);
    assert_eq!(aplib(&packed, 100), None);
}

#[test]
fn mutated_loaders_never_panic() {
    let image = pe(256);
    let packed = aplib_pack(&image);
    let mut spec = Spec::new(&packed);
    spec.compress = 2;
    spec.len = image.len();
    let base = spec.build();
    let mut seed = 0x1234_5678u32;
    for _ in 0..2000 {
        let mut data = base.clone();
        for _ in 0..4 {
            seed = seed.wrapping_mul(1_103_515_245).wrapping_add(12345);
            let at = (seed as usize >> 4) % data.len();
            data[at] = (seed >> 24) as u8;
        }
        let _ = recover(&data);
    }
    for len in [0, 1, 3, 9, 100] {
        let _ = aplib(&packed[..packed.len().min(len)], image.len());
        let _ = lznt1(&packed[..packed.len().min(len)], image.len());
    }
}

/// The first 4757 bytes of a real Donut 0.9.3 loader (an x86+x64 loader for
/// a native EXE, 2024-11): the call, the encrypted instance header and the
/// module header, but not the module.
#[test]
fn real_instance_header_decrypts() {
    let Some(excerpt) = crate::test_corpus::sample("fragments/donut-instance-header-v1.bin.zst")
    else {
        return;
    };
    assert_eq!(excerpt[0], 0xe8);
    let instance = &excerpt[5..];
    let (layout, plain) = open(instance, true).expect("known layout");
    assert_eq!(layout.version, "0.9.3");
    assert_eq!(&plain[layout.api_cnt + 4..][..DLLS.len()], DLLS);
    assert_eq!(u32_le(&plain, layout.kind), Some(1));
    let m = layout.module;
    assert_eq!(u32_le(&plain, m + MODULE_TYPE), Some(4));
    assert_eq!(u32_le(&plain, m + MODULE_COMPRESS), Some(1));
    assert_eq!(&plain[m + MODULE_DATA..][..2], b"MZ");
    // Truncated, it is no longer a loader.
    assert_eq!(recover(&excerpt), Ok(None));
}
