//! Recover PE members from a code-relative RC4 table envelope as inert data.
//! No specimen code or Windows APIs are executed.
use crate::primitives::{rc4, u16_le, u32_le, u64_le};

/// A PE recovered from an RC4 table envelope.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Member {
    /// Where its encrypted bytes start in the host.
    pub offset: usize,
    /// The decrypted PE.
    pub data: Vec<u8>,
}
#[derive(Debug, Clone)]
struct Section {
    va: u32,
    off: usize,
    size: usize,
    exec: bool,
}
struct Layout {
    base: u64,
    sections: Vec<Section>,
}
fn layout(b: &[u8]) -> Option<Layout> {
    if b.get(..2)? != b"MZ" {
        return None;
    }
    let pe = u32_le(b, 60)? as usize;
    if b.get(pe..pe.checked_add(4)?)? != b"PE\0\0" {
        return None;
    }
    let n = usize::from(u16_le(b, pe.checked_add(6)?)?);
    if !(1..=96).contains(&n) {
        return None;
    }
    let opt = pe.checked_add(24)?;
    let base = match u16_le(b, opt)? {
        0x20b => u64_le(b, opt.checked_add(24)?)?,
        0x10b => u64::from(u32_le(b, opt.checked_add(28)?)?),
        _ => return None,
    };
    let first = opt.checked_add(usize::from(u16_le(b, pe.checked_add(20)?)?))?;
    let mut sections = Vec::new();
    for i in 0..n {
        let p = first.checked_add(i.checked_mul(40)?)?;
        let va = u32_le(b, p.checked_add(12)?)?;
        let size = u32_le(b, p.checked_add(16)?)? as usize;
        let off = u32_le(b, p.checked_add(20)?)? as usize;
        b.get(off..off.checked_add(size)?)?;
        sections.push(Section {
            va,
            off,
            size,
            exec: u32_le(b, p.checked_add(36)?)? & 0x20000000 != 0,
        });
    }
    Some(Layout { base, sections })
}
impl Layout {
    fn offset(&self, rva: u64, n: usize) -> Option<usize> {
        for s in &self.sections {
            let delta = rva.checked_sub(u64::from(s.va));
            if let Some(delta) = delta.and_then(|d| usize::try_from(d).ok())
                && delta.checked_add(n)? <= s.size
            {
                return s.off.checked_add(delta);
            }
        }
        None
    }
    fn rva(&self, off: usize) -> Option<u64> {
        self.sections.iter().find_map(|s| {
            off.checked_sub(s.off)
                .filter(|d| *d < s.size)
                .map(|d| u64::from(s.va) + d as u64)
        })
    }
}
fn rel_target(b: &[u8], p: usize, image: &Layout) -> Option<u64> {
    let disp = i64::from(u32_le(b, p.checked_add(3)?)?.cast_signed());
    image.rva(p)?.checked_add(7)?.checked_add_signed(disp)
}
/// Every PE an x86-64 RC4 table envelope in `b` (itself a PE) decrypts: a
/// 16-byte key and a table of address/size pairs, all located from the
/// decoder's code relative to the loaded image.
pub fn recover(b: &[u8]) -> Vec<Member> {
    /// The decoder's RC4 key schedule: `and eax, 15; movzx ecx, byte [rax+r11+key]`.
    const KSA: [u8; 8] = [0x83, 0xe0, 0x0f, 0x42, 0x0f, 0xb6, 0x8c, 0x18];
    /// Decoder sites followed and table entries read, per file.
    const MAX_SITES: usize = 16;
    const MAX_ENTRIES: usize = 1024;
    if b.len() > 512 * 1024 * 1024 {
        return Vec::new();
    }
    let Some(image) = layout(b) else {
        return Vec::new();
    };
    // Sections may overlap and decoys may repeat, so code scanned, sites
    // followed, entries read and bytes decrypted are bounded per file, not
    // per section or site.
    let mut scan_budget = b.len();
    let mut sites = 0;
    let mut entry_budget = MAX_ENTRIES;
    let mut decrypt_budget = b.len();
    for section in image
        .sections
        .iter()
        .filter(|s| s.exec && s.size <= 4 * 1024 * 1024)
    {
        let Some(left) = scan_budget.checked_sub(section.size) else {
            break;
        };
        scan_budget = left;
        let Some(code) = b.get(section.off..section.off + section.size) else {
            continue;
        };
        for at in memchr::memmem::find_iter(code, &KSA) {
            // RC4 KSA: a 16-byte key is indexed relative to the loaded image.
            if code.get(at + 12..at + 16) != Some(&[0x41, 0x03, 0xca, 0x03]) {
                continue;
            }
            let Some(key_rva) = u32_le(code, at + 8) else {
                continue;
            };
            let Some(key_at) = image.offset(u64::from(key_rva), 16) else {
                continue;
            };
            let Some(key) = b.get(key_at..key_at + 16) else {
                continue;
            };
            sites += 1;
            if sites > MAX_SITES {
                return Vec::new();
            }
            let absolute = section.off + at;
            let image_base_loaded = (absolute.saturating_sub(128)..absolute).any(|p| {
                b.get(p..p + 3) == Some(&[0x4c, 0x8d, 0x1d]) && rel_target(b, p, &image) == Some(0)
            });
            if !image_base_loaded {
                continue;
            }
            for p in (absolute.saturating_sub(1024)..absolute).rev() {
                if b.get(p..p + 3) != Some(&[0x4c, 0x8d, 0x3d]) {
                    continue;
                }
                let Some(table) = rel_target(b, p, &image)
                    .and_then(|r| r.checked_sub(8))
                    .and_then(|r| image.offset(r, 16))
                else {
                    continue;
                };
                let count = (p + 7..(p + 96).min(absolute)).find_map(|q| {
                    if b.get(q..q + 3) == Some(&[0x49, 0x83, 0xfe]) {
                        b.get(q + 3).map(|n| usize::from(*n))
                    } else {
                        None
                    }
                });
                let Some(count) = count.filter(|n| (1..=32).contains(n)) else {
                    continue;
                };
                let mut members = Vec::new();
                let mut total = 0usize;
                for i in 0..count {
                    let Some(left) = entry_budget.checked_sub(1) else {
                        break;
                    };
                    entry_budget = left;
                    let entry = table + i * 16;
                    let Some(address) = u64_le(b, entry) else {
                        break;
                    };
                    let Some(size) = u32_le(b, entry + 8).map(|n| n as usize) else {
                        break;
                    };
                    if !(512..=32 * 1024 * 1024).contains(&size)
                        || total.saturating_add(size) > 256 * 1024 * 1024
                    {
                        continue;
                    }
                    let Some(offset) = address
                        .checked_sub(image.base)
                        .and_then(|r| image.offset(r, size))
                    else {
                        continue;
                    };
                    total += size;
                    let Some(cipher) = b.get(offset..offset + size) else {
                        continue;
                    };
                    // RC4 is a stream: two bytes of keystream tell whether
                    // the member can be a PE before all of it is decrypted.
                    let Some(head) = cipher.first_chunk::<2>() else {
                        continue;
                    };
                    if rc4(head, key) != *b"MZ" {
                        continue;
                    }
                    let Some(left) = decrypt_budget.checked_sub(size) else {
                        break;
                    };
                    decrypt_budget = left;
                    let data = rc4(cipher, key);
                    if layout(&data).is_some() {
                        members.push(Member { offset, data });
                    }
                }
                if !members.is_empty() {
                    return members;
                }
            }
        }
    }
    Vec::new()
}
#[cfg(test)]
#[allow(
    clippy::unwrap_used,
    reason = "invalid fixtures and failed recovery should fail the test"
)]
mod tests {
    use super::*;
    #[test]
    fn rejects_non_images() {
        for b in [&[][..], &[0; 200][..], b"MZ not a PE"] {
            assert!(recover(b).is_empty());
        }
    }
    fn put(d: &mut [u8], at: usize, bytes: &[u8]) {
        d[at..at + bytes.len()].copy_from_slice(bytes);
    }
    /// A PE32+ with the given (rva, file offset, size, flags) sections.
    fn pe(len: usize, base: u64, sections: &[(u32, u32, u32, u32)]) -> Vec<u8> {
        let mut d = vec![0u8; len];
        put(&mut d, 0, b"MZ");
        put(&mut d, 60, &0x40u32.to_le_bytes());
        put(&mut d, 0x40, b"PE\0\0");
        put(&mut d, 0x44, &0x8664u16.to_le_bytes());
        put(&mut d, 0x46, &(sections.len() as u16).to_le_bytes());
        put(&mut d, 0x54, &0xf0u16.to_le_bytes());
        put(&mut d, 0x58, &0x20bu16.to_le_bytes());
        put(&mut d, 0x58 + 24, &base.to_le_bytes());
        for (i, &(rva, off, size, flags)) in sections.iter().enumerate() {
            let at = 0x58 + 0xf0 + i * 40;
            put(&mut d, at + 12, &rva.to_le_bytes());
            put(&mut d, at + 16, &size.to_le_bytes());
            put(&mut d, at + 20, &off.to_le_bytes());
            put(&mut d, at + 36, &flags.to_le_bytes());
        }
        d
    }
    /// One decoder site at file offset `at` (RVA `rva`): the table pointer,
    /// the entry count, the image-base load, then the RC4 key schedule.
    fn site(d: &mut [u8], at: usize, rva: u32, key_rva: u32, table_rva: u32) {
        let disp = |from: u32, to: u32| (to.wrapping_sub(from + 7)).to_le_bytes();
        put(d, at, &[0x4c, 0x8d, 0x3d]);
        put(d, at + 3, &disp(rva, table_rva + 8));
        put(d, at + 7, &[0x49, 0x83, 0xfe, 1]);
        put(d, at + 11, &[0x4c, 0x8d, 0x1d]);
        put(d, at + 14, &disp(rva + 11, 0));
        put(
            d,
            at + 18,
            &[0x83, 0xe0, 0x0f, 0x42, 0x0f, 0xb6, 0x8c, 0x18],
        );
        put(d, at + 26, &key_rva.to_le_bytes());
        put(d, at + 30, &[0x41, 0x03, 0xca, 0x03]);
    }
    const BASE: u64 = 0x1_4000_0000;
    /// A host whose code at RVA 0x1000 decrypts one RC4 table entry at RVA
    /// 0x2100 with the key at RVA 0x2000; returns it and the member.
    fn host() -> (Vec<u8>, Vec<u8>) {
        let member = pe(0x200, BASE, &[(0x1000, 0, 0x200, 0x4000_0040)]);
        let key = *b"0123456789abcdef";
        let mut d = pe(
            0x800,
            BASE,
            &[
                (0x1000, 0x200, 0x200, 0x6000_0020),
                (0x2000, 0x400, 0x400, 0xc000_0040),
            ],
        );
        site(&mut d, 0x200, 0x1000, 0x2000, 0x2010);
        put(&mut d, 0x400, &key);
        put(&mut d, 0x410, &(BASE + 0x2100).to_le_bytes());
        put(&mut d, 0x418, &(member.len() as u32).to_le_bytes());
        put(&mut d, 0x500, &rc4(&member, &key));
        (d, member)
    }
    #[test]
    fn recovers_a_synthetic_table() {
        let (d, member) = host();
        assert_eq!(
            recover(&d),
            [Member {
                offset: 0x500,
                data: member
            }]
        );
    }
    #[test]
    fn decoy_sites_and_overlapping_sections_are_bounded() {
        // 96 executable sections over one region of 4096 complete decoder
        // sites whose tables decrypt to garbage: the search gives up early.
        let code = 4096 * 34;
        let mut sections = vec![(0x1000, 0x2000, code, 0x6000_0020); 95];
        sections.push((0x80_0000, 0x2000 + code, 0x400, 0xc000_0040));
        let mut d = pe(0x2000 + code as usize + 0x400, BASE, &sections);
        let data = 0x2000 + code as usize;
        put(&mut d, data + 0x10, &(BASE + 0x80_0100).to_le_bytes());
        put(&mut d, data + 0x18, &0x200u32.to_le_bytes());
        for i in 0..4096 {
            let at = i * 34;
            site(
                &mut d,
                0x2000 + at,
                0x1000 + at as u32,
                0x80_0000,
                0x80_0010,
            );
        }
        assert!(recover(&d).is_empty());
    }
    #[test]
    #[ignore = "needs a private sample: set CLEAVE_RC4_TABLE_FIXTURE"]
    fn actual_envelope_and_key_variant() {
        let Ok(path) = std::env::var("CLEAVE_RC4_TABLE_FIXTURE") else {
            return;
        };
        let original = std::fs::read(path).unwrap();
        let members = recover(&original);
        assert_eq!(members.len(), 10);
        let directory = std::env::var("CLEAVE_RC4_TABLE_MEMBERS").unwrap();
        for (i, m) in members.iter().enumerate() {
            assert_eq!(
                m.data,
                std::fs::read(format!("{directory}/{i}.exe")).unwrap()
            );
        }
        let image = layout(&original).unwrap();
        let key_at = image.offset(0xe320, 16).unwrap();
        let mut changed = original.clone();
        let key = [0x69u8; 16];
        changed[key_at..key_at + 16].copy_from_slice(&key);
        for m in &members {
            changed[m.offset..m.offset + m.data.len()].copy_from_slice(&rc4(&m.data, &key));
        }
        let recovered = recover(&changed);
        assert_eq!(recovered.len(), 10);
        for (a, b) in recovered.iter().zip(members) {
            assert_eq!(a.data, b.data);
        }
        changed[key_at] ^= 1;
        assert!(recover(&changed).is_empty());
    }
}
