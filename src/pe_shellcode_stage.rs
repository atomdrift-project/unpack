//! Static recovery of staged x86-64 shellcode embedded in PE data sections
//! or standalone shellcode blobs.
//!
//! No specimen code is executed. Two layered idioms are recognized and decoded
//! purely as inert bytes:
//!
//! 1. **Self-modifying `call/pop` rolling-XOR stage** (`pe-shellcode-stage`):
//!    an `E8 <rel32>` forward call jumps to a tail stub that `pop`s the return
//!    address, applies a small bounded sequence of arithmetic/rotate/bitwise
//!    patches to the bytes at `[reg+disp]`, and `jmp`s back to `reg`, where a
//!    rolling `xor` + feedback (`add`/`sub`/`xor`) `loop` decrypts the next
//!    stage in place.
//! 2. **Stack-key repeating-XOR stage** (`pe-shellcode-stage/stack-xor` or
//!    `shellcode-stack-xor`): a shellcode blob opens (optionally after a short
//!    junk prefix) with `E9 <rel32>` jumping over an encrypted payload to a
//!    decoder stub that constructs a repeating ASCII XOR key on the stack via
//!    contiguous `mov byte [rsp/rbp+disp], imm8` writes.

use crate::image;
use crate::primitives::{u32_le, u64_le};

/// Largest host file scanned by [`recover_from_pe`].
const MAX_HOST_BYTES: usize = 256 * 1024 * 1024;
/// Total non-executable section bytes scanned per PE.
const MAX_SCAN_BYTES: usize = 128 * 1024 * 1024;
/// Section bytes always scanned, however small the file. Section headers may
/// overlap, so a small file can declare far more than it holds.
const MIN_SCAN_BUDGET: usize = 16 * 1024 * 1024;
/// Total bytes decrypted per host, rejected candidates included: any number
/// of call sites can name one large payload.
const MAX_DECRYPT_BYTES: usize = 256 * 1024 * 1024;
/// Minimum encrypted stage payload size.
const MIN_STAGE_BYTES: usize = 64;
/// Maximum encrypted stage payload size.
const MAX_STAGE_BYTES: usize = 4 * 1024 * 1024;
/// Maximum recovered stages emitted per host.
const MAX_RECOVERED: usize = 8;
/// Maximum header bytes copied and patched by a Stage 1 tail stub.
const HEADER_PATCH_WINDOW: usize = 256;
/// Maximum bytes walked inside a Stage 1 tail stub between `pop reg` and `jmp reg`.
const MAX_PATCH_STUB_BYTES: usize = 128;
/// Maximum instructions interpreted in a Stage 1 tail stub.
const MAX_PATCH_STEPS: usize = 48;
/// Maximum candidate stack keys tested against a Stage 2 payload.
const MAX_STACK_KEYS: usize = 64;

/// A decrypted shellcode stage recovered statically from a PE or outer stage.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RecoveredStage {
    /// File offset in the host where the stage's encrypted container begins.
    pub offset: usize,
    /// Method identifier recorded in [`crate::METHODS`].
    pub method: &'static str,
    /// Decrypted stage bytes.
    pub data: Vec<u8>,
}

/// Recover staged x86-64 shellcode payloads embedded in non-executable sections
/// of a PE image.
pub fn recover_from_pe(data: &[u8]) -> Vec<RecoveredStage> {
    if data.len() > MAX_HOST_BYTES {
        return Vec::new();
    }
    let Some(pe) = image::pe(data) else {
        return Vec::new();
    };
    if pe.machine != 0x8664 {
        return Vec::new();
    }

    let mut out = Vec::new();
    let mut scan_budget = data
        .len()
        .saturating_mul(4)
        .clamp(MIN_SCAN_BUDGET, MAX_SCAN_BYTES);
    let mut decrypt_budget = MAX_DECRYPT_BYTES;

    for section in pe.sections.iter().filter(|s| !s.executable) {
        if out.len() >= MAX_RECOVERED {
            break;
        }
        let Some(bytes) = section.bytes(data) else {
            continue;
        };
        let Some(remaining) = scan_budget.checked_sub(bytes.len()) else {
            continue;
        };
        scan_budget = remaining;

        let mut search_from = 0_usize;
        while out.len() < MAX_RECOVERED && search_from < bytes.len() {
            let Some(tail) = bytes.get(search_from..) else {
                break;
            };
            let Some(rel_e8) = memchr::memchr(0xE8, tail) else {
                break;
            };
            let pos = search_from.saturating_add(rel_e8);
            if let Some((stage2, consumed)) =
                try_decode_call_pop_stage(bytes, pos, &mut decrypt_budget)
            {
                let host_offset = section.offset.saturating_add(pos);
                let stage3 = recover_stack_xor_stage(&stage2, &mut decrypt_budget);
                out.push(RecoveredStage {
                    offset: host_offset,
                    method: "pe-shellcode-stage",
                    data: stage2,
                });
                if let Some(inner) = stage3
                    && out.len() < MAX_RECOVERED
                {
                    out.push(RecoveredStage {
                        offset: host_offset,
                        method: "pe-shellcode-stage/stack-xor",
                        data: inner,
                    });
                }
                search_from = pos.saturating_add(consumed.max(1));
                continue;
            }
            search_from = pos.saturating_add(1);
        }
    }

    out
}

/// Recover inner stages from a standalone x86-64 shellcode buffer (either a
/// `call/pop` rolling-XOR wrapper or a `jmp` + stack-key XOR stage).
pub fn recover_from_shellcode(data: &[u8]) -> Vec<RecoveredStage> {
    if data.len() < MIN_STAGE_BYTES || data.len() > MAX_STAGE_BYTES || data.starts_with(b"MZ") {
        return Vec::new();
    }
    let mut out = Vec::new();
    let mut decrypt_budget = MAX_DECRYPT_BYTES;
    if let Some((stage2, _)) = try_decode_call_pop_stage(data, 0, &mut decrypt_budget) {
        let stage3 = recover_stack_xor_stage(&stage2, &mut decrypt_budget);
        out.push(RecoveredStage {
            offset: 0,
            method: "pe-shellcode-stage",
            data: stage2,
        });
        if let Some(inner) = stage3 {
            out.push(RecoveredStage {
                offset: 0,
                method: "pe-shellcode-stage/stack-xor",
                data: inner,
            });
        }
        return out;
    }
    if let Some(stage3) = recover_stack_xor_stage(data, &mut decrypt_budget) {
        out.push(RecoveredStage {
            offset: 0,
            method: "shellcode-stack-xor",
            data: stage3,
        });
    }
    out
}

/// Attempt to decode a self-modifying `call +N` / `pop reg` / rolling-XOR
/// stage starting at `section[start]`. Returns `(decrypted_stage, span_len)`.
fn try_decode_call_pop_stage(
    section: &[u8],
    start: usize,
    decrypt_budget: &mut usize,
) -> Option<(Vec<u8>, usize)> {
    if section.get(start) != Some(&0xE8) {
        return None;
    }
    let rel = u32_le(section, start.checked_add(1)?)?.cast_signed();
    if rel < 0 {
        return None;
    }
    let rel_u = usize::try_from(rel).ok()?;
    if !(MIN_STAGE_BYTES..=MAX_STAGE_BYTES).contains(&rel_u) {
        return None;
    }
    let ret_addr = start.checked_add(5)?;
    let stub_off = ret_addr.checked_add(rel_u)?;
    if stub_off >= section.len() {
        return None;
    }

    // 1. Decode `pop base_reg` at the `call` target.
    let (base_reg, pop_len) = decode_pop_reg(section.get(stub_off..)?)?;
    // `pop rsp` makes no sense for a get-PC base register.
    if base_reg == 4 {
        return None;
    }

    // 2. Quick reject: verify `jmp base_reg` exists within MAX_PATCH_STUB_BYTES.
    let stub_after_pop = stub_off.checked_add(pop_len)?;
    let stub_end_cap = stub_after_pop
        .saturating_add(MAX_PATCH_STUB_BYTES)
        .min(section.len());
    let stub_slice = section.get(stub_after_pop..stub_end_cap)?;
    if !contains_jmp_reg(stub_slice, base_reg) {
        return None;
    }

    // 3. Copy the header window at `ret_addr` and statically apply the tail
    //    stub's `[base_reg + disp]` patches until `jmp base_reg`.
    let hdr_len = HEADER_PATCH_WINDOW.min(section.len().saturating_sub(ret_addr));
    let mut header = section
        .get(ret_addr..ret_addr.checked_add(hdr_len)?)?
        .to_vec();
    let stub_consumed = apply_header_patches(stub_slice, base_reg, &mut header)?;

    // 4. Parse the patched rolling XOR+feedback loop in `header`.
    let loop_spec = parse_rolling_loop(&header)?;
    if !(MIN_STAGE_BYTES..=MAX_STAGE_BYTES).contains(&loop_spec.count) {
        return None;
    }

    // `lea reg, [rip+disp]` resolved relative to `ret_addr`.
    let payload_base = ret_addr.checked_add(loop_spec.payload_rel_off)?;
    let (plain_start, plain_end) = match loop_spec.direction {
        LoopDirection::BackwardOneBased => {
            // `loop` runs `rcx = count` down to `1`, touching `[base + 1 ..= base + count]`.
            let s = payload_base.checked_add(1)?;
            let e = s.checked_add(loop_spec.count)?;
            (s, e)
        }
        LoopDirection::ForwardZeroBased => {
            let s = payload_base;
            let e = s.checked_add(loop_spec.count)?;
            (s, e)
        }
    };
    if plain_end > section.len() {
        return None;
    }
    // The decrypted payload must sit between the loop and the tail stub.
    if plain_start >= stub_off
        || plain_end > stub_off.saturating_add(16)
        || plain_end < stub_off.saturating_sub(512)
    {
        return None;
    }

    let encrypted = section.get(plain_start..plain_end)?;
    charge(decrypt_budget, encrypted.len())?;
    let decrypted = decrypt_rolling(encrypted, loop_spec);
    if !looks_like_valid_stage(&decrypted) {
        return None;
    }

    let total_span = stub_after_pop
        .saturating_add(stub_consumed)
        .saturating_sub(start);
    Some((decrypted, total_span))
}

/// Decode `pop r64` (`58..5F` or `41 58..5F`), returning `(reg_idx 0..15, byte_len)`.
fn decode_pop_reg(bytes: &[u8]) -> Option<(u8, usize)> {
    match *bytes.first()? {
        op @ 0x58..=0x5F => Some((op - 0x58, 1)),
        0x41 => match *bytes.get(1)? {
            op @ 0x58..=0x5F => Some((op - 0x58 + 8, 2)),
            _ => None,
        },
        _ => None,
    }
}

/// Check whether `stub` contains `jmp reg` matching `base_reg`.
fn contains_jmp_reg(stub: &[u8], base_reg: u8) -> bool {
    let modrm = 0xE0 | (base_reg & 7);
    if base_reg < 8 {
        memchr::memmem::find(stub, &[0xFF, modrm]).is_some()
    } else {
        // Any REX prefix with B=1 (`41`, `43`, `49`, `4B`, `4D`, `4F`) + `FF modrm`.
        stub.windows(3).any(|w| {
            (w.first().copied().unwrap_or(0) & 0xF1) == 0x41 && w.get(1..3) == Some(&[0xFF, modrm])
        })
    }
}

/// Walk the bounded self-patching stub from after `pop base_reg` until
/// `jmp base_reg`, applying `[base_reg + disp]` memory mutations to `header`.
/// Returns bytes consumed through `jmp base_reg`.
fn apply_header_patches(stub: &[u8], base_reg: u8, header: &mut [u8]) -> Option<usize> {
    let mut p = 0_usize;
    let mut steps = 0_usize;
    let base_rm = base_reg & 7;
    let base_hi = base_reg >= 8;

    while p < stub.len() && steps < MAX_PATCH_STEPS {
        steps += 1;
        let b0 = *stub.get(p)?;

        // NOP
        if b0 == 0x90 {
            p += 1;
            continue;
        }
        // Short forward junk skip `jmp +imm8` (`EB <1..=16>`)
        if b0 == 0xEB {
            let disp = *stub.get(p + 1)?;
            if !(1..=16).contains(&disp) {
                return None;
            }
            p = p.checked_add(2)?.checked_add(usize::from(disp))?;
            continue;
        }

        // Optional REX prefix (`0x40..=0x4F`)
        let (rex, op_pos) = if (0x40..=0x4F).contains(&b0) {
            (b0, p + 1)
        } else {
            (0_u8, p)
        };
        let rex_w = rex & 0x08 != 0;
        let rex_b = rex & 0x01 != 0;
        let op = *stub.get(op_pos)?;

        // `jmp base_reg` (`[REX.B] FF /4` with mod=11, rm=base_rm)
        if op == 0xFF
            && let Some(&modrm) = stub.get(op_pos + 1)
            && modrm == (0xE0 | base_rm)
            && rex_b == base_hi
        {
            return Some(op_pos + 2);
        }

        // Junk `cmovcc reg, reg` (`[REX] 0F 40..=4F ModRM(mod=11)`)
        if op == 0x0F
            && let Some(&op2) = stub.get(op_pos + 1)
            && (0x40..=0x4F).contains(&op2)
            && let Some(&modrm) = stub.get(op_pos + 2)
            && (modrm & 0xC0) == 0xC0
        {
            p = op_pos + 3;
            continue;
        }

        // Register-only junk unary `not/neg reg` (`[REX] F6/F7 ModRM(mod=11)`)
        if matches!(op, 0xF6 | 0xF7)
            && let Some(&modrm) = stub.get(op_pos + 1)
            && (modrm & 0xC0) == 0xC0
            && matches!((modrm >> 3) & 7, 2 | 3)
        {
            p = op_pos + 2;
            continue;
        }

        // Register-only junk binary (`mov`/`xor`/`add`/`sub`/`or`/`and`/`test`/`xchg` reg, reg)
        if matches!(
            op,
            0x01 | 0x03
                | 0x09
                | 0x0B
                | 0x21
                | 0x23
                | 0x29
                | 0x2B
                | 0x31
                | 0x33
                | 0x85
                | 0x87
                | 0x89
                | 0x8B
        ) && let Some(&modrm) = stub.get(op_pos + 1)
            && (modrm & 0xC0) == 0xC0
        {
            p = op_pos + 2;
            continue;
        }

        // Register-only junk `alu/shift reg, imm8`
        if matches!(op, 0x83 | 0xC0 | 0xC1)
            && let Some(&modrm) = stub.get(op_pos + 1)
            && (modrm & 0xC0) == 0xC0
        {
            p = op_pos + 3;
            continue;
        }

        // Memory patch targeting `[base_reg + disp]`
        if rex_b == base_hi
            && let Some((reg_op, disp, after_mem)) = decode_base_mem(stub, op_pos + 1, base_rm)
        {
            let width = if matches!(op, 0x80 | 0xC0 | 0xC6 | 0xF6) {
                1_usize
            } else if rex_w {
                8_usize
            } else {
                4_usize
            };
            let next_p = match op {
                // `rol`/`ror`/`shl`/`shr` `[base+disp], imm8`
                0xC0 | 0xC1 => {
                    let count = *stub.get(after_mem)?;
                    apply_shift_mem(header, disp, width, reg_op, count)?;
                    after_mem + 1
                }
                // `not` (/2) or `neg` (/3) `[base+disp]`
                0xF6 | 0xF7 => {
                    apply_unary_mem(header, disp, width, reg_op)?;
                    after_mem
                }
                // `add`/`sub`/`xor` `[base+disp], imm32` (sign-extended for 64-bit)
                0x81 => {
                    let imm = u32_le(stub, after_mem)?;
                    let imm64 = if width == 8 {
                        i64::from(imm.cast_signed()).cast_unsigned()
                    } else {
                        u64::from(imm)
                    };
                    apply_alu_mem(header, disp, width, reg_op, imm64)?;
                    after_mem + 4
                }
                // `add`/`sub`/`xor` `[base+disp], imm8`
                0x80 | 0x83 => {
                    let imm8 = *stub.get(after_mem)?;
                    let imm64 = if op == 0x83 {
                        i64::from(imm8.cast_signed()).cast_unsigned()
                    } else {
                        u64::from(imm8)
                    };
                    apply_alu_mem(header, disp, width, reg_op, imm64)?;
                    after_mem + 1
                }
                // `mov [base+disp], imm8`
                0xC6 if reg_op == 0 => {
                    let imm8 = *stub.get(after_mem)?;
                    *header.get_mut(disp)? = imm8;
                    after_mem + 1
                }
                // `mov [base+disp], imm32`
                0xC7 if reg_op == 0 => {
                    let imm = u32_le(stub, after_mem)?;
                    let slot = header.get_mut(disp..disp.checked_add(4)?)?;
                    slot.copy_from_slice(&imm.to_le_bytes());
                    after_mem + 4
                }
                _ => return None,
            };
            p = next_p;
            continue;
        }

        // Unrecognized instruction in patch stub -> abort cleanly.
        return None;
    }

    None
}

/// Decode ModRM (+ optional SIB for `rm == 4`) addressing `[base_rm + disp]`
/// with non-negative `disp`. Returns `(reg_field, disp_usize, offset_after_mem)`.
fn decode_base_mem(stub: &[u8], modrm_pos: usize, base_rm: u8) -> Option<(u8, usize, usize)> {
    let modrm = *stub.get(modrm_pos)?;
    let mode = modrm >> 6;
    let reg_op = (modrm >> 3) & 7;
    let rm = modrm & 7;
    if mode == 3 {
        return None;
    }
    let after_sib = if rm == 4 {
        let sib = *stub.get(modrm_pos + 1)?;
        // Require no index (`index == 4`) and `base == base_rm`.
        if ((sib >> 3) & 7) != 4 || (sib & 7) != base_rm {
            return None;
        }
        modrm_pos + 2
    } else {
        if rm != base_rm {
            return None;
        }
        modrm_pos + 1
    };

    match mode {
        0 => {
            if rm == 5 {
                return None; // RIP-relative, not `[base_reg]`
            }
            Some((reg_op, 0, after_sib))
        }
        1 => {
            let d = i32::from((*stub.get(after_sib)?).cast_signed());
            let disp = usize::try_from(d).ok()?;
            Some((reg_op, disp, after_sib + 1))
        }
        2 => {
            let d = u32_le(stub, after_sib)?.cast_signed();
            let disp = usize::try_from(d).ok()?;
            Some((reg_op, disp, after_sib + 4))
        }
        _ => None,
    }
}

fn apply_shift_mem(buf: &mut [u8], disp: usize, width: usize, reg_op: u8, count: u8) -> Option<()> {
    match width {
        1 => {
            let v = *buf.get(disp)?;
            let c = u32::from(count & 7);
            let out = match reg_op {
                0 => v.rotate_left(c),
                1 => v.rotate_right(c),
                4 => v.wrapping_shl(u32::from(count & 31)),
                5 => v.wrapping_shr(u32::from(count & 31)),
                _ => return None,
            };
            *buf.get_mut(disp)? = out;
        }
        4 => {
            let v = u32_le(buf, disp)?;
            let c = u32::from(count & 31);
            let out = match reg_op {
                0 => v.rotate_left(c),
                1 => v.rotate_right(c),
                4 => v.wrapping_shl(c),
                5 => v.wrapping_shr(c),
                _ => return None,
            };
            buf.get_mut(disp..disp.checked_add(4)?)?
                .copy_from_slice(&out.to_le_bytes());
        }
        8 => {
            let v = u64_le(buf, disp)?;
            let c = u32::from(count & 63);
            let out = match reg_op {
                0 => v.rotate_left(c),
                1 => v.rotate_right(c),
                4 => v.wrapping_shl(c),
                5 => v.wrapping_shr(c),
                _ => return None,
            };
            buf.get_mut(disp..disp.checked_add(8)?)?
                .copy_from_slice(&out.to_le_bytes());
        }
        _ => return None,
    }
    Some(())
}

fn apply_unary_mem(buf: &mut [u8], disp: usize, width: usize, reg_op: u8) -> Option<()> {
    match width {
        1 => {
            let v = *buf.get(disp)?;
            let out = match reg_op {
                2 => !v,
                3 => v.wrapping_neg(),
                _ => return None,
            };
            *buf.get_mut(disp)? = out;
        }
        4 => {
            let v = u32_le(buf, disp)?;
            let out = match reg_op {
                2 => !v,
                3 => v.wrapping_neg(),
                _ => return None,
            };
            buf.get_mut(disp..disp.checked_add(4)?)?
                .copy_from_slice(&out.to_le_bytes());
        }
        8 => {
            let v = u64_le(buf, disp)?;
            let out = match reg_op {
                2 => !v,
                3 => v.wrapping_neg(),
                _ => return None,
            };
            buf.get_mut(disp..disp.checked_add(8)?)?
                .copy_from_slice(&out.to_le_bytes());
        }
        _ => return None,
    }
    Some(())
}

fn apply_alu_mem(buf: &mut [u8], disp: usize, width: usize, reg_op: u8, imm: u64) -> Option<()> {
    match width {
        1 => {
            let v = *buf.get(disp)?;
            let k = u8::try_from(imm & 0xFF).ok()?;
            let out = match reg_op {
                0 => v.wrapping_add(k),
                5 => v.wrapping_sub(k),
                6 => v ^ k,
                _ => return None,
            };
            *buf.get_mut(disp)? = out;
        }
        4 => {
            let v = u32_le(buf, disp)?;
            let k = u32::try_from(imm & 0xFFFF_FFFF).ok()?;
            let out = match reg_op {
                0 => v.wrapping_add(k),
                5 => v.wrapping_sub(k),
                6 => v ^ k,
                _ => return None,
            };
            buf.get_mut(disp..disp.checked_add(4)?)?
                .copy_from_slice(&out.to_le_bytes());
        }
        8 => {
            let v = u64_le(buf, disp)?;
            let out = match reg_op {
                0 => v.wrapping_add(imm),
                5 => v.wrapping_sub(imm),
                6 => v ^ imm,
                _ => return None,
            };
            buf.get_mut(disp..disp.checked_add(8)?)?
                .copy_from_slice(&out.to_le_bytes());
        }
        _ => return None,
    }
    Some(())
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum LoopDirection {
    BackwardOneBased,
    ForwardZeroBased,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum KeyUpdate {
    AddPlaintext,
    SubPlaintext,
    XorPlaintext,
    AddConst(u8),
    SubConst(u8),
    None,
}

#[derive(Debug, Clone, Copy)]
struct RollingLoop {
    init_key: u8,
    count: usize,
    payload_rel_off: usize,
    update: KeyUpdate,
    direction: LoopDirection,
}

/// Parse the patched Stage 1 rolling decryption loop from `header[0..96]`.
fn parse_rolling_loop(header: &[u8]) -> Option<RollingLoop> {
    let limit = header.len().min(96);
    let mut p = 0_usize;
    let mut init_key: Option<u8> = None;
    let mut count: Option<usize> = None;
    let mut payload_rel_off: Option<usize> = None;
    let mut saw_xor_mem = false;
    let mut update = KeyUpdate::None;
    let mut steps = 0_usize;

    while p < limit && steps < 48 {
        steps += 1;
        let b0 = *header.get(p)?;
        if b0 == 0x90 {
            p += 1;
            continue;
        }
        // Short forward junk jump `EB <1..=16>`
        if b0 == 0xEB {
            let disp = *header.get(p + 1)?;
            if !(1..=16).contains(&disp) {
                return None;
            }
            p = p.checked_add(2)?.checked_add(usize::from(disp))?;
            continue;
        }

        // `loop rel8` (`E2 <neg_i8>`) terminates the backward 1-based loop.
        if b0 == 0xE2 {
            let rel = (*header.get(p + 1)?).cast_signed();
            if rel < 0 && saw_xor_mem {
                return Some(RollingLoop {
                    init_key: init_key?,
                    count: count?,
                    payload_rel_off: payload_rel_off?,
                    update,
                    direction: LoopDirection::BackwardOneBased,
                });
            }
            return None;
        }

        // `jnz rel8` (`75 <neg_i8>`) terminates a forward `inc/dec` loop.
        if b0 == 0x75 {
            let rel = (*header.get(p + 1)?).cast_signed();
            if rel < 0 && saw_xor_mem {
                return Some(RollingLoop {
                    init_key: init_key?,
                    count: count?,
                    payload_rel_off: payload_rel_off?,
                    update,
                    direction: LoopDirection::ForwardZeroBased,
                });
            }
            return None;
        }

        let (rex, op_pos) = if (0x40..=0x4F).contains(&b0) {
            (b0, p + 1)
        } else {
            (0_u8, p)
        };
        let rex_w = rex & 0x08 != 0;
        let op = *header.get(op_pos)?;

        // Junk `cmovcc reg, reg`
        if op == 0x0F
            && let Some(&op2) = header.get(op_pos + 1)
            && (0x40..=0x4F).contains(&op2)
            && let Some(&modrm) = header.get(op_pos + 2)
            && (modrm & 0xC0) == 0xC0
        {
            p = op_pos + 3;
            continue;
        }

        // `mov r8, imm8` (`[40|41] B0..=B7 imm8`) -> initial rolling key byte
        if (0xB0..=0xB7).contains(&op) {
            init_key = Some(*header.get(op_pos + 1)?);
            p = op_pos + 2;
            continue;
        }

        // `mov r64, imm32` (`48|49 C7 C0..C7 imm32`) -> counter (length)
        if op == 0xC7
            && rex_w
            && let Some(&modrm) = header.get(op_pos + 1)
            && (modrm & 0xF8) == 0xC0
        {
            let imm = u32_le(header, op_pos + 2)?;
            count = usize::try_from(imm).ok();
            p = op_pos + 6;
            continue;
        }

        // `mov r32, imm32` (`[41] B8..=BF imm32`) or `mov r64, imm64` (`48|49 B8..=BF imm64`)
        if (0xB8..=0xBF).contains(&op) {
            if rex_w {
                let imm = u64_le(header, op_pos + 1)?;
                if imm >= MIN_STAGE_BYTES as u64 && imm <= MAX_STAGE_BYTES as u64 {
                    count = usize::try_from(imm).ok();
                } else if imm <= 0xFF {
                    init_key = u8::try_from(imm).ok();
                }
                p = op_pos + 9;
            } else {
                let imm = u32_le(header, op_pos + 1)?;
                if usize::try_from(imm)
                    .is_ok_and(|v| (MIN_STAGE_BYTES..=MAX_STAGE_BYTES).contains(&v))
                {
                    count = usize::try_from(imm).ok();
                } else if imm <= 0xFF {
                    init_key = u8::try_from(imm).ok();
                }
                p = op_pos + 5;
            }
            continue;
        }

        // `lea reg, [rip + disp32]` (`48|4C 8D ModRM(mod=00, rm=5) disp32`)
        if op == 0x8D
            && rex_w
            && let Some(&modrm) = header.get(op_pos + 1)
            && (modrm & 0xC7) == 0x05
        {
            let disp = u32_le(header, op_pos + 2)?.cast_signed();
            let insn_end = op_pos + 6;
            let target = i64::try_from(insn_end).ok()?.checked_add(i64::from(disp))?;
            payload_rel_off = usize::try_from(target).ok();
            p = insn_end;
            continue;
        }

        // `xor byte [base+idx], key_reg` (`[REX] 30 ModRM(mod=00, rm=4) SIB`)
        if op == 0x30
            && let Some(next_p) = skip_sib_mem_op(header, op_pos + 1)
        {
            saw_xor_mem = true;
            p = next_p;
            continue;
        }

        // Rolling key update from plaintext byte: `add`/`sub`/`xor key_reg, byte [base+idx]`
        if matches!(op, 0x02 | 0x2A | 0x32)
            && saw_xor_mem
            && let Some(next_p) = skip_sib_mem_op(header, op_pos + 1)
        {
            update = match op {
                0x02 => KeyUpdate::AddPlaintext,
                0x2A => KeyUpdate::SubPlaintext,
                0x32 => KeyUpdate::XorPlaintext,
                _ => KeyUpdate::None,
            };
            p = next_p;
            continue;
        }

        // Constant key step: `add`/`sub key_reg, imm8` (`[REX] 80 ModRM(mod=11) imm8`)
        if op == 0x80
            && saw_xor_mem
            && let Some(&modrm) = header.get(op_pos + 1)
            && (modrm & 0xC0) == 0xC0
            && let Some(&imm8) = header.get(op_pos + 2)
        {
            match (modrm >> 3) & 7 {
                0 => update = KeyUpdate::AddConst(imm8),
                5 => update = KeyUpdate::SubConst(imm8),
                _ => {}
            }
            p = op_pos + 3;
            continue;
        }

        // Loop counter inc/dec (`48 FF C0..CF`) or register junk
        if op == 0xFF
            && let Some(&modrm) = header.get(op_pos + 1)
            && (modrm & 0xC0) == 0xC0
        {
            p = op_pos + 2;
            continue;
        }
        if matches!(op, 0x31 | 0x33 | 0x85 | 0x89 | 0x8B | 0xF7)
            && let Some(&modrm) = header.get(op_pos + 1)
            && (modrm & 0xC0) == 0xC0
        {
            p = op_pos + 2;
            continue;
        }

        return None;
    }

    None
}

/// Skip a ModRM(+SIB+disp) memory operand `[base+idx]` or `[base+idx+disp8]`
/// or `[base]`. Returns the offset right after the operand.
fn skip_sib_mem_op(buf: &[u8], modrm_pos: usize) -> Option<usize> {
    let modrm = *buf.get(modrm_pos)?;
    let mode = modrm >> 6;
    let rm = modrm & 7;
    if mode == 3 {
        return None;
    }
    let after_sib = if rm == 4 {
        let _ = buf.get(modrm_pos + 1)?;
        modrm_pos + 2
    } else {
        modrm_pos + 1
    };
    match mode {
        0 => Some(after_sib),
        1 => {
            let _ = buf.get(after_sib)?;
            Some(after_sib + 1)
        }
        2 => {
            let _ = buf.get(after_sib..after_sib + 4)?;
            Some(after_sib + 4)
        }
        _ => None,
    }
}

/// Take `len` bytes from the decryption budget; `None` once it is spent.
fn charge(budget: &mut usize, len: usize) -> Option<()> {
    let Some(left) = budget.checked_sub(len) else {
        tracing::debug!(len, "shellcode stage decryption budget exhausted");
        return None;
    };
    *budget = left;
    Some(())
}

fn decrypt_rolling(encrypted: &[u8], spec: RollingLoop) -> Vec<u8> {
    let mut out = encrypted.to_vec();
    let mut key = spec.init_key;

    let step = |slot: &mut u8, key: &mut u8| {
        *slot ^= *key;
        let plain = *slot;
        match spec.update {
            KeyUpdate::AddPlaintext => *key = key.wrapping_add(plain),
            KeyUpdate::SubPlaintext => *key = key.wrapping_sub(plain),
            KeyUpdate::XorPlaintext => *key ^= plain,
            KeyUpdate::AddConst(c) => *key = key.wrapping_add(c),
            KeyUpdate::SubConst(c) => *key = key.wrapping_sub(c),
            KeyUpdate::None => {}
        }
    };

    match spec.direction {
        LoopDirection::BackwardOneBased => {
            for slot in out.iter_mut().rev() {
                step(slot, &mut key);
            }
        }
        LoopDirection::ForwardZeroBased => {
            for slot in &mut out {
                step(slot, &mut key);
            }
        }
    }
    out
}

/// Recover an inner stage from a Stage 2 shellcode blob of the shape:
/// `[0..=16 prefix bytes] E9 <rel32> <encrypted payload> <stub with stack XOR key>`.
fn recover_stack_xor_stage(stage: &[u8], decrypt_budget: &mut usize) -> Option<Vec<u8>> {
    if stage.len() < 512 || stage.len() > MAX_STAGE_BYTES {
        return None;
    }
    let (jmp_end, stub_off) = find_opening_forward_jmp(stage)?;
    let encrypted = stage.get(jmp_end..stub_off)?;
    let stub = stage.get(stub_off..)?;
    if encrypted.len() < 256 || stub.len() < 32 {
        return None;
    }

    let keys = collect_stack_keys(stub);
    if keys.is_empty() {
        return None;
    }

    let sample_len = encrypted.len().min(512);
    let sample_enc = encrypted.get(..sample_len)?;
    let mut probe = vec![0_u8; sample_len];

    for key in &keys {
        for (idx, (&eb, dst)) in sample_enc.iter().zip(probe.iter_mut()).enumerate() {
            let kb = *key.get(idx % key.len())?;
            *dst = eb ^ kb;
        }
        if !probe_looks_like_decrypted_payload(&probe, encrypted.len()) {
            continue;
        }

        charge(decrypt_budget, encrypted.len())?;
        // Full decryption + secondary validation on the full output.
        let mut plain = Vec::with_capacity(encrypted.len());
        for (idx, &eb) in encrypted.iter().enumerate() {
            let kb = *key.get(idx % key.len())?;
            plain.push(eb ^ kb);
        }
        if full_payload_validated(&plain) {
            return Some(plain);
        }
    }

    None
}

/// Find an opening near forward `jmp rel32` (`E9 <rel32>`) within the first 16
/// bytes of `stage`, returning `(jmp_end, stub_off)`.
fn find_opening_forward_jmp(stage: &[u8]) -> Option<(usize, usize)> {
    let scan_end = stage.len().min(20);
    let prefix = stage.get(..scan_end)?;
    for off in 0..prefix.len().saturating_sub(4) {
        if prefix.get(off) != Some(&0xE9) {
            continue;
        }
        let rel = u32_le(prefix, off + 1)?.cast_signed();
        if rel < 256 {
            continue;
        }
        let jmp_end = off.checked_add(5)?;
        let stub_off = jmp_end.checked_add(usize::try_from(rel).ok()?)?;
        if stub_off < stage.len() {
            return Some((jmp_end, stub_off));
        }
    }
    None
}

/// Collect candidate printable-ASCII XOR keys (`6..=64` bytes) constructed on
/// the stack via contiguous `mov byte [rsp/rbp + disp], imm8` writes in `stub`.
fn collect_stack_keys(stub: &[u8]) -> Vec<Vec<u8>> {
    let mut candidates: Vec<Vec<u8>> = Vec::new();
    let mut i = 0_usize;
    let limit = stub.len().min(64 * 1024);

    while i + 4 <= limit && candidates.len() < MAX_STACK_KEYS {
        let Some((base_kind, first_disp, first_byte, step_len)) = decode_stack_byte_write(stub, i)
        else {
            i += 1;
            continue;
        };

        let mut writes: Vec<(i32, u8)> = vec![(first_disp, first_byte)];
        let mut j = i.saturating_add(step_len);
        while j + 4 <= limit && writes.len() < 128 {
            let Some((kind, disp, byte, len)) = decode_stack_byte_write(stub, j) else {
                break;
            };
            if kind != base_kind {
                break;
            }
            writes.push((disp, byte));
            j = j.saturating_add(len);
        }

        if writes.len() >= 6 {
            writes.sort_unstable_by_key(|&(d, _)| d);
            // Split contiguous displacement runs on NUL terminators or gaps.
            let mut cur: Vec<u8> = Vec::new();
            let mut prev_disp: Option<i32> = None;
            for (disp, byte) in writes {
                let contiguous = prev_disp.is_none_or(|p| disp == p.saturating_add(1));
                if !contiguous || byte == 0 {
                    push_key_candidate(&mut candidates, &cur);
                    cur.clear();
                    if byte != 0 && byte.is_ascii_graphic() {
                        cur.push(byte);
                        prev_disp = Some(disp);
                    } else {
                        prev_disp = None;
                    }
                } else if byte.is_ascii_graphic() {
                    cur.push(byte);
                    prev_disp = Some(disp);
                } else {
                    push_key_candidate(&mut candidates, &cur);
                    cur.clear();
                    prev_disp = None;
                }
            }
            push_key_candidate(&mut candidates, &cur);
            i = j;
            continue;
        }
        i += 1;
    }

    candidates
}

fn push_key_candidate(out: &mut Vec<Vec<u8>>, buf: &[u8]) {
    if !(6..=64).contains(&buf.len()) || out.len() >= MAX_STACK_KEYS {
        return;
    }
    // Skip obvious Windows DLL names (not keys, saves work).
    if buf.len() >= 4
        && buf
            .get(buf.len() - 4..)
            .is_some_and(|s| s.eq_ignore_ascii_case(b".dll") || s.eq_ignore_ascii_case(b".exe"))
    {
        return;
    }
    if !out.iter().any(|existing| existing.as_slice() == buf) {
        out.push(buf.to_vec());
    }
}

/// Decode `mov byte [rsp+disp8/32], imm8` or `mov byte [rbp+disp8/32], imm8`.
/// Returns `(base_kind, displacement, immediate_byte, instruction_len)`.
fn decode_stack_byte_write(buf: &[u8], at: usize) -> Option<(u8, i32, u8, usize)> {
    let b0 = *buf.get(at)?;
    if b0 != 0xC6 {
        return None;
    }
    let b1 = *buf.get(at + 1)?;
    match b1 {
        // `C6 44 24 disp8 imm8` (`[rsp+disp8]`)
        0x44 if buf.get(at + 2) == Some(&0x24) => {
            let disp = i32::from((*buf.get(at + 3)?).cast_signed());
            let imm = *buf.get(at + 4)?;
            Some((0, disp, imm, 5))
        }
        // `C6 84 24 disp32 imm8` (`[rsp+disp32]`)
        0x84 if buf.get(at + 2) == Some(&0x24) => {
            let disp = u32_le(buf, at + 3)?.cast_signed();
            let imm = *buf.get(at + 7)?;
            Some((0, disp, imm, 8))
        }
        // `C6 45 disp8 imm8` (`[rbp+disp8]`)
        0x45 => {
            let disp = i32::from((*buf.get(at + 2)?).cast_signed());
            let imm = *buf.get(at + 3)?;
            Some((1, disp, imm, 4))
        }
        // `C6 85 disp32 imm8` (`[rbp+disp32]`)
        0x85 => {
            let disp = u32_le(buf, at + 2)?.cast_signed();
            let imm = *buf.get(at + 6)?;
            Some((1, disp, imm, 7))
        }
        _ => None,
    }
}

/// Fast prefix validation for a candidate Stage 2 -> Stage 3 decryption.
fn probe_looks_like_decrypted_payload(probe: &[u8], full_len: usize) -> bool {
    // Case 1: PE image (`MZ` + valid `PE\0\0` pointer inside header).
    if probe.starts_with(b"MZ")
        && let Some(e_lfanew) = u32_le(probe, 0x3C)
        && let Ok(off) = usize::try_from(e_lfanew)
        && off >= 0x40
        && off < full_len.saturating_sub(4)
        && probe
            .get(off..off.saturating_add(4))
            .is_none_or(|sig| sig == b"PE\0\0")
    {
        return true;
    }

    // Case 2: Shellcode opening with forward `E9 <rel32>` over inline ASCII
    // config/DLL table (e.g. `kernel32.dll`, `powershell.exe`, etc.).
    if probe.first() == Some(&0xE9)
        && let Some(rel) = u32_le(probe, 1).map(u32::cast_signed)
        && let Ok(rel_u) = usize::try_from(rel)
        && rel_u >= 16
        && rel_u.saturating_add(5) < full_len
        && count_nul_ascii_strings(probe.get(5..).unwrap_or_default()) >= 2
    {
        return true;
    }

    // Case 3: Direct x64 function prologue at offset 0.
    is_x64_prologue(probe)
}

/// Stronger validation on the fully decrypted Stage 3 payload.
fn full_payload_validated(plain: &[u8]) -> bool {
    if image::pe(plain).is_some() {
        return true;
    }
    if plain.first() == Some(&0xE9)
        && let Some(rel) = u32_le(plain, 1).map(u32::cast_signed)
        && let Ok(rel_u) = usize::try_from(rel)
        && let Some(target) = rel_u.checked_add(5)
        && let Some(entry) = plain.get(target..)
        && (is_x64_prologue(entry) || has_x64_code_markers(entry))
    {
        return true;
    }
    is_x64_prologue(plain) && has_x64_code_markers(plain)
}

/// Sanity check for a Stage 1 -> Stage 2 output before accepting it.
fn looks_like_valid_stage(stage: &[u8]) -> bool {
    if stage.len() < MIN_STAGE_BYTES {
        return false;
    }
    if image::pe(stage).is_some() {
        return true;
    }
    if let Some((_, stub_off)) = find_opening_forward_jmp(stage)
        && let Some(stub) = stage.get(stub_off..)
        && (is_x64_prologue(stub) || has_x64_code_markers(stub))
    {
        return true;
    }
    is_x64_prologue(stage) && has_x64_code_markers(stage)
}

fn is_x64_prologue(bytes: &[u8]) -> bool {
    matches!(
        bytes,
        [0x48, 0x83, 0xEC, _, ..]
            | [0x48, 0x81, 0xEC, _, _, _, _, ..]
            | [0x55, 0x48, 0x89, 0xE5, ..]
            | [0x55, 0x48, 0x8B, 0xEC, ..]
            | [0x40, 0x53 | 0x55 | 0x56 | 0x57, 0x48, 0x83 | 0x81, 0xEC, ..]
            | [0x48, 0x89, 0x5C | 0x4C | 0x54 | 0x74 | 0x7C, 0x24, ..]
    )
}

fn has_x64_code_markers(bytes: &[u8]) -> bool {
    let window = bytes.get(..bytes.len().min(8192)).unwrap_or(bytes);
    let mut hits = 0_usize;
    if memchr::memmem::find(window, &[0x48, 0x83, 0xEC]).is_some()
        || memchr::memmem::find(window, &[0x48, 0x81, 0xEC]).is_some()
    {
        hits += 1;
    }
    if memchr::memmem::find(window, &[0xC6, 0x44, 0x24]).is_some()
        || memchr::memmem::find(window, &[0xC6, 0x84, 0x24]).is_some()
    {
        hits += 1;
    }
    if memchr::memmem::find(window, &[0x48, 0x8D]).is_some() {
        hits += 1;
    }
    hits >= 2
}

/// Count NUL-terminated printable ASCII strings of length `>= 4` in `bytes`.
fn count_nul_ascii_strings(bytes: &[u8]) -> usize {
    let mut count = 0_usize;
    let mut run = 0_usize;
    for &b in bytes {
        if b == 0 {
            if run >= 4 {
                count += 1;
            }
            run = 0;
        } else if b.is_ascii_graphic() || b == b' ' {
            run += 1;
        } else {
            run = 0;
        }
    }
    count
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Build a synthetic Stage 3 (forward `jmp` + inline DLL table + x64 prologue),
    /// wrap it in Stage 2 (junk prefix + `jmp` + stack-key XOR stub), and wrap
    /// Stage 2 in Stage 1 (`call +N` + self-patching `pop r14; rol/not/add; jmp r14`
    /// + rolling XOR+ADD loop).
    fn build_synthetic_two_layer_stage() -> (Vec<u8>, Vec<u8>, Vec<u8>) {
        // --- Stage 3 ---
        let mut stage3 = Vec::new();
        let header_data = b"kernel32.dll\0powershell.exe\0NtTraceEvent\0\0\0";
        stage3.push(0xE9);
        stage3.extend_from_slice(&(header_data.len() as u32).to_le_bytes());
        stage3.extend_from_slice(header_data);
        // x64 code at target: `sub rsp, 0x28`, `lea rcx, [rsp+0x10]`, stack write `"test"`, `ret`
        stage3.extend_from_slice(&[0x48, 0x83, 0xEC, 0x28, 0x48, 0x8D, 0x4C, 0x24, 0x10]);
        for (i, &c) in b"test_payload".iter().enumerate() {
            stage3.extend_from_slice(&[0xC6, 0x44, 0x24, i as u8, c]);
        }
        stage3.push(0xC3);
        stage3.resize(512, 0x00);

        // --- Stage 2 ---
        let xor_key = b"K9!zQp2#Lm7@xR4v";
        let encrypted_s3: Vec<u8> = stage3
            .iter()
            .enumerate()
            .map(|(i, &b)| b ^ xor_key[i % xor_key.len()])
            .collect();
        let mut stage2 = Vec::new();
        stage2.extend_from_slice(&[0x4D, 0x0F, 0x4E, 0xFF]); // junk cmovle r15, r15
        stage2.push(0xE9);
        stage2.extend_from_slice(&(encrypted_s3.len() as u32).to_le_bytes());
        stage2.extend_from_slice(&encrypted_s3);
        // Stub at jmp target: `sub rsp, 0x128`, stack writes for `xor_key`, `lea`, `ret`
        stage2.extend_from_slice(&[0x48, 0x81, 0xEC, 0x28, 0x01, 0x00, 0x00]);
        for (i, &ch) in xor_key.iter().enumerate() {
            let disp = (0x98_u32 + i as u32).to_le_bytes();
            stage2.extend_from_slice(&[0xC6, 0x84, 0x24]);
            stage2.extend_from_slice(&disp);
            stage2.push(ch);
        }
        stage2.extend_from_slice(&[0xC6, 0x84, 0x24, 0xA8, 0x00, 0x00, 0x00, 0x00]);
        stage2.extend_from_slice(&[0x48, 0x8D, 0x8C, 0x24, 0x98, 0x00, 0x00, 0x00, 0xC3]);

        // --- Stage 1 (using R14 instead of R15 to prove register-agnosticism) ---
        // Header (patched form, starting at offset 5):
        //   00: 41 B3 5A                   mov r11b, 0x5A
        //   03: 48 C7 C1 <len32>           mov rcx, stage2.len()
        //   0A: 48 8D 35 09 00 00 00       lea rsi, [rip + 9]   -> 0x11 + 9 = 0x1A
        //   11: 44 30 1C 0E                xor [rsi+rcx], r11b
        //   15: 44 02 1C 0E                add r11b, [rsi+rcx]
        //   19: E2 F6                      loop -10             -> ends at 0x1B (payload at 0x1B = 0x1A + 1)
        let mut hdr = Vec::new();
        hdr.extend_from_slice(&[0x41, 0xB3, 0x5A]);
        hdr.extend_from_slice(&[0x48, 0xC7, 0xC1]);
        hdr.extend_from_slice(&(stage2.len() as u32).to_le_bytes());
        hdr.extend_from_slice(&[0x48, 0x8D, 0x35, 0x09, 0x00, 0x00, 0x00]);
        hdr.extend_from_slice(&[0x44, 0x30, 0x1C, 0x0E]);
        hdr.extend_from_slice(&[0x44, 0x02, 0x1C, 0x0E]);
        hdr.extend_from_slice(&[0xE2, 0xF6]);
        assert_eq!(hdr.len(), 0x1B);

        // Obfuscate first 8 bytes of `hdr` so the tail stub patches them back:
        // dword[0..4] = ror(orig, 7), dword[4..8] = !orig
        let d0 = u32::from_le_bytes(hdr[0..4].try_into().unwrap()).rotate_right(7);
        let d1 = !u32::from_le_bytes(hdr[4..8].try_into().unwrap());
        hdr[0..4].copy_from_slice(&d0.to_le_bytes());
        hdr[4..8].copy_from_slice(&d1.to_le_bytes());

        // Encrypt stage2 in reverse with rolling XOR+ADD (init key = 0x5A).
        let mut enc_s2 = stage2.clone();
        let mut key: u8 = 0x5A;
        for slot in enc_s2.iter_mut().rev() {
            let plain = *slot;
            *slot = plain ^ key;
            key = key.wrapping_add(plain);
        }

        // Assemble Stage 1: `call +rel32` + hdr + enc_s2 + tail stub
        let rel32 = (hdr.len() + enc_s2.len()) as u32;
        let mut stage1 = Vec::new();
        stage1.push(0xE8);
        stage1.extend_from_slice(&rel32.to_le_bytes());
        stage1.extend_from_slice(&hdr);
        stage1.extend_from_slice(&enc_s2);
        // Tail stub: `pop r14` (41 5E), `rol dword [r14+0], 7` (41 C1 46 00 07),
        // junk `eb 01 cc`, `not dword [r14+4]` (41 F7 56 04), `jmp r14` (41 FF E6)
        stage1.extend_from_slice(&[
            0x41, 0x5E, // pop r14
            0x41, 0xC1, 0x46, 0x00, 0x07, // rol dword [r14+0], 7
            0xEB, 0x01, 0xCC, // jmp +1 (junk)
            0x41, 0xF7, 0x56, 0x04, // not dword [r14+4]
            0x41, 0xFF, 0xE6, // jmp r14
        ]);

        (stage1, stage2, stage3)
    }

    /// Wrap raw `.data` bytes inside a minimal valid PE32+ (x86-64) image.
    fn wrap_in_pe64_data_section(data_payload: &[u8]) -> Vec<u8> {
        let mut pe = vec![0_u8; 0x400];
        pe[0..2].copy_from_slice(b"MZ");
        pe[0x3C..0x40].copy_from_slice(&0x80_u32.to_le_bytes());
        pe[0x80..0x84].copy_from_slice(b"PE\0\0");
        pe[0x84..0x86].copy_from_slice(&0x8664_u16.to_le_bytes()); // x86-64
        pe[0x86..0x88].copy_from_slice(&1_u16.to_le_bytes()); // 1 section
        pe[0x94..0x96].copy_from_slice(&0xF0_u16.to_le_bytes()); // SizeOfOptionalHeader
        let opt = 0x98;
        pe[opt..opt + 2].copy_from_slice(&0x20B_u16.to_le_bytes()); // PE32+
        pe[opt + 24..opt + 32].copy_from_slice(&0x1_4000_0000_u64.to_le_bytes());
        let sec = opt + 0xF0;
        pe[sec..sec + 5].copy_from_slice(b".data");
        let raw_size = data_payload.len() as u32;
        pe[sec + 8..sec + 12].copy_from_slice(&raw_size.to_le_bytes());
        pe[sec + 12..sec + 16].copy_from_slice(&0x2000_u32.to_le_bytes());
        pe[sec + 16..sec + 20].copy_from_slice(&raw_size.to_le_bytes());
        pe[sec + 20..sec + 24].copy_from_slice(&0x400_u32.to_le_bytes());
        pe[sec + 36..sec + 40].copy_from_slice(&0xC000_0040_u32.to_le_bytes()); // RW initialized data
        pe.extend_from_slice(data_payload);
        pe
    }

    #[test]
    fn recovers_both_stages_from_synthetic_pe_and_raw_shellcode() {
        let (stage1, stage2, stage3) = build_synthetic_two_layer_stage();

        // Direct shellcode entry point recovers Stage 2 and Stage 3.
        let from_sc = recover_from_shellcode(&stage1);
        assert_eq!(from_sc.len(), 2);
        assert_eq!(from_sc[0].method, "pe-shellcode-stage");
        assert_eq!(from_sc[0].data, stage2);
        assert_eq!(from_sc[1].method, "pe-shellcode-stage/stack-xor");
        assert_eq!(from_sc[1].data, stage3);

        // Standalone Stage 2 recovers Stage 3.
        let standalone = recover_from_shellcode(&stage2);
        assert_eq!(standalone.len(), 1);
        assert_eq!(standalone[0].method, "shellcode-stack-xor");
        assert_eq!(standalone[0].data, stage3);

        // Embedded inside a PE32+ `.data` section with leading padding.
        let mut data_sec = vec![0x00_u8; 0x123];
        data_sec.extend_from_slice(&stage1);
        data_sec.extend_from_slice(&[0xAA_u8; 64]);
        let pe = wrap_in_pe64_data_section(&data_sec);

        let from_pe = recover_from_pe(&pe);
        assert_eq!(from_pe.len(), 2);
        assert_eq!(from_pe[0].offset, 0x400 + 0x123);
        assert_eq!(from_pe[0].data, stage2);
        assert_eq!(from_pe[1].offset, 0x400 + 0x123);
        assert_eq!(from_pe[1].data, stage3);
    }

    #[test]
    fn ignores_random_non_stage_bytes() {
        let noise: Vec<u8> = (0..4096_u32)
            .map(|i| (i.wrapping_mul(1103515245).wrapping_add(12345) >> 16) as u8)
            .collect();
        let pe = wrap_in_pe64_data_section(&noise);
        assert!(recover_from_pe(&pe).is_empty());
        assert!(recover_from_shellcode(&noise).is_empty());
    }

    /// Copycat variant: low register `rbx` (`5B` / `FF E3`), `sub` + `xor`
    /// header patches, rolling `xor` + `sub` plaintext feedback, and an
    /// `rbp`-relative stack key (`C6 45`) decrypting an embedded PE image.
    #[test]
    fn recovers_low_register_sub_feedback_and_rbp_key_pe_payload() {
        let inner_pe = wrap_in_pe64_data_section(&[0x41_u8; 512]);
        let xor_key = b"Ab3#Xy9!Mn5@Qr2$";
        let enc_pe: Vec<u8> = inner_pe
            .iter()
            .enumerate()
            .map(|(i, &b)| b ^ xor_key[i % xor_key.len()])
            .collect();

        // Stage 2: `jmp +enc_pe.len()`, encrypted PE, then `rbp`-relative key writes.
        let mut stage2 = Vec::new();
        stage2.push(0xE9);
        stage2.extend_from_slice(&(enc_pe.len() as u32).to_le_bytes());
        stage2.extend_from_slice(&enc_pe);
        stage2.extend_from_slice(&[0x55, 0x48, 0x89, 0xE5]); // push rbp; mov rbp, rsp
        for (i, &ch) in xor_key.iter().enumerate() {
            stage2.extend_from_slice(&[0xC6, 0x45, (0xC0_u8).wrapping_add(i as u8), ch]);
        }
        stage2.extend_from_slice(&[
            0xC6,
            0x45,
            (0xC0_u8).wrapping_add(xor_key.len() as u8),
            0x00,
        ]);
        stage2.extend_from_slice(&[0x48, 0x8D, 0x4D, 0xC0, 0xC3]);

        // Stage 1 header using `al` key (`B0 3D`), `mov rcx, len`, `lea rsi, [rip+9]`,
        // `xor [rsi+rcx], al` (`30 04 0E`), `sub al, [rsi+rcx]` (`2A 04 0E`), `loop -8` (`E2 F8`).
        let mut hdr = Vec::new();
        hdr.extend_from_slice(&[0xB0, 0x3D]); // mov al, 0x3D
        hdr.extend_from_slice(&[0x48, 0xC7, 0xC1]);
        hdr.extend_from_slice(&(stage2.len() as u32).to_le_bytes());
        hdr.extend_from_slice(&[0x48, 0x8D, 0x35, 0x07, 0x00, 0x00, 0x00]);
        hdr.extend_from_slice(&[0x30, 0x04, 0x0E]); // xor [rsi+rcx], al
        hdr.extend_from_slice(&[0x2A, 0x04, 0x0E]); // sub al, [rsi+rcx]
        hdr.extend_from_slice(&[0xE2, 0xF8]); // loop -8
        assert_eq!(hdr.len(), 0x18);

        // Obfuscate hdr[0..4] with add(0x11223344) (reversed by `sub`) and hdr[4..8] with xor(0x55AA33CC).
        let d0 = u32::from_le_bytes(hdr[0..4].try_into().unwrap()).wrapping_add(0x1122_3344);
        let d1 = u32::from_le_bytes(hdr[4..8].try_into().unwrap()) ^ 0x55AA_33CC;
        hdr[0..4].copy_from_slice(&d0.to_le_bytes());
        hdr[4..8].copy_from_slice(&d1.to_le_bytes());

        // Encrypt stage2 backwards with rolling XOR + SUB.
        let mut enc_s2 = stage2.clone();
        let mut key = 0x3D_u8;
        for slot in enc_s2.iter_mut().rev() {
            let plain = *slot;
            *slot = plain ^ key;
            key = key.wrapping_sub(plain);
        }

        let rel32 = (hdr.len() + enc_s2.len()) as u32;
        let mut stage1 = Vec::new();
        stage1.push(0xE8);
        stage1.extend_from_slice(&rel32.to_le_bytes());
        stage1.extend_from_slice(&hdr);
        stage1.extend_from_slice(&enc_s2);
        // Tail stub: `pop rbx` (5B), `sub dword [rbx+0], 0x11223344` (81 6B 00 ...),
        // `xor dword [rbx+4], 0x55AA33CC` (81 73 04 ...), `jmp rbx` (FF E3).
        stage1.push(0x5B);
        stage1.extend_from_slice(&[0x81, 0x6B, 0x00]);
        stage1.extend_from_slice(&0x1122_3344_u32.to_le_bytes());
        stage1.extend_from_slice(&[0x81, 0x73, 0x04]);
        stage1.extend_from_slice(&0x55AA_33CC_u32.to_le_bytes());
        stage1.extend_from_slice(&[0xFF, 0xE3]);

        let pe = wrap_in_pe64_data_section(&stage1);
        let recovered = recover_from_pe(&pe);
        assert_eq!(recovered.len(), 2);
        assert_eq!(recovered[0].data, stage2);
        assert_eq!(recovered[1].data, inner_pe);
    }

    /// Copycat variant: forward 0-based `xor` + constant-step `add key, imm8`
    /// with `jnz` loop termination.
    #[test]
    fn recovers_forward_constant_step_xor_stage() {
        let mut stage2 = vec![0x48, 0x83, 0xEC, 0x28, 0x48, 0x8D, 0x4C, 0x24, 0x10];
        for (i, &c) in b"forward_stage_ok".iter().enumerate() {
            stage2.extend_from_slice(&[0xC6, 0x44, 0x24, i as u8, c]);
        }
        stage2.push(0xC3);
        stage2.resize(256, 0x90);

        // Header: `mov r10b, 0x21`, `mov ecx, len`, `lea rsi, [rip + 13]`,
        // `xor [rsi+rdx], r10b`, `add r10b, 0x13`, `inc rdx`, `dec rcx`, `jnz -13`.
        let mut hdr = Vec::new();
        hdr.extend_from_slice(&[0x41, 0xB2, 0x21]); // mov r10b, 0x21
        hdr.push(0xB9);
        hdr.extend_from_slice(&(stage2.len() as u32).to_le_bytes()); // mov ecx, len
        hdr.extend_from_slice(&[0x48, 0x8D, 0x35, 0x10, 0x00, 0x00, 0x00]); // lea rsi, [rip + 16]
        hdr.extend_from_slice(&[0x44, 0x30, 0x14, 0x16]); // xor [rsi+rdx], r10b
        hdr.extend_from_slice(&[0x41, 0x80, 0xC2, 0x13]); // add r10b, 0x13
        hdr.extend_from_slice(&[0x48, 0xFF, 0xC2]); // inc rdx
        hdr.extend_from_slice(&[0x48, 0xFF, 0xC9]); // dec rcx
        hdr.extend_from_slice(&[0x75, 0xF0]); // jnz -16
        assert_eq!(hdr.len(), 0x1F);

        let mut enc_s2 = stage2.clone();
        let mut key = 0x21_u8;
        for slot in &mut enc_s2 {
            *slot ^= key;
            key = key.wrapping_add(0x13);
        }

        let rel32 = (hdr.len() + enc_s2.len()) as u32;
        let mut stage1 = Vec::new();
        stage1.push(0xE8);
        stage1.extend_from_slice(&rel32.to_le_bytes());
        stage1.extend_from_slice(&hdr);
        stage1.extend_from_slice(&enc_s2);
        // Tail stub with no-op XOR 0 patch + `jmp r13`
        stage1.extend_from_slice(&[0x41, 0x5D, 0x41, 0x80, 0x75, 0x00, 0x00, 0x41, 0xFF, 0xE5]);

        let recovered = recover_from_shellcode(&stage1);
        assert_eq!(recovered.len(), 1);
        assert_eq!(recovered[0].method, "pe-shellcode-stage");
        assert_eq!(recovered[0].data, stage2);
    }

    #[test]
    fn rejects_malformed_and_truncated_stage_candidates() {
        // Negative rel32, huge rel32, pop rsp (`0x5C`), truncated stubs.
        let bad_cases: &[&[u8]] = &[
            &[0xE8, 0xFF, 0xFF, 0xFF, 0xFF],
            &[0xE8, 0x00, 0x00, 0x00, 0x7F],
            &[0xE8, 0x40, 0x00, 0x00, 0x00],
        ];
        for case in bad_cases {
            assert!(recover_from_shellcode(case).is_empty());
        }
        // `call +0x40` landing on `pop rsp` (`0x5C`) + `jmp rsp` (`FF E4`) must be rejected.
        let mut pop_rsp = vec![0xE8, 0x40, 0x00, 0x00, 0x00];
        pop_rsp.resize(0x45, 0x90);
        pop_rsp.extend_from_slice(&[0x5C, 0xFF, 0xE4]);
        assert!(recover_from_shellcode(&pop_rsp).is_empty());
    }

    #[test]
    fn real_trojanized_tencent_meeting_recovers_stage2_and_stage3() {
        use sha2::{Digest as _, Sha256};

        let Some(pe) = crate::test_corpus::sample("pe/trojanized_tencent_meeting_loader.exe.zst")
        else {
            return;
        };

        let sha_hex = |bytes: &[u8]| -> String {
            Sha256::digest(bytes)
                .iter()
                .map(|b| format!("{b:02x}"))
                .collect()
        };

        let stages = recover_from_pe(&pe);
        assert_eq!(stages.len(), 2, "expected Stage 2 and Stage 3");

        assert_eq!(stages[0].offset, 0x2_FF0D);
        assert_eq!(stages[0].method, "pe-shellcode-stage");
        assert_eq!(stages[0].data.len(), 56_841);
        assert_eq!(
            sha_hex(&stages[0].data),
            "3095c7bba0664e914037c31964b9abf023f5603b95170bba21a4f2eccf30e479"
        );

        assert_eq!(stages[1].offset, 0x2_FF0D);
        assert_eq!(stages[1].method, "pe-shellcode-stage/stack-xor");
        assert_eq!(stages[1].data.len(), 48_992);
        assert_eq!(
            sha_hex(&stages[1].data),
            "82d4bac8cca2419b21ba650b7158ffc65dcd73a657b34f6710ee4827884998df"
        );
        // Exact 0xbe05 Stage 3 body matches the reverse-engineered digest.
        assert_eq!(
            sha_hex(&stages[1].data[..0xBE05]),
            "64b94f3033c864cf1ebde915c98c93b13f574e15436d7844fe248d4780a3f54d"
        );

        // `try_all` surfaces both stages through the top-level dispatcher.
        let outcome = crate::try_all(&pe, &crate::Options::default());
        assert!(
            outcome
                .unpacked
                .iter()
                .any(|u| u.method == "pe-shellcode-stage" && u.data == stages[0].data)
        );
        assert!(
            outcome
                .unpacked
                .iter()
                .any(|u| u.method == "pe-shellcode-stage/stack-xor" && u.data == stages[1].data)
        );

        // Negative integrity control: damaging the tail `pop r15` stub fails closed.
        let mut damaged = pe.clone();
        let stub_at = 0x2_FF0D + 0xDE30;
        damaged[stub_at..stub_at + 4].fill(0x90);
        assert!(
            recover_from_pe(&damaged).is_empty(),
            "damaged tail stub must fail closed"
        );

        // Truncation mid-stage fails closed without panic.
        assert!(recover_from_pe(&pe[..0x3_2000]).is_empty());
    }

    #[test]
    fn decryption_stops_when_the_budget_is_spent() {
        let (stage1, stage2, stage3) = build_synthetic_two_layer_stage();
        let mut budget = stage2.len();
        assert!(try_decode_call_pop_stage(&stage1, 0, &mut budget).is_some());
        assert_eq!(budget, 0);
        assert!(try_decode_call_pop_stage(&stage1, 0, &mut budget).is_none());
        assert!(recover_stack_xor_stage(&stage2, &mut budget).is_none());
        budget = stage3.len();
        assert_eq!(recover_stack_xor_stage(&stage2, &mut budget), Some(stage3));
    }
}
