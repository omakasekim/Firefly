//! Compares every instruction the lifter takes with an emulator (Unicorn) and with a processor (or Rosetta).
//!
//! The forms are not written down by hand: every encoding iced knows is tried with several operands, and what the
//! lifter does not refuse is tested, so nothing can be supported without a test. What the lifter leaves undefined is
//! compared with iced's own table of undefined flags.
//!
//! `semantics.golden` has a hash of the results of each form from a run in which both agreed with the lifter, and
//! `cargo test` compares with these. `FIREFLY_TOOLS=1` asks Unicorn (through `uv`) and the processor (through a C
//! compiler) again, which takes some minutes; `FIREFLY_BLESS=1` does that too and writes the hashes after a change.
//! `FIREFLY_SEED=n` with it asks them with other states, `FIREFLY_ODD=n` with so many odd encodings of each form, and
//! `FIREFLY_TOOLS=processor` leaves out Unicorn, which is slow.
//!
//! A case for the runners: length of the code, whether it is a branch, number of states (u16), 16 bytes of code. A
//! state: 16 registers, flags, 16 vector registers, 256 bytes of memory at 0x20000000. A result: how it ended (256:
//! went on), the instruction pointer, a state.

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::process::Command;

use firefly_ir::interp::{State, mix};
use firefly_ir::{Abi, Expr, Flag, Loc, Seg, Stmt, Term};
use firefly_lift::{Image, One, lift_one};
use iced_x86::{
    Code, Decoder, DecoderOptions, Encoder, FlowControl, Instruction, MemoryOperand, Mnemonic, OpCodeOperandKind,
    OpKind, Register, RflagsBits,
};

const CODE: u64 = 0x1000_0000;
const MEM: u64 = 0x2000_0000;
const SIZE: u64 = 256;
const STATES: usize = 16;
const AF: Loc = Loc::Tmp(0, 1);

struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(1);
        mix(self.0)
    }

    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }

    /// Mostly numbers at the edges of some width.
    fn value(&mut self) -> u64 {
        let edge = [0, 1, 2, 0x7f, 0x80, 0xff, 0x7fff, 0x8000, 0xffff, 0x7fff_ffff, 0x8000_0000, 0xffff_ffff];
        let v = edge[self.below(12) as usize];
        match self.below(8) {
            0 | 1 => v,
            2 => v.wrapping_neg(),
            3 => v << 32 | edge[self.below(12) as usize],
            4 => 1 << self.below(64),
            5 => self.below(70),
            6 => u64::from_le_bytes([edge[self.below(6) as usize] as u8; 8]),
            _ => self.next(),
        }
    }
}

#[derive(Clone, Debug)]
struct Case {
    bytes: Vec<u8>,
    text: String,
    insn: Instruction,
    down: bool,
    /// Made at random, so perhaps with addresses that are never in the arena.
    odd: bool,
}

/// Registers for an operand of a kind, a few to choose from.
fn registers(kind: OpCodeOperandKind) -> Option<Vec<Register>> {
    use OpCodeOperandKind as K;
    use Register::*;
    Some(match kind {
        K::r8_or_mem | K::r8_reg | K::r8_opcode => vec![BL, CL, AH, DIL, BH, AL, R9L],
        K::r16_or_mem | K::r16_reg | K::r16_rm | K::r16_opcode | K::r16_reg_mem => vec![BX, CX, AX, R9W, DX],
        K::r32_or_mem | K::r32_reg | K::r32_rm | K::r32_opcode | K::r32_reg_mem | K::r32_vvvv | K::r32_or_mem_mpx => {
            vec![EBX, ECX, EAX, R9D, EDX]
        }
        K::r64_or_mem | K::r64_reg | K::r64_rm | K::r64_opcode | K::r64_reg_mem | K::r64_vvvv | K::r64_or_mem_mpx => {
            vec![RBX, RCX, RAX, R9, RDX, RSP]
        }
        K::xmm_or_mem | K::xmm_reg | K::xmm_rm => vec![XMM1, XMM2, XMM0, XMM9, XMM1],
        K::al => vec![AL],
        K::cl => vec![CL],
        K::ax => vec![AX],
        K::dx => vec![DX],
        K::eax => vec![EAX],
        K::rax => vec![RAX],
        _ => return Option::None,
    })
}

fn has_memory(kind: OpCodeOperandKind) -> bool {
    use OpCodeOperandKind as K;
    matches!(
        kind,
        K::mem
            | K::r8_or_mem
            | K::r16_or_mem
            | K::r32_or_mem
            | K::r64_or_mem
            | K::xmm_or_mem
            | K::r32_or_mem_mpx
            | K::r64_or_mem_mpx
    )
}

fn immediates(kind: OpCodeOperandKind, counts: bool) -> Option<Vec<i64>> {
    use OpCodeOperandKind as K;
    Some(match kind {
        K::imm8_const_1 => vec![1],
        K::imm8 if counts => vec![0, 1, 2, 5, 7, 8, 9, 12, 15, 16, 17, 18, 27, 31, 32, 33, 48, 63, 64, 65, 200],
        K::imm8 => vec![0, 1, 3, 0x1b, 0x7f, 0x80, 0xe4, 0xff],
        K::imm8sex16 | K::imm8sex32 | K::imm8sex64 => vec![0, 1, 0x7f, -1, -128],
        K::imm16 => vec![0, 8, 0x7fff, 0x8000, 0xffff],
        K::imm32 => vec![0, 1, 0x7fff_ffff, 0x8000_0000, 0xffff_ffff],
        K::imm32sex64 => vec![0, 1, 0x7fff_ffff, -1, -0x8000_0000],
        K::imm64 => vec![0, -1, 0x1234_5678_9abc_def0],
        _ => return None,
    })
}

fn memories() -> Vec<MemoryOperand> {
    use Register::*;
    let m = |base, index, scale, disp: i64, seg| MemoryOperand::new(base, index, scale, disp, 1, false, seg);
    vec![
        m(RDI, None, 1, 0, None),
        m(RSI, R14, 4, 16, None),
        m(RSP, None, 1, 8, None),
        m(RDI, R14, 8, -48, None),
        m(EDI, None, 1, 4, None),
        m(R14, None, 1, 8, FS),
        m(None, R14, 2, 0, GS),
    ]
}

/// All encodings of 64-bit mode with several choices of operands each.
fn cases() -> Vec<Case> {
    let mut out: BTreeMap<Vec<u8>, Case> = BTreeMap::new();
    let mut add = |i: &Instruction| {
        let mut e = Encoder::new(64);
        if e.encode(i, CODE).is_err() {
            return;
        }
        let bytes = e.take_buffer();
        let insn = Decoder::with_ip(64, &bytes, CODE, DecoderOptions::NONE).decode();
        if insn.is_invalid() || insn.len() != bytes.len() {
            return;
        }
        let image = Image::raw(&bytes, CODE, Abi::SysV).unwrap();
        for down in [false, true] {
            if (down && !insn.is_string_instruction()) || lift_one(&image, CODE, down).is_err() {
                continue;
            }
            let mut key = bytes.clone();
            key.push(down.into());
            let text = format!("{insn}{}", if down { " (down)" } else { "" });
            out.insert(key, Case { bytes: bytes.clone(), text, insn, down, odd: false });
        }
    };
    for code in Code::values() {
        let info = code.op_code();
        if !info.mode64() || !info.is_instruction() {
            continue;
        }
        let kinds: Vec<OpCodeOperandKind> = (0..info.op_count()).map(|n| info.op_kind(n)).collect();
        if kinds.iter().any(|k| format!("{k:?}").starts_with("br64")) {
            for to in [CODE, CODE + 40] {
                if let Ok(i) = Instruction::with_branch(code, to) {
                    add(&i);
                }
            }
            continue;
        }
        let string = kinds.iter().any(|k| matches!(k, OpCodeOperandKind::seg_rSI | OpCodeOperandKind::es_rDI));
        if string {
            for (rep, repne) in [(false, false), (true, false), (false, true)] {
                for size in [64u32, 32] {
                    let mut i = Instruction::default();
                    i.set_code(code);
                    for (n, k) in kinds.iter().enumerate() {
                        let n = n as u32;
                        match k {
                            OpCodeOperandKind::seg_rSI => {
                                i.set_op_kind(n, if size == 64 { OpKind::MemorySegRSI } else { OpKind::MemorySegESI })
                            }
                            OpCodeOperandKind::es_rDI => {
                                i.set_op_kind(n, if size == 64 { OpKind::MemoryESRDI } else { OpKind::MemoryESEDI })
                            }
                            k => {
                                if let Some(r) = registers(*k) {
                                    i.set_op_kind(n, OpKind::Register);
                                    i.set_op_register(n, r[0]);
                                }
                            }
                        }
                    }
                    i.set_has_rep_prefix(rep);
                    i.set_has_repne_prefix(repne);
                    add(&i);
                }
            }
            continue;
        }
        if kinds == [OpCodeOperandKind::seg_rBX_al] {
            let mut i = Instruction::default();
            i.set_code(code);
            i.set_op_kind(0, OpKind::Memory);
            i.set_memory_base(Register::RBX);
            i.set_memory_index(Register::AL);
            add(&i);
            continue;
        }
        if code == Code::Int_imm8 {
            add(&Instruction::with1(code, 0x29).unwrap());
            continue;
        }
        if let Some(n) = kinds.iter().position(|k| *k == OpCodeOperandKind::mem_offs) {
            for at in [0, 9, 64] {
                for segment in [Register::None, Register::FS] {
                    let mut i = Instruction::default();
                    i.set_code(code);
                    let reg = registers(kinds[1 - n]).unwrap()[0];
                    i.set_op_kind(1 - n as u32, OpKind::Register);
                    i.set_op_register(1 - n as u32, reg);
                    i.set_op_kind(n as u32, OpKind::Memory);
                    i.set_memory_displ_size(8);
                    i.set_memory_displacement64(if segment == Register::None { MEM + at } else { at });
                    i.set_segment_prefix(segment);
                    add(&i);
                }
            }
            continue;
        }
        use Mnemonic::*;
        let counts = matches!(
            code.mnemonic(),
            Shl | Sal | Shr | Sar | Rol | Ror | Rcl | Rcr | Shld | Shrd | Bt | Bts | Btr | Btc | Rorx
        );
        // Register operands rotate through their choices with different steps, so that equal and different ones,
        // and the implicit registers, all come up.
        for pick in 0..8usize {
            for mem in std::iter::once(Option::None).chain(memories().into_iter().map(Some)) {
                if mem.is_some() && (pick > 1 || !kinds.iter().any(|k| has_memory(*k))) {
                    continue;
                }
                let most = kinds.iter().filter_map(|k| immediates(*k, counts)).map(|v| v.len()).max().unwrap_or(1);
                // The full product would be large and tell nothing new.
                let some = if pick == 0 || (pick == 6 && mem.is_none()) { most } else { 1 };
                for imm in 0..some {
                    let mut i = Instruction::default();
                    i.set_code(code);
                    let mut ok = true;
                    for (n, k) in kinds.iter().enumerate() {
                        let at = n as u32;
                        if let (true, Some(m)) = (has_memory(*k), &mem) {
                            i.set_op_kind(at, OpKind::Memory);
                            i.set_memory_base(m.base);
                            i.set_memory_index(m.index);
                            i.set_memory_index_scale(m.scale);
                            i.set_memory_displacement64(m.displacement as u64);
                            i.set_memory_displ_size(if m.displacement == 0 && m.base != Register::None {
                                0
                            } else {
                                1
                            });
                            i.set_segment_prefix(m.segment_prefix);
                        } else if let Some(r) = registers(*k) {
                            i.set_op_kind(at, OpKind::Register);
                            i.set_op_register(at, r[(pick / (n * 5 + 1) + pick % (n + 2)) % r.len()]);
                        } else if let Some(v) = immediates(*k, counts) {
                            use OpCodeOperandKind as K;
                            let kind = match k {
                                K::imm8sex16 => OpKind::Immediate8to16,
                                K::imm8sex32 => OpKind::Immediate8to32,
                                K::imm8sex64 => OpKind::Immediate8to64,
                                K::imm16 => OpKind::Immediate16,
                                K::imm32 => OpKind::Immediate32,
                                K::imm32sex64 => OpKind::Immediate32to64,
                                K::imm64 => OpKind::Immediate64,
                                _ if n > 0 && matches!(kinds[n - 1], K::imm16) => OpKind::Immediate8_2nd,
                                _ => OpKind::Immediate8,
                            };
                            i.set_op_kind(at, kind);
                            let v = if kind == OpKind::Immediate8_2nd { 0 } else { v[(imm + pick) % v.len()] };
                            if kind == OpKind::Immediate64 {
                                i.set_immediate64(v as u64);
                            } else if i.try_set_immediate_i64(at, v).is_err() {
                                ok = false;
                            }
                        } else {
                            ok = false;
                        }
                    }
                    if ok {
                        add(&i);
                    }
                }
            }
        }
    }
    // Bytes that no assembler writes: prefixes that do nothing or little, other registers.
    let odd = number("FIREFLY_ODD");
    // It counts from here, so another seed has to begin far away.
    let mut rng = Rng(7 + (odd.and(number("FIREFLY_SEED")).unwrap_or(0) << 32));
    let mut of: BTreeMap<Code, Vec<Vec<u8>>> = BTreeMap::new();
    for c in out.values() {
        of.entry(c.insn.code()).or_default().push(c.bytes.clone());
    }
    for list in of.into_values() {
        for _ in 0..odd.unwrap_or(14) {
            let mut b = list[rng.below(list.len() as u64) as usize].clone();
            if rng.below(3) == 0 {
                let at = rng.below(b.len() as u64) as usize;
                b[at] = rng.next() as u8;
            } else {
                for _ in 0..=rng.below(2) {
                    let p = [0x66, 0x67, 0xf2, 0xf3, 0x2e, 0x3e, 0x40, 0x41, 0x44, 0x48, 0x4d, 0x4f];
                    b.insert(0, p[rng.below(12) as usize]);
                }
            }
            b.resize(16, 0x90);
            let insn = Decoder::with_ip(64, &b, CODE, DecoderOptions::NONE).decode();
            b.truncate(insn.len());
            let image = Image::raw(&b, CODE, Abi::SysV).unwrap();
            if insn.is_invalid() || insn.is_string_instruction() || lift_one(&image, CODE, false).is_err() {
                continue;
            }
            let c = Case { text: format!("{insn} (odd)"), bytes: b.clone(), insn, down: false, odd: true };
            b.push(0);
            out.entry(b).or_insert(c);
        }
    }
    out.into_values().collect()
}

/// Every instruction that is lifted must be among the encodings that are tested.
#[test]
fn nothing_untested() {
    let forms: BTreeSet<Code> = cases().iter().map(|c| c.insn.code()).collect();
    let mut rng = Rng(1);
    let mut missing = BTreeSet::new();
    let n = if cfg!(debug_assertions) { 2_000_000 } else { 30_000_000 };
    for _ in 0..n {
        let mut b = rng.next().to_le_bytes().to_vec();
        b.extend(rng.next().to_le_bytes());
        match rng.below(6) {
            0 => b[0] = 0x0f,
            1 => b[..2].copy_from_slice(&[0x66, 0x0f]),
            2 => b[0] = 0xc4,
            3 => b[..2].copy_from_slice(&[0xf3, 0x0f]),
            4 => b[..2].copy_from_slice(&[0xf2, 0x0f]),
            _ => {}
        }
        let insn = Decoder::with_ip(64, &b, CODE, DecoderOptions::NONE).decode();
        if insn.is_invalid() || forms.contains(&insn.code()) {
            continue;
        }
        if lift_one(&Image::raw(&b, CODE, Abi::SysV).unwrap(), CODE, false).is_ok() {
            missing.insert(insn.code());
        }
    }
    assert!(missing.is_empty(), "lifted, but not tested: {missing:?}");
}

/// Encodings that do one thing on one processor and another on the next one, as was seen on them.
#[test]
fn where_processors_differ() {
    let refused = |b: &[u8]| {
        let image = Image::raw(b, CODE, Abi::SysV).unwrap();
        lift_one(&image, CODE, false)
            .err()
            .is_some_and(|e| e.reason.ends_with("on which processors and emulators differ"))
    };
    let pause: [&[u8]; 3] = [&[0xf3, 0x41, 0x90], &[0xf3, 0x49, 0x90], &[0x66, 0xf3, 0x47, 0x90]];
    let movbe: [&[u8]; 2] = [&[0x66, 0x48, 0x0f, 0x38, 0xf0, 0x07], &[0x66, 0x48, 0x0f, 0x38, 0xf1, 0x07]];
    for b in pause.iter().chain(&movbe) {
        assert!(refused(b), "{b:02x?}");
    }
    // Their neighbours, on which all agree.
    let pause: [&[u8]; 3] = [&[0xf3, 0x90], &[0xf3, 0x40, 0x90], &[0x41, 0x90]];
    let movbe: [&[u8]; 2] = [&[0x48, 0x0f, 0x38, 0xf0, 0x07], &[0x66, 0x0f, 0x38, 0xf0, 0x07]];
    for b in pause.iter().chain(&movbe) {
        assert!(!refused(b), "{b:02x?}");
    }
}

/// How it ended: a trap or an address.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum End {
    Trap(u8),
    At(u64),
}

/// Runs the lifted instruction; None if it touches memory outside the arena.
fn run(one: &One, mut s: State, havoc: &mut impl FnMut() -> u128) -> Option<(State, End)> {
    let inside = |a: u64, n: u8| a >= MEM && a <= MEM + SIZE - u64::from(n);
    let check = |s: &State, e: &Expr| {
        let mut ok = true;
        e.visit(&mut |x| {
            if let Expr::Load(n, a) = x {
                ok &= inside(s.eval(a).1 as u64, *n);
            }
        });
        ok
    };
    let mut at = 0;
    for _ in 0..200 {
        let b = &one.blocks[at];
        for st in &b.stmts {
            match st {
                Stmt::Set(l, e) => {
                    if !check(&s, e) {
                        return None;
                    }
                    let v = s.eval(e).1;
                    s.set(*l, v);
                }
                Stmt::Store { bytes, addr, value } => {
                    let a = s.eval(addr).1 as u64;
                    if !inside(a, *bytes) || !check(&s, value) {
                        return None;
                    }
                    let v = s.eval(value).1;
                    s.store(a, *bytes, v);
                }
                Stmt::Havoc(l) => {
                    let v = havoc();
                    s.set(*l, v);
                }
            }
        }
        at = match b.term.as_ref().unwrap() {
            Term::Goto(t) => *t,
            Term::If(c, a, b) => {
                if s.eval(c).1 == 1 {
                    *a
                } else {
                    *b
                }
            }
            Term::Trap(n) => return Some((s, End::Trap(*n))),
            Term::Ret(e) => {
                if !check(&s, e) {
                    return None;
                }
                let to = s.eval(e).1 as u64;
                return Some((s, End::At(to)));
            }
            t => panic!("{t}"),
        };
    }
    None
}

fn flags_of(s: &State, down: bool) -> u64 {
    let f = |f| s.get(Loc::Flag(f)) as u64;
    f(Flag::Cf)
        | 2
        | f(Flag::Pf) << 2
        | (s.get(AF) as u64) << 4
        | f(Flag::Zf) << 6
        | f(Flag::Sf) << 7
        | 0x200
        | u64::from(down) << 10
        | f(Flag::Of) << 11
}

fn dump(s: &State, down: bool) -> Vec<u8> {
    let mut out = Vec::new();
    for r in 0..16 {
        out.extend((s.get(Loc::Reg(r)) as u64).to_le_bytes());
    }
    out.extend(flags_of(s, down).to_le_bytes());
    for x in 0..16 {
        out.extend(s.get(Loc::Xmm(x)).to_le_bytes());
    }
    out.extend((0..SIZE).map(|a| s.byte(MEM + a)));
    out
}

/// `align`: with an operand that is aligned, if a processor insists on it.
fn random_state(r: &mut Rng, c: &Case, align: bool) -> State {
    let mut s = State::default();
    let pointer = |r: &mut Rng| u128::from(MEM + 96 + 16 * r.below(5));
    for n in 0..16 {
        s.set(Loc::Reg(n), r.value().into());
    }
    for n in [4, 6, 7] {
        let p = pointer(r);
        s.set(Loc::Reg(n), p);
    }
    s.set(Loc::Reg(14), r.below(6).into());
    for f in Flag::ALL {
        s.set(Loc::Flag(f), r.below(2).into());
    }
    s.set(AF, r.below(2).into());
    for n in 0..16 {
        s.set(Loc::Xmm(n), u128::from(r.value()) << 64 | u128::from(r.value()));
    }
    s.set(Loc::Base(Seg::Fs), (MEM + 64).into());
    s.set(Loc::Base(Seg::Gs), (MEM + 96).into());
    for a in (0..SIZE).step_by(8) {
        let v = r.value();
        s.store(MEM + a, 8, v.into());
    }
    use Mnemonic::*;
    let m = c.insn.mnemonic();
    if c.insn.is_string_instruction() || matches!(m, Loop | Loope | Loopne | Jrcxz | Jecxz) {
        s.set(Loc::Reg(1), r.below(5).into());
        if r.below(2) == 0 {
            // Equal elements, so that a comparison goes on.
            for a in (0..SIZE).step_by(8) {
                s.store(MEM + a, 8, 0);
            }
            s.set(Loc::Reg(0), 0);
        }
    }
    match m {
        // An index that reaches out of the operand but not out of the arena.
        Bt | Bts | Btr | Btc if c.insn.op0_kind() == OpKind::Memory => {
            for n in [0u8, 1, 2, 3, 9] {
                s.set(Loc::Reg(n), (r.below(600) as i64 - 300) as i128 as u128);
            }
        }
        Cmpxchg if c.insn.op1_register().size() == 4 && r.below(2) == 0 => {
            let v = s.get(Loc::Reg(0)) & 0xffff_ffff;
            s.set(Loc::Reg(0), v);
        }
        Xlatb => {
            s.set(Loc::Reg(3), MEM.into());
        }
        Leave => {
            let p = pointer(r);
            s.set(Loc::Reg(5), p);
        }
        Popfq => {
            let p = s.get(Loc::Reg(4)) as u64;
            let v = s.load(p, 8) & 0xffff_ffff_ffdb_baff;
            s.store(p, 8, v);
        }
        Div | Idiv if r.below(4) != 0 => {
            // A quotient that fits is rare among random numbers.
            let v = r.below(3) as u128;
            s.set(Loc::Reg(2), if v == 2 { u128::MAX } else { v });
            if c.insn.op0_register().size() == 1 || c.insn.memory_size().size() == 1 {
                s.set(Loc::Reg(0), r.below(2000).into());
            }
        }
        Cmpxchg | Cmpxchg8b | Cmpxchg16b if r.below(2) == 0 => {
            // Equal values in both places.
            if c.insn.op0_kind() == OpKind::Memory {
                let half = u8::from(m == Cmpxchg8b) * 4 + 4 * u8::from(m != Cmpxchg8b) * 2;
                let v = s.load(MEM, 8);
                for a in (0..SIZE).step_by(half.into()) {
                    s.store(MEM + a, half, v);
                }
                let keep = u128::from(r.next()) << 32 & firefly_ir::mask(64);
                for n in [0, 2] {
                    s.set(Loc::Reg(n), if half == 4 { v & 0xffff_ffff | keep } else { v });
                }
            } else {
                let v = s.get(Loc::Reg(0));
                for n in [1, 2, 3, 9] {
                    s.set(Loc::Reg(n), v);
                }
            }
        }
        _ => {}
    }
    if let (true, Some(a)) = (align, aligned_operand(&c.insn, &s)) {
        let (base, index) = (c.insn.memory_base(), c.insn.memory_index());
        if base.is_gpr() {
            let l = Loc::Reg(base.number() as u8);
            let v = s.get(l) as u64;
            s.set(l, v.wrapping_sub(a & 15).into());
        } else if index.is_gpr() {
            s.set(Loc::Reg(index.number() as u8), 0);
        }
    }
    s
}

/// The address of an operand that a processor takes only at a multiple of 16. The lifter does not look at that: it is
/// one of its assumptions.
fn aligned_operand(i: &Instruction, s: &State) -> Option<u64> {
    use Mnemonic::*;
    if i.memory_size().size() != 16 || matches!(i.mnemonic(), Movdqu | Movups | Movupd | Lddqu) {
        return None;
    }
    let n = (0..i.op_count()).find(|n| i.op_kind(*n) == OpKind::Memory)?;
    i.virtual_address(n, 0, |r, _, _| {
        Some(match r {
            Register::FS => s.get(Loc::Base(Seg::Fs)) as u64,
            Register::GS => s.get(Loc::Base(Seg::Gs)) as u64,
            r if r.is_gpr() => s.get(Loc::Reg(r.number() as u8)) as u64,
            _ => 0,
        })
    })
}

/// A state before, the result after, and which bits of the result are defined.
#[derive(Clone)]
struct Shot {
    before: Vec<u8>,
    after: Vec<u8>,
    mask: Vec<u8>,
    end: End,
    /// The operand is not aligned as a processor wants it.
    misaligned: bool,
}

fn number(variable: &str) -> Option<u64> {
    std::env::var(variable).ok().map(|s| s.parse().unwrap_or_else(|_| panic!("{variable} is no number")))
}

fn shots(c: &Case) -> Vec<Shot> {
    let image = Image::raw(&c.bytes, CODE, Abi::SysV).unwrap();
    let one = lift_one(&image, CODE, c.down).unwrap();
    let f = firefly_ir::Function { name: "one".into(), addr: CODE, abi: Abi::SysV, blocks: one.blocks.clone() };
    f.check().unwrap_or_else(|e| panic!("{}: {e}", c.text));
    let mut seed = 0xcbf2_9ce4_8422_2325u64 ^ number("FIREFLY_SEED").unwrap_or(0);
    for b in &c.bytes {
        seed = (seed ^ u64::from(*b)).wrapping_mul(0x100_0000_01b3);
    }
    let mut r = Rng(seed);
    let mut out = Vec::new();
    for _ in 0..STATES * 40 {
        if out.len() == STATES {
            break;
        }
        let s = random_state(&mut r, c, out.len() % 2 == 0);
        if one.needs.iter().any(|n| s.eval(n).1 != 1) {
            continue;
        }
        let Some((a, end)) = run(&one, s.clone(), &mut || 0) else { continue };
        let after = dump(&a, c.down && c.insn.mnemonic() != Mnemonic::Popfq);
        let mut mask = vec![0xff; after.len()];
        let mut n = r.next();
        for k in 0..6u32 {
            let mut havoc = || {
                n = mix(n);
                if k == 0 { u128::MAX } else { u128::from(n) << 64 | u128::from(mix(!n)) }
            };
            let (b, other) = run(&one, s.clone(), &mut havoc).expect("the same accesses");
            assert_eq!(end, other, "{}: where it goes is undefined", c.text);
            for ((m, x), y) in mask.iter_mut().zip(&after).zip(dump(&b, c.down)) {
                *m &= !(x ^ y);
            }
        }
        let misaligned = aligned_operand(&c.insn, &s).is_some_and(|a| a % 16 != 0);
        out.push(Shot { before: dump(&s, c.down), after, mask, end, misaligned });
    }
    assert!(c.odd || out.iter().any(|s| !s.misaligned), "{}: never aligned", c.text);
    assert!(out.len() >= 8 || c.odd, "{}: only {} states stay in the arena", c.text, out.len());
    out
}

/// What the flags register changes in the runners apart from the instruction is not compared.
const STATUS: u64 = 0x8d5;
const FLAGS_AT: usize = 128;

fn hash(shots: &[Shot]) -> u64 {
    let mut h = 0xcbf2_9ce4_8422_2325u64;
    let mut byte = |b: u8| h = (h ^ u64::from(b)).wrapping_mul(0x100_0000_01b3);
    for s in shots {
        for (a, m) in s.after.iter().zip(&s.mask) {
            byte(a & m);
            byte(*m);
        }
        format!("{:?}", s.end).bytes().for_each(&mut byte);
    }
    h
}

fn encode(cases: &[(&Case, Vec<Shot>)]) -> Vec<u8> {
    let mut out = Vec::new();
    for (c, shots) in cases {
        let branch = c.insn.flow_control() != FlowControl::Next;
        out.extend([c.bytes.len() as u8, branch.into()]);
        out.extend((shots.len() as u16).to_le_bytes());
        let mut code = c.bytes.clone();
        code.resize(16, 0);
        out.extend(code);
        for s in shots {
            out.extend(&s.before);
        }
    }
    out
}

fn field(at: usize) -> String {
    match at {
        0..128 => format!("{} byte {}", firefly_ir::REGS[at / 8], at % 8),
        128..136 => "flags".into(),
        136..392 => format!("xmm{} byte {}", (at - 136) / 16, (at - 136) % 16),
        _ => format!("memory {:#x}", at - 392),
    }
}

/// Compares what a runner wrote with the lifter. For each case the first difference. `strict` are the instructions
/// with which the runner has to refuse an operand that is not aligned.
fn compare(who: &str, strict: fn(Mnemonic) -> bool, cases: &[(&Case, Vec<Shot>)], got: &[u8]) -> Vec<Option<String>> {
    let mut all_found = Vec::new();
    let size = cases[0].1[0].after.len();
    let count: usize = cases.iter().map(|c| c.1.len()).sum();
    assert_eq!(got.len(), count * (16 + size), "{who} did not answer all cases");
    let mut all = got.chunks_exact(16 + size);
    for (c, shots) in cases {
        let mut found: Option<String> = None;
        for s in shots {
            let r = all.next().unwrap();
            let status = u64::from_le_bytes(r[..8].try_into().unwrap());
            let ip = u64::from_le_bytes(r[8..16].try_into().unwrap());
            let r = &r[16..];
            if found.is_some() {
                continue;
            }
            match s.end {
                // Without an operating system `hlt` just waits; with one it is a protection fault, a signal.
                End::Trap(13) if matches!(status, 256 | 1010 | 1011) => continue,
                // Both take `int1` for an instruction that does not exist.
                // Not a number a Unix system lets a program use.
                End::Trap(0x29) if matches!(status, 1010 | 1011) => continue,
                End::Trap(1) if matches!(status, 3 | 6) => continue,
                End::Trap(n) => {
                    if status != n.into() {
                        found = Some(format!("trap {n} expected, ended with {status}"));
                    }
                    continue;
                }
                End::At(_) if s.misaligned && strict(c.insn.mnemonic()) => {
                    if !matches!(status, 13 | 1010 | 1011) {
                        found = Some(format!("takes an operand that is not aligned, ended with {status}"));
                    }
                    continue;
                }
                // Nothing is mapped where it goes, but it is the right place.
                End::At(a) if status == 1008 && a == ip => {}
                End::At(_) if status != 256 => {
                    found = Some(format!("ended with {status}"));
                    continue;
                }
                End::At(a) if a != ip => {
                    found = Some(format!("goes to {a:#x}, but to {ip:#x} there"));
                    continue;
                }
                End::At(_) => {}
            }
            let call = c.insn.flow_control() == FlowControl::IndirectCall || c.insn.flow_control() == FlowControl::Call;
            for at in 0..size {
                // The language has the push of a call inside the call.
                if call && (at / 8 == 4 || at >= 392) {
                    continue;
                }
                let mut mask = s.mask[at];
                if (FLAGS_AT..FLAGS_AT + 8).contains(&at) {
                    mask &= STATUS.to_le_bytes()[at - FLAGS_AT];
                }
                if (s.after[at] ^ r[at]) & mask != 0 {
                    let was: Vec<String> = (0..17)
                        .map(|n| u64::from_le_bytes(s.before[n * 8..n * 8 + 8].try_into().unwrap()))
                        .map(|v| format!("{v:x}"))
                        .collect();
                    found = Some(format!(
                        "{}: lifter {:02x}, there {:02x} (mask {mask:02x}); registers and flags before: {}",
                        field(at),
                        s.after[at],
                        r[at],
                        was.join(" ")
                    ));
                    break;
                }
            }
        }
        all_found.push(found.map(|f| format!("{who}: {} [{:02x?}]: {f}", c.text, c.bytes)));
    }
    all_found
}

fn dir(name: &str) -> PathBuf {
    let d = Path::new(env!("CARGO_TARGET_TMPDIR")).join(name);
    std::fs::create_dir_all(&d).unwrap();
    d
}

fn here(name: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("tests").join(name)
}

/// Starts a runner; None if its program is not there.
fn start(mut c: Command, what: &str) -> Option<()> {
    match c.output() {
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
            eprintln!("not checked: {what} is not installed");
            None
        }
        Err(e) => panic!("{what}: {e}"),
        Ok(o) => {
            assert!(o.status.success(), "{what}: {}", String::from_utf8_lossy(&o.stderr));
            Some(())
        }
    }
}

fn unicorn(cases: &[(&Case, Vec<Shot>)]) -> Option<Vec<Option<String>>> {
    let d = dir("unicorn");
    let (input, output) = (d.join("in"), d.join("out"));
    std::fs::write(&input, encode(cases)).unwrap();
    let mut c = Command::new("uv");
    c.args(["run", "--no-project", "--quiet", "--with", "unicorn==2.1.4", "python"]);
    c.arg(here("semantics/unicorn_run.py")).arg(&input).arg(&output);
    start(c, "uv (for Unicorn)")?;
    Some(compare("Unicorn", |m| m == Mnemonic::Cmpxchg16b, cases, &std::fs::read(output).unwrap()))
}

fn native(cases: &[(&Case, Vec<Shot>)]) -> Option<Vec<Option<String>>> {
    let mac = cfg!(target_os = "macos");
    if !mac && !cfg!(target_arch = "x86_64") {
        eprintln!("not checked: this processor does not run x86-64 code");
        return None;
    }
    let d = dir("native");
    let (input, output, program) = (d.join("in"), d.join("out"), d.join("run"));
    std::fs::write(&input, encode(cases)).unwrap();
    let mut c = Command::new("cc");
    c.args(["-O1", "-w", "-o"]).arg(&program).arg(here("semantics/native_run.c"));
    if mac {
        // Room for memory with 32-bit addresses.
        c.args(["-arch", "x86_64", "-Wl,-pagezero_size,0x10000", "-Wl,-no_pie"]);
    }
    start(c, "a C compiler")?;
    let mut c = Command::new(&program);
    c.arg(&input).arg(&output);
    start(c, "the native runner")?;
    Some(compare("Processor", |_| !ROSETTA, cases, &std::fs::read(output).unwrap()))
}

/// On a Mac with a processor of Apple, x86-64 code runs in Rosetta, which takes operands that are not aligned.
const ROSETTA: bool = cfg!(all(target_os = "macos", target_arch = "aarch64"));

fn golden() -> PathBuf {
    here("semantics.golden")
}

fn key(c: &Case) -> String {
    let b: String = c.bytes.iter().map(|b| format!("{b:02x}")).collect();
    format!("{b}{}", if c.down { "-" } else { "" })
}

#[test]
fn every_instruction() {
    let cases = cases();
    let all: Vec<(&Case, Vec<Shot>)> = cases.iter().map(|c| (c, shots(c))).filter(|(_, s)| !s.is_empty()).collect();
    let forms: BTreeSet<Code> = cases.iter().map(|c| c.insn.code()).collect();
    let names: BTreeSet<String> = cases.iter().map(|c| format!("{:?}", c.insn.mnemonic()).to_lowercase()).collect();
    println!("{} mnemonics, {} encodings, {} cases", names.len(), forms.len(), all.len());

    let bless = std::env::var_os("FIREFLY_BLESS").is_some();
    let tools = std::env::var("FIREFLY_TOOLS").ok();
    let ask = bless || tools.is_some();
    let without_unicorn = tools.as_deref() == Some("processor");
    let mut wrong = Vec::new();

    // iced's table of undefined flags, a second opinion on what is havoc.
    let mut undefined: BTreeMap<Code, (u64, u32)> = BTreeMap::new();
    for (c, shots) in &all {
        let open = shots.iter().fold(0, |m, s| m | !u64::from_le_bytes(s.mask[128..136].try_into().unwrap()));
        let table = c.insn.rflags_undefined();
        let e = undefined.entry(c.insn.code()).or_default();
        e.0 |= open;
        e.1 |= table;
    }
    for (code, (open, table)) in undefined {
        let bits = [
            (RflagsBits::CF, 0),
            (RflagsBits::PF, 2),
            (RflagsBits::AF, 4),
            (RflagsBits::ZF, 6),
            (RflagsBits::SF, 7),
            (RflagsBits::OF, 11),
        ];
        let table = bits.iter().fold(0u64, |m, (b, n)| m | u64::from(table & b != 0) << n);
        if open != table && !known_difference(code, open) {
            wrong.push(format!("{code:?}: undefined flags {open:#x}, in the table of iced {table:#x}"));
        }
    }

    let u = if ask && !without_unicorn { unicorn(&all) } else { None };
    let straight: Vec<(&Case, Vec<Shot>)> = all
        .iter()
        .filter(|(c, _)| {
            c.insn.flow_control() == FlowControl::Next
                || matches!(c.insn.mnemonic(), Mnemonic::Int3 | Mnemonic::Int1 | Mnemonic::Int)
        })
        .filter(|(c, _)| !matches!(c.insn.segment_prefix(), Register::FS | Register::GS))
        // The code is at another address there.
        .filter(|(c, _)| !c.insn.is_ip_rel_memory_operand())
        .cloned()
        .collect();
    let n = if ask { native(&straight) } else { None };
    assert!(!ask || ((u.is_some() || without_unicorn) && n.is_some()), "a tool is missing");
    let both = u.is_some() && n.is_some();
    println!("compared with Unicorn: {}, with a processor: {}", u.is_some(), n.is_some());
    // A runner may be wrong, or not know an instruction, only where it is known for that, and only if the other one
    // agrees with the lifter on the same case.
    let mut right: BTreeSet<String> = BTreeSet::new();
    let mut bad: Vec<(String, bool, String, &Case)> = Vec::new();
    for (cases, answers, of_unicorn) in [(&all, &u, true), (&straight, &n, false)] {
        for ((c, _), a) in cases.iter().zip(answers.iter().flatten()) {
            match a {
                None => {
                    right.insert(key(c));
                }
                Some(w) => bad.push((key(c), of_unicorn, w.clone(), c)),
            }
        }
    }
    for (k, of_unicorn, w, c) in bad {
        let excused = if of_unicorn { unicorn_is_wrong(c) } else { ROSETTA && rosetta_is_wrong(c) };
        // With a segment only Unicorn runs it, and the same instruction without one is tested by both.
        let segment = matches!(c.insn.segment_prefix(), Register::FS | Register::GS);
        if !(excused && (right.contains(&k) || segment || !both)) {
            wrong.push(w);
        }
    }
    if !wrong.is_empty() {
        std::fs::write(dir("wrong").join("all.txt"), wrong.join("\n")).unwrap();
        // One example of each mnemonic.
        let mut groups: BTreeMap<String, (usize, &String)> = BTreeMap::new();
        for w in &wrong {
            groups.entry(w.split([' ', ',']).take(2).collect::<Vec<_>>().join(" ")).or_insert((0, w)).0 += 1;
        }
        let shown: Vec<String> = groups.values().map(|(n, w)| format!("{n} like {w}")).collect();
        panic!("{} differences\n{}", wrong.len(), shown.join("\n"));
    }

    if ["FIREFLY_SEED", "FIREFLY_ODD"].iter().any(|v| number(v).is_some()) {
        assert!(ask && !bless, "FIREFLY_SEED and FIREFLY_ODD only go with FIREFLY_TOOLS");
        return;
    }
    let mut now: BTreeMap<String, u64> = BTreeMap::new();
    for (c, s) in &all {
        let h = now.entry(format!("{:?}", c.insn.code())).or_default();
        *h = mix(*h ^ hash(s));
    }
    if bless {
        let text: String = now.iter().map(|(k, h)| format!("{k} {h:016x}\n")).collect();
        std::fs::write(golden(), text).unwrap();
        return;
    }
    let text = std::fs::read_to_string(golden()).unwrap();
    let old: BTreeMap<String, u64> = text
        .lines()
        .filter_map(|l| l.split_once(' '))
        .map(|(k, h)| (k.into(), u64::from_str_radix(h, 16).unwrap()))
        .collect();
    let changed: Vec<&String> = old.keys().chain(now.keys()).filter(|k| old.get(*k) != now.get(*k)).collect();
    assert!(changed.is_empty(), "not as they were when they were compared: {changed:?}");
}

/// Where the manual says more than the table of iced, which does not look at the count.
fn known_difference(code: Code, open: u64) -> bool {
    use Mnemonic::*;
    let size = code.op_code().op_kind(0);
    let word = size == OpCodeOperandKind::r16_or_mem;
    let byte = size == OpCodeOperandKind::r8_or_mem;
    match code.mnemonic() {
        // "undefined for SHL and SHR instructions where the count is greater than or equal to the size"
        Shl | Sal | Shr => (word || byte) && open == 0x811,
        // "If the count is greater than the operand size, the flags are undefined."
        Shld | Shrd => word && open == 0x8d5,
        _ => false,
    }
}

/// Unicorn 2.1.4 is made from an old QEMU with these errors, all corrected there since.
fn unicorn_is_wrong(c: &Case) -> bool {
    use Mnemonic::*;
    match c.insn.mnemonic() {
        // The carry flag of blsi is the wrong way round.
        Blsi => true,
        // Indexes at the end of the operand and beyond, and upper halves that are not cut off.
        Bextr | Bzhi => true,
        Pdep => c.insn.op0_register().size() == 4,
        // It does not know the second encoding of test.
        Test => c.insn.op1_kind() != OpKind::Register,
        // With a REX prefix it takes spl for ah, and an extension of the opcode for one of a register.
        Lahf | Sahf => c.bytes.len() > 1,
        Mov => c.odd && c.insn.op1_kind() != OpKind::Register,
        _ => false,
    }
}

/// Rosetta does not know some instructions, and sets flags that hardly any program looks at in its own way.
fn rosetta_is_wrong(c: &Case) -> bool {
    use Mnemonic::*;
    matches!(c.insn.mnemonic(), Adcx | Adox | Prefetchw | Nop | Cmpxchg | Ptest)
}
