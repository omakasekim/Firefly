//! One pass over the instructions: which addresses and numbers they name, and which strings they build.
//!
//! It goes from the start of every function to the next one, without following jumps. Data between instructions is
//! read as code, so what it finds are signs; nothing of it goes into a proof.

use std::collections::{BTreeMap, BTreeSet};

use firefly_lift::{Arch, Found, Image};
use iced_x86::{Decoder, DecoderOptions, FlowControl, Instruction, Mnemonic, OpKind, Register};

use crate::strings::printable;

const MOST: usize = 30_000_000;
const MOST_NUMBERS: usize = 2_000_000;
const MOST_STACK: usize = 10_000;

#[derive(Default)]
pub(crate) struct Code {
    /// For an address in the file, the functions that name it.
    pub uses: BTreeMap<u64, BTreeSet<u64>>,
    /// Numbers of 32 bits and more in instructions: value, instruction, function.
    pub numbers: Vec<(u64, u64, Option<u64>)>,
    pub stack: Vec<Stacked>,
    /// Instructions that ordinary programs seldom have, by what they are for.
    pub odd: BTreeMap<Odd, Vec<u64>>,
    pub notes: Vec<String>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum Odd {
    Syscall,
    /// `fs:[30h]`, `gs:[60h]`
    Peb,
    Timing,
    Hypervisor,
    DebugTrap,
    /// A byte in memory is changed by xor, in a loop.
    XorLoop,
}

pub(crate) struct Stacked {
    pub text: String,
    pub wide: bool,
    pub addr: u64,
    pub function: Option<u64>,
}

pub(crate) fn sweep(img: &Image, found: &[Found]) -> Code {
    let mut c = Code::default();
    let bits = match img.arch {
        Arch::X86_64 => 64,
        Arch::X86 => 32,
        _ => return c,
    };
    let starts: Vec<u64> = found.iter().filter(|f| !f.stub).map(|f| f.addr).collect();
    let mut left = MOST;
    for s in img.segments.iter().filter(|s| s.exec) {
        let Some(end) = s.addr.checked_add(s.file_size.min(s.size)) else { continue };
        let from = usize::try_from(s.offset).unwrap_or(usize::MAX);
        let len = usize::try_from(s.file_size.min(s.size)).unwrap_or(usize::MAX);
        let Some(data) = from.checked_add(len).and_then(|e| img.data().get(from..e)) else { continue };
        let first = starts.partition_point(|a| *a < s.addr);
        let last = starts.partition_point(|a| *a < end);
        // What is before the first function may be the headers of the file. Without functions all of it is read.
        let mut ranges: Vec<(u64, u64, Option<u64>)> = Vec::new();
        for n in first..last {
            let to = if n + 1 < last { starts[n + 1] } else { end };
            ranges.push((starts[n], to, Some(starts[n])));
        }
        if ranges.is_empty() {
            ranges.push((s.addr, end, None));
        }
        for (a, b, f) in ranges {
            let part = &data[(a - s.addr) as usize..(b - s.addr) as usize];
            c.function(img, Decoder::with_ip(bits, part, a, DecoderOptions::NONE), f, &mut left);
            if left == 0 {
                c.notes.push(format!("only the first {MOST} instructions were looked at"));
                return c;
            }
        }
    }
    c
}

/// What instructions of a function have put on the stack and into registers.
#[derive(Default)]
struct Frame {
    /// Distance of rsp from the start of the function, as far as push, pop, add and sub say.
    sp: i64,
    regs: BTreeMap<Register, Vec<u8>>,
    /// For a base register and distance: the byte and the instruction that wrote it.
    bytes: BTreeMap<(Register, i64), (u8, u64)>,
}

impl Code {
    fn function(&mut self, img: &Image, mut d: Decoder, f: Option<u64>, left: &mut usize) {
        let mut frame = Frame::default();
        let mut i = Instruction::default();
        let mut xors: Vec<u64> = Vec::new();
        while d.can_decode() && *left > 0 {
            d.decode_out(&mut i);
            *left -= 1;
            if i.is_invalid() {
                continue;
            }
            self.numbers(img, &i, f);
            self.odd(&i);
            let at = i.ip();
            if i.mnemonic() == Mnemonic::Xor
                && i.op0_kind() == OpKind::Memory
                && i.memory_size().size() == 1
                && i.op1_kind() != OpKind::Memory
            {
                xors.push(at);
            }
            // Decoded in a register and written back.
            if i.mnemonic() == Mnemonic::Xor
                && i.op0_kind() == OpKind::Register
                && i.op1_kind() == OpKind::Immediate8
                && i.op0_register().size() == 1
            {
                xors.push(at);
            }
            if i.op0_kind() == OpKind::NearBranch64 || i.op0_kind() == OpKind::NearBranch32 {
                let to = i.near_branch_target();
                if i.flow_control() == FlowControl::ConditionalBranch
                    && to < at
                    && let Some(x) = xors.iter().find(|x| (to..at).contains(*x))
                {
                    self.odd.entry(Odd::XorLoop).or_default().push(*x);
                    xors.clear();
                }
            }
            self.stacked(img, &i, &mut frame, f);
            if i.flow_control() == FlowControl::Return {
                self.flush(&mut frame, f);
                frame = Frame::default();
            }
        }
        self.flush(&mut frame, f);
    }

    fn numbers(&mut self, img: &Image, i: &Instruction, f: Option<u64>) {
        for n in 0..i.op_count() {
            let v = match i.op_kind(n) {
                OpKind::Immediate32 => u64::from(i.immediate32()),
                OpKind::Immediate32to64 => i.immediate32to64() as u64,
                OpKind::Immediate64 => i.immediate64(),
                // `lea eax, [rax+rbx-28955B88h]` adds a constant.
                OpKind::Memory => i.memory_displacement64(),
                _ => continue,
            };
            if v < 0x1000 {
                continue;
            }
            if img.segment_at(v).is_some() {
                if self.uses.len() < MOST_NUMBERS {
                    self.uses.entry(v).or_default().extend(f);
                }
            } else if (i.op_kind(n) != OpKind::Memory || i.mnemonic() == Mnemonic::Lea)
                && self.numbers.len() < MOST_NUMBERS
            {
                self.numbers.push((v, i.ip(), f));
            }
        }
    }

    fn odd(&mut self, i: &Instruction) {
        use Mnemonic::*;
        let plain = i.memory_base() == Register::None && i.memory_index() == Register::None;
        let teb = i.op_count() > 0
            && plain
            && matches!((i.memory_segment(), i.memory_displacement64()), (Register::FS, 0x30) | (Register::GS, 0x60))
            && (0..i.op_count()).any(|n| i.op_kind(n) == OpKind::Memory);
        let what = match i.mnemonic() {
            _ if teb => Odd::Peb,
            Syscall | Sysenter => Odd::Syscall,
            Rdtsc | Rdtscp | Rdpmc => Odd::Timing,
            Cpuid | Vmcall | Sidt | Sgdt | Sldt | Str => Odd::Hypervisor,
            Int if i.immediate8() == 0x2d => Odd::DebugTrap,
            Int1 => Odd::DebugTrap,
            _ => return,
        };
        let v = self.odd.entry(what).or_default();
        if v.len() < 1000 {
            v.push(i.ip());
        }
    }

    fn stacked(&mut self, img: &Image, i: &Instruction, fr: &mut Frame, f: Option<u64>) {
        use Mnemonic::*;
        let at = i.ip();
        let stack = |r: Register| matches!(r.full_register(), Register::RSP);
        // What a source operand is, if that is known.
        let source = |n: u32, size: usize, regs: &BTreeMap<Register, Vec<u8>>| -> Option<Vec<u8>> {
            match i.op_kind(n) {
                OpKind::Register => {
                    let r = i.op_register(n);
                    let v = regs.get(&r.full_register())?;
                    let high = matches!(r, Register::AH | Register::BH | Register::CH | Register::DH);
                    v.get(usize::from(high)..usize::from(high) + size).map(<[u8]>::to_vec)
                }
                OpKind::Memory if i.is_ip_rel_memory_operand() => img.constant(i.memory_displacement64(), size),
                _ => i.try_immediate(n).ok().map(|v| v.to_le_bytes()[..size.min(8)].to_vec()),
            }
        };
        match i.mnemonic() {
            Mov | Movaps | Movups | Movapd | Movupd | Movdqa | Movdqu | Movq | Movd | Movsd | Movss => {
                if i.op0_kind() == OpKind::Memory {
                    let size = i.memory_size().size();
                    let base = i.memory_base().full_register();
                    if base == Register::None || i.memory_index() != Register::None || i.is_ip_rel_memory_operand() {
                        return;
                    }
                    let d = (i.memory_displacement64() as i64).wrapping_add(if stack(base) { fr.sp } else { 0 });
                    match source(1, size, &fr.regs) {
                        Some(v) => self.write(fr, (base, d), &v, at, f),
                        None => {
                            for k in 0..size as i64 {
                                fr.bytes.remove(&(base, d.wrapping_add(k)));
                            }
                        }
                    }
                    return;
                }
                if i.op0_kind() == OpKind::Register {
                    let r = i.op0_register();
                    let size = r.size().min(16);
                    let v = source(1, size, &fr.regs);
                    match v {
                        // Writing 32 bits clears the upper half; for shorter writes the rest is as it was.
                        Some(mut v) if size >= 4 => {
                            v.resize(16, 0);
                            fr.regs.insert(r.full_register(), v);
                        }
                        _ => {
                            fr.regs.remove(&r.full_register());
                        }
                    }
                    self.moved(fr, r, f);
                    return;
                }
            }
            Push => {
                let size = if i.code().op_code_size() == 32 { 4 } else { 8 };
                fr.sp -= size as i64;
                match source(0, size, &fr.regs) {
                    Some(v) => self.write(fr, (Register::RSP, fr.sp), &v, at, f),
                    None => (0..size as i64).for_each(|k| {
                        fr.bytes.remove(&(Register::RSP, fr.sp + k));
                    }),
                }
                return;
            }
            Pop => fr.sp += if i.op0_register().size() == 4 { 4 } else { 8 },
            Add | Sub if i.op0_kind() == OpKind::Register && stack(i.op0_register()) => {
                if let Ok(n) = i.try_immediate(1) {
                    fr.sp = fr.sp.wrapping_add(if i.mnemonic() == Add { n as i64 } else { (n as i64).wrapping_neg() });
                }
                return;
            }
            Xor if i.op0_kind() == OpKind::Register
                && i.op1_kind() == OpKind::Register
                && i.op0_register() == i.op1_register() =>
            {
                fr.regs.insert(i.op0_register().full_register(), vec![0; 16]);
                self.moved(fr, i.op0_register(), f);
                return;
            }
            Call => {
                // The callee may change every register; the strings are finished, as a rule.
                fr.regs.clear();
                return;
            }
            Cmp | Test => return,
            _ => {}
        }
        if i.op_count() > 0 && i.op0_kind() == OpKind::Register {
            fr.regs.remove(&i.op0_register().full_register());
            self.moved(fr, i.op0_register(), f);
        }
    }

    /// A register that is the base of what was written gets another value.
    fn moved(&mut self, fr: &mut Frame, r: Register, f: Option<u64>) {
        let r = r.full_register();
        if r != Register::RSP && fr.bytes.range((r, i64::MIN)..=(r, i64::MAX)).next().is_some() {
            self.flush(fr, f);
        }
    }

    fn write(&mut self, fr: &mut Frame, (base, d): (Register, i64), v: &[u8], at: u64, f: Option<u64>) {
        // Something new at the same place: what was there is finished.
        let other = |(k, b): (usize, &u8)| fr.bytes.get(&(base, d.wrapping_add(k as i64))).is_some_and(|o| o.0 != *b);
        if v.iter().enumerate().any(other) {
            self.flush(fr, f);
        }
        if fr.bytes.len() < 1 << 16 {
            for (k, b) in v.iter().enumerate() {
                fr.bytes.insert((base, d.wrapping_add(k as i64)), (*b, at));
            }
        }
    }

    /// Takes the strings out of what was written.
    fn flush(&mut self, fr: &mut Frame, function: Option<u64>) {
        let all: Vec<((Register, i64), (u8, u64))> = std::mem::take(&mut fr.bytes).into_iter().collect();
        let mut n = 0;
        while n < all.len() && self.stack.len() < MOST_STACK {
            let mut run = vec![all[n].1];
            while let Some(next) = all.get(n + run.len())
                && next.0.0 == all[n].0.0
                && all[n].0.1.checked_add(run.len() as i64) == Some(next.0.1)
            {
                run.push(next.1);
            }
            n += run.len();
            let mut k = 0;
            while k < run.len() {
                let narrow = run[k..].iter().take_while(|b| printable(b.0)).count();
                let wide = run[k..].as_chunks::<2>().0.iter().take_while(|b| printable(b[0].0) && b[1].0 == 0).count();
                let (wide, count, step) = if wide >= 4 { (true, wide, 2) } else { (false, narrow, 1) };
                if count < 4 {
                    k += narrow.max(1);
                    continue;
                }
                let part = &run[k..k + count * step];
                let text: String = part.iter().step_by(step).map(|b| char::from(b.0)).collect();
                // One immediate alone that happens to be printable is no string.
                let writes: BTreeSet<u64> = part.iter().map(|b| b.1).collect();
                let ends = run.get(k + part.len()).is_none_or(|b| b.0 == 0);
                // Four or five letters are often numbers side by side; then it has to look like a name.
                let name = |c: char| c.is_ascii_alphanumeric() || "._-/\\%:".contains(c);
                if ends && (writes.len() > 1 || count >= 8) && (count >= 6 || text.chars().all(name)) {
                    let addr = writes.first().copied().unwrap_or(0);
                    self.stack.push(Stacked { text, wide, addr, function });
                }
                k += part.len();
            }
        }
    }
}

trait Size {
    fn op_code_size(self) -> u32;
}

impl Size for iced_x86::Code {
    /// The width of a push.
    fn op_code_size(self) -> u32 {
        use iced_x86::Code::*;
        if matches!(self, Push_r32 | Pushd_imm8 | Pushd_imm32 | Push_rm32) { 32 } else { 64 }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use firefly_ir::Abi;

    fn stack(code: &[u8]) -> Vec<(String, bool)> {
        let img = Image::raw(code, 0x1000, Abi::SysV).unwrap();
        let c = sweep(&img, &firefly_lift::functions(&img));
        c.stack.into_iter().map(|s| (s.text, s.wide)).collect()
    }

    #[test]
    fn bytes_words_and_pushes() {
        // mov byte [rsp-8+n], "calc"[n]; and a zero
        let mut c = Vec::new();
        for (n, b) in b"calc\0".iter().enumerate() {
            c.extend([0xc6, 0x44, 0x24, 0xf8 + n as u8, *b]);
        }
        c.push(0xc3);
        assert_eq!(stack(&c), [("calc".to_string(), false)]);
        // mov rax, "ws2_32.d"; push 0x6c6c; push rax
        let mut c = vec![0x68, 0x6c, 0x6c, 0, 0, 0x48, 0xb8];
        c.extend(b"ws2_32.d");
        c.extend([0x50, 0xc3]);
        assert_eq!(stack(&c), [("ws2_32.dll".to_string(), false)]);
        // Wide: mov dword [rbp-10h], 'c\0m\0'; mov dword [rbp-0ch], 'd\0.\0'
        let c = [
            0xc7, 0x45, 0xf0, b'c', 0, b'm', 0, 0xc7, 0x45, 0xf4, b'd', 0, b'.', 0, 0xc7, 0x45, 0xf8, 0, 0, 0, 0, 0xc3,
        ];
        assert_eq!(stack(&c), [("cmd.".to_string(), true)]);
    }

    #[test]
    fn no_string() {
        // One immediate, and bytes that are not beside each other.
        assert!(stack(&[0xc7, 0x45, 0xf0, b'a', b'b', b'c', b'd', 0xc3]).is_empty());
        assert!(stack(&[0xc6, 0x45, 0xf0, b'a', 0xc6, 0x45, 0xf2, b'b', 0xc3]).is_empty());
    }
}
