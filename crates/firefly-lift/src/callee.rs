//! What a look at its code tells about a callee. A name is only believed if the code is in another file: anybody can
//! write any name into a file.

use std::collections::BTreeSet;

use iced_x86::{FlowControl, Instruction, Mnemonic, OpKind, Register};

use crate::explore::Explorer;
use crate::print;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Callee {
    /// Follows the calling convention, as far as one can see.
    Function,
    /// A function that a large frame needs. The function that calls it goes on with values in registers that other
    /// callees may change.
    Probe(&'static Probe),
    /// Goes on at the address in this register and changes nothing that a callee sees. Compilers write such code to
    /// keep the processor from guessing where an indirect call goes. One kind leaves the address in the 8 bytes below
    /// the stack pointer.
    Thunk { to: u8, leaves: bool },
    /// Takes or changes its return address before it could return: the call is a jump.
    Jump,
}

/// What a stack probe does, apart from touching the pages of the stack below the stack pointer.
#[derive(Debug, PartialEq, Eq)]
pub(crate) struct Probe {
    /// A jump has the number of the line that it goes to.
    code: &'static [&'static str],
    /// The registers that it saves under its return address. None if that is not known.
    pub saves: Option<&'static [u8]>,
    /// The registers that it changes.
    pub changes: &'static [u8],
    /// Whether it writes zeros to the pages that it touches, and does not only read them.
    pub writes: bool,
}

/// By name, from another library. Microsoft allows it to change `r10`, `r11` and the flags.
pub(crate) const IMPORTED: Probe = Probe { code: &[], saves: None, changes: &[10, 11], writes: true };

/// The last one is from macOS, whose assembler puts one more underscore in front.
const IMPORTED_NAMES: [&str; 3] = ["__chkstk", "___chkstk_ms", "___chkstk_darwin"];

const PROBES: [Probe; 3] = [
    // Of Microsoft's C library.
    Probe {
        code: &[
            "sub rsp, 0x10",
            "mov [rsp], r10",
            "mov [rsp+8], r11",
            "xor r11, r11",
            "lea r10, [rsp+0x18]",
            "sub r10, rax",
            "cmovb r10, r11",
            "mov r11, [gs:0x10]",
            "cmp r10, r11",
            "jae 15",
            "and r10w, 0xf000",
            "lea r11, [r11-0x1000]",
            "mov byte [r11], 0",
            "cmp r10, r11",
            "jne 11",
            "mov r10, [rsp]",
            "mov r11, [rsp+8]",
            "add rsp, 0x10",
            "ret",
        ],
        saves: Some(&[11, 10]),
        changes: &[],
        writes: true,
    },
    // Of LLVM and GCC for Windows.
    Probe {
        code: &[
            "push rcx",
            "push rax",
            "cmp rax, 0x1000",
            "lea rcx, [rsp+0x18]",
            "jb 10",
            "sub rcx, 0x1000",
            "test [rcx], rcx",
            "sub rax, 0x1000",
            "cmp rax, 0x1000",
            "ja 5",
            "sub rcx, rax",
            "test [rcx], rcx",
            "pop rax",
            "pop rcx",
            "ret",
        ],
        saves: Some(&[1, 0]),
        changes: &[],
        writes: false,
    },
    // Of older Rust programs for Linux.
    Probe {
        code: &[
            "push rbp",
            "mov rbp, rsp",
            "mov r11, rax",
            "cmp r11, 0x1000",
            "jbe 10",
            "sub rsp, 0x1000",
            "test [rsp+8], rsp",
            "sub r11, 0x1000",
            "cmp r11, 0x1000",
            "ja 5",
            "sub rsp, r11",
            "test [rsp+8], rsp",
            "add rsp, rax",
            "leave",
            "ret",
        ],
        saves: Some(&[5]),
        changes: &[11],
        writes: false,
    },
];

/// Functions that do not come back. Of an import by ordinal the name is not known, and then the code behind the call
/// is followed, which is never wrong. If the function is in the file its code has a say, too.
const GONE: [&str; 40] = [
    "abort",
    "exit",
    "_exit",
    "_Exit",
    "quick_exit",
    "__stack_chk_fail",
    "__stack_chk_fail_local",
    "__assert_fail",
    "__assert_rtn",
    "__assert",
    "err",
    "errc",
    "errx",
    "verr",
    "verrc",
    "verrx",
    "__fortify_fail",
    "__chk_fail",
    "__cxa_throw",
    "__cxa_rethrow",
    "__cxa_bad_cast",
    "__cxa_bad_typeid",
    "__cxa_pure_virtual",
    "__cxa_throw_bad_array_new_length",
    "_ZSt9terminatev",
    "_Unwind_Resume",
    "longjmp",
    "_longjmp",
    "siglongjmp",
    "pthread_exit",
    "thrd_exit",
    "_CxxThrowException",
    "_invoke_watson",
    "_invalid_parameter_noinfo_noreturn",
    "KeBugCheckEx",
    "ExitProcess",
    "ExitThread",
    "FatalExit",
    "RtlFailFast",
    "__report_gsfailure",
];

/// Functions that may return a second time, long after the first. By then the function has changed variables on its
/// stack that a normal callee would have left alone.
const TWICE: [&str; 15] = [
    "setjmp",
    "_setjmp",
    "__setjmp",
    "sigsetjmp",
    "_sigsetjmp",
    "__sigsetjmp",
    "_setjmpex",
    "__intrinsic_setjmp",
    "__intrinsic_setjmpex",
    "savectx",
    "vfork",
    "_vfork",
    "__vfork",
    "getcontext",
    "RtlCaptureContext",
];

/// A name without the version that ELF files have behind it.
pub(crate) fn plain(name: &str) -> &str {
    name.split('@').next().unwrap_or(name)
}

/// Whether the function does not come back, as its name says.
pub(crate) fn is_gone(name: &str) -> bool {
    GONE.contains(&name)
}

pub(crate) fn is_twice(name: &str) -> bool {
    TWICE.contains(&name)
}

pub(crate) fn is_imported_probe(name: &str) -> bool {
    IMPORTED_NAMES.contains(&name)
}

/// The number of a 64-bit register that is neither `rsp` nor `rip`.
fn wide(r: Register) -> Option<u8> {
    (r.is_gpr64() && r != Register::RSP).then(|| r.number() as u8)
}

impl Explorer<'_> {
    pub(crate) fn callee(&mut self, at: u64) -> Callee {
        if let Some(c) = self.callees.get(&at) {
            return *c;
        }
        // Behind a table of jumps, with which some linkers can exchange single functions.
        let mut to = at;
        for _ in 0..4 {
            match self.decode(to) {
                Ok(i) if i.mnemonic() == Mnemonic::Jmp && i.op0_kind() == OpKind::NearBranch64 => {
                    to = i.near_branch_target();
                }
                _ => break,
            }
        }
        let c = if let Some(p) = PROBES.iter().find(|p| self.reads(to, p.code)) {
            Callee::Probe(p)
        } else if let Some((to, leaves)) = self.thunk(to) {
            Callee::Thunk { to, leaves }
        } else if self.drops_return(at) {
            Callee::Jump
        } else {
            Callee::Function
        };
        self.callees.insert(at, c);
        c
    }

    /// Whether the code of a function shows a way back to its caller, or may have one that is not looked at here: where a
    /// table of jumps leads, imports that are not known to stay away, and code that the file does not have.
    pub(crate) fn comes_back(&mut self, entry: u64, deep: u8) -> bool {
        if let Some(b) = self.backs.get(&entry) {
            return *b;
        }
        // While that is open, of a function that calls itself: the code behind such a call is looked at as well.
        self.backs.insert(entry, true);
        // What such code leads to is not in this file, and nothing is known of it.
        let stub = self.import_at(entry).is_some();
        let mut seen = BTreeSet::new();
        let mut paths = vec![entry];
        while let Some(mut at) = paths.pop() {
            while seen.insert(at) {
                // Every step counts, so that a file with very many functions does not take forever. What was not looked at
                // may be a way back.
                if seen.len() > 4000 || self.is_tired() {
                    return true;
                }
                let Ok(i) = self.decode(at) else { return true };
                // Behind a call that does not come back compilers often put `int3`, and then another function begins.
                if matches!(i.mnemonic(), Mnemonic::Int3 | Mnemonic::Int1)
                    || i.mnemonic() == Mnemonic::Int && i.immediate8() == crate::TRAP_FAIL_FAST
                {
                    break;
                }
                let near = i.op_count() > 0 && i.op0_kind() == OpKind::NearBranch64;
                let to = near.then(|| i.near_branch_target());
                match (i.flow_control(), to) {
                    (FlowControl::Return, _) => return true,
                    (FlowControl::UnconditionalBranch, Some(to)) => {
                        at = to;
                        continue;
                    }
                    (FlowControl::ConditionalBranch, Some(to)) => paths.push(to),
                    // It may well go back to the caller of this function: the address of these lines is gone.
                    (FlowControl::Call, Some(to))
                        if self.img.is_code(to) && matches!(self.callee(to), Callee::Jump) =>
                    {
                        at = to;
                        continue;
                    }
                    (FlowControl::Call, Some(to)) if self.is_over(&i, Some(to), deep) => break,
                    (FlowControl::IndirectCall, _) if self.is_over(&i, None, deep) => break,
                    (FlowControl::IndirectBranch, _) => {
                        if stub || self.name_of_slot(&i).is_some_and(|n| is_gone(&n)) {
                            break;
                        }
                        return true;
                    }
                    (FlowControl::UnconditionalBranch | FlowControl::Exception, _) => break,
                    // A transaction that is given up goes on somewhere else.
                    (FlowControl::XbeginXabortXend, _) => return true,
                    _ => {}
                }
                at = i.next_ip();
            }
        }
        self.backs.insert(entry, false);
        false
    }

    /// The import that the code at an address goes on to at once. The loader knows the stubs of linkers. What else only
    /// jumps there does the same as the import, whatever it is called.
    pub(crate) fn import_at(&mut self, mut at: u64) -> Option<String> {
        for _ in 0..4 {
            if let Some(n) = self.img.import_at_stub(at) {
                return Some(plain(n).to_string());
            }
            let i = self.active(&mut at)?;
            match i.flow_control() {
                FlowControl::UnconditionalBranch if i.op0_kind() == OpKind::NearBranch64 => {
                    at = i.near_branch_target();
                }
                FlowControl::IndirectBranch => return self.name_of_slot(&i),
                _ => return None,
            }
        }
        None
    }

    /// Whether the function at an address may return twice, by its own name or by that of the import behind it.
    pub(crate) fn is_twice_at(&mut self, at: u64) -> bool {
        self.img.name_at(at).is_some_and(|n| is_twice(plain(n))) || self.import_at(at).is_some_and(|n| is_twice(&n))
    }

    /// Whether nothing comes after a call, because of what the callee is called or because another function or a table
    /// begins there at once: unless the callee can be seen to come back.
    pub(crate) fn is_over(&mut self, i: &Instruction, target: Option<u64>, deep: u8) -> bool {
        if self.gone_name(i, target).is_none() && self.ends_behind(i.next_ip()).is_none() {
            return false;
        }
        match target.filter(|t| self.img.is_code(*t)) {
            // So many calls deep nobody looks any more. To go on behind a call is never wrong.
            Some(t) => deep > 0 && !self.comes_back(t, deep - 1),
            None => true,
        }
    }

    /// The name of a callee if it is one of those that do not come back. The import counts and not what the file calls the
    /// jump to it.
    pub(crate) fn gone_name(&mut self, i: &Instruction, target: Option<u64>) -> Option<String> {
        let import = self.name_of_slot(i).or_else(|| self.import_at(target?));
        let name = import.or_else(|| self.img.name_at(target?).map(|n| plain(n).to_string()));
        name.filter(|n| is_gone(n))
    }

    /// Whether the code at an address is this text.
    fn reads(&mut self, mut at: u64, text: &[&str]) -> bool {
        let (mut lines, mut jumps) = (Vec::new(), Vec::new());
        for want in text {
            let Ok(i) = self.decode(at) else { return false };
            lines.push(at);
            at = i.next_ip();
            if i.op_count() == 1 && i.op0_kind() == OpKind::NearBranch64 {
                let Some((op, line)) = want.split_once(' ') else { return false };
                if !format!("{:?}", i.mnemonic()).eq_ignore_ascii_case(op) {
                    return false;
                }
                jumps.push((i.near_branch_target(), line.parse::<usize>().ok()));
                continue;
            }
            let is = print(&i);
            // For processors that check bounds, and another way to touch a page without changing it.
            let is = match is.strip_prefix("bnd ").unwrap_or(&is) {
                "or qword [rcx], 0" => "test [rcx], rcx",
                is => is,
            };
            if is != *want {
                return false;
            }
        }
        jumps.iter().all(|(to, line)| line.and_then(|n| lines.get(n)) == Some(to))
    }

    /// The next instruction that does something.
    fn active(&mut self, at: &mut u64) -> Option<Instruction> {
        for _ in 0..8 {
            let i = self.decode(*at).ok()?;
            *at = i.next_ip();
            if !matches!(i.mnemonic(), Mnemonic::Endbr64 | Mnemonic::Nop | Mnemonic::Lfence) {
                return Some(i);
            }
        }
        None
    }

    /// `jmp r`, or a call of the next lines that put `r` in place of their return address and return to it. That is what
    /// stays below the stack pointer.
    fn thunk(&mut self, mut at: u64) -> Option<(u8, bool)> {
        let i = self.active(&mut at)?;
        match i.flow_control() {
            FlowControl::IndirectBranch if i.op0_kind() == OpKind::Register => Some((wide(i.op0_register())?, false)),
            FlowControl::Call if i.op0_kind() == OpKind::NearBranch64 => {
                let mut at = i.near_branch_target();
                let set = self.active(&mut at)?;
                let on_top = set.mnemonic() == Mnemonic::Mov
                    && set.op0_kind() == OpKind::Memory
                    && set.memory_base() == Register::RSP
                    && set.memory_index() == Register::None
                    && set.memory_displacement64() == 0
                    && set.segment_prefix() == Register::None
                    && set.op1_kind() == OpKind::Register;
                let back = self.active(&mut at)?;
                if on_top && back.mnemonic() == Mnemonic::Ret && back.op_count() == 0 {
                    Some((wide(set.op1_register())?, true))
                } else {
                    None
                }
            }
            _ => None,
        }
    }

    /// Whether the code at a call's target takes or changes the return address before it could return: then the
    /// call is a jump in disguise. Looks at a few instructions in a straight line. If it says no by mistake, the
    /// callee breaks the calling convention, which the result names as an assumption.
    fn drops_return(&mut self, mut at: u64) -> bool {
        let mut depth = 0i64;
        for _ in 0..24 {
            let Ok(i) = self.decode(at) else { return false };
            for n in 0..i.op_count() {
                if i.op_kind(n) == OpKind::Memory
                    && i.memory_base() == Register::RSP
                    && i.memory_index() == Register::None
                    && i.mnemonic() != Mnemonic::Lea
                    && i.mnemonic() != Mnemonic::Nop
                {
                    let d = i.memory_displacement64() as i64;
                    let from = if i.mnemonic() == Mnemonic::Pop { depth - 8 } else { depth };
                    let size = match i.memory_size().size() {
                        0 => 8,
                        n => n as i64,
                    };
                    if d < from.saturating_add(8) && d.saturating_add(size) > from {
                        return true;
                    }
                }
            }
            match i.mnemonic() {
                Mnemonic::Lea if i.op0_register() == Register::RSP => {
                    if i.memory_base() != Register::RSP || i.memory_index() != Register::None {
                        return false;
                    }
                    depth -= i.memory_displacement64() as i64;
                }
                Mnemonic::Add | Mnemonic::Sub
                    if i.op0_register() == Register::RSP && i.op0_kind() == OpKind::Register =>
                {
                    let Ok(n) = i.try_immediate(1) else { return false };
                    depth += if i.mnemonic() == Mnemonic::Sub { n as i64 } else { -(n as i64) };
                }
                Mnemonic::Leave | Mnemonic::Enter => return false,
                _ if i.is_stack_instruction() && i.flow_control() == FlowControl::Next => {
                    depth -= i64::from(i.stack_pointer_increment());
                }
                _ if i.op_count() > 0
                    && i.op0_kind() == OpKind::Register
                    && i.op0_register().full_register() == Register::RSP
                    && !matches!(i.mnemonic(), Mnemonic::Cmp | Mnemonic::Test) =>
                {
                    return false;
                }
                _ => {}
            }
            if depth < 0 {
                return true;
            }
            at = match i.flow_control() {
                FlowControl::Next => i.next_ip(),
                FlowControl::UnconditionalBranch if i.op0_kind() == OpKind::NearBranch64 => i.near_branch_target(),
                _ => return false,
            };
        }
        false
    }
}
