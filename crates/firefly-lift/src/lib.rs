//! Reads ELF, Mach-O and PE files and lifts x86-64 functions to the language of [`firefly_ir`].
//!
//! ```no_run
//! # fn main() -> Result<(), Box<dyn std::error::Error>> {
//! use firefly_lift::{Image, Limits, functions, lift};
//!
//! let image = Image::parse(&std::fs::read("sample.bin")?)?;
//! for f in functions(&image) {
//!     match lift(&image, f.addr, &Limits::default()) {
//!         Ok(l) => println!("{}", l.function),
//!         Err(refusal) => println!("{}: {refusal}", f.name),
//!     }
//! }
//! # Ok(()) }
//! ```
//!
//! A function is lifted exactly or it is refused with the address and the instruction that stands in the way. What
//! the result relies on (the calling convention at calls, read-only tables, no faults of memory) is in
//! [`Lifted::assumptions`] and belongs to every claim made about the function.
//!
//! The files are hostile: nothing here runs them, and damaged ones give an error, never a panic.

mod callee;
mod elf;
mod explore;
mod find;
mod image;
mod insn;
mod listing;
mod macho;
mod pe;
pub mod read;
mod value;

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use firefly_ir::{BinOp, Block, Expr, Function, Loc, RSP, Stmt, Term};
use iced_x86::{Formatter, Instruction, NasmFormatter};
use serde::Serialize;

pub use find::{Found, functions};
pub use image::{
    Arch, Export, Format, How, Image, Import, Kind, LoadError, Section, Segment, Symbol, SymbolKind, from_hex,
};
pub use listing::{Cfg, CfgBlock, Edge, Line, cfg};
pub use macho::{Part, Universal, universal};

use explore::{Explorer, Key, Mode, Node, Out};

/// [`Term::Trap`] numbers. Those below 32 are the exceptions of the processor.
pub const TRAP_DIVIDE: u8 = 0;
pub const TRAP_DEBUG: u8 = 1;
pub const TRAP_BREAK: u8 = 3;
pub const TRAP_INVALID: u8 = 6;
pub const TRAP_PROTECTION: u8 = 13;
/// `int 0x29`, with which Windows programs end themselves.
pub const TRAP_FAIL_FAST: u8 = 0x29;
/// Behind a call to a function that does not come back.
pub const TRAP_GONE: u8 = 254;
/// A place that is not modelled ([`Lifted::holes`]), or a jump to none of the targets that were found to be all.
pub const TRAP_HOLE: u8 = 255;

/// How much may be spent on one function.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Limits {
    pub blocks: usize,
    pub insns: usize,
    /// Statements that are run over while the function is explored.
    pub steps: usize,
    /// Lift the function although parts of it are not modelled: these end in [`TRAP_HOLE`]. What is shown about
    /// such a function holds only for runs that do not come there.
    pub holes: bool,
}

impl Default for Limits {
    fn default() -> Self {
        Limits { blocks: 20_000, insns: 100_000, steps: 5_000_000, holes: false }
    }
}

/// Why a function is not lifted.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct Refusal {
    pub addr: u64,
    /// The instruction there, or nothing if there is none.
    pub instruction: String,
    pub reason: String,
}

impl fmt::Display for Refusal {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        write!(f, "{:#x}: ", self.addr)?;
        if !self.instruction.is_empty() {
            write!(f, "`{}`: ", self.instruction)?;
        }
        f.write_str(&self.reason)
    }
}

impl std::error::Error for Refusal {}

/// A place in a lifted function that is not modelled.
pub type Hole = Refusal;

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct CallSite {
    pub addr: u64,
    /// None if the target is computed.
    pub target: Option<u64>,
    pub name: Option<String>,
    /// A jump that leaves the function.
    pub tail: bool,
}

/// A jump with several targets that were found.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct Table {
    pub addr: u64,
    pub targets: Vec<u64>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct Lifted {
    #[serde(serialize_with = "as_text")]
    pub function: Function,
    /// The name as the file has it. That of the function is changed to one the text form can hold.
    pub raw_name: String,
    pub insns: usize,
    /// What has to be true of the program for the function to mean the same as its code.
    pub assumptions: Vec<String>,
    pub calls: Vec<CallSite>,
    pub tables: Vec<Table>,
    /// Only with [`Limits::holes`].
    pub holes: Vec<Hole>,
}

fn as_text<S: serde::Serializer>(f: &Function, s: S) -> Result<S::Ok, S::Error> {
    s.collect_str(f)
}

pub(crate) fn print(i: &Instruction) -> String {
    let mut f = NasmFormatter::new();
    let o = f.options_mut();
    o.set_hex_prefix("0x");
    o.set_hex_suffix("");
    o.set_uppercase_hex(false);
    o.set_space_after_operand_separator(true);
    o.set_branch_leading_zeros(false);
    let mut s = String::new();
    f.format(i, &mut s);
    s
}

/// A name that the text form of a function can hold.
pub(crate) fn legal(name: &str) -> String {
    let mut out = String::new();
    for c in name.chars().take(200) {
        if c.is_ascii_alphanumeric() || c == '_' || c == '$' || c == '.' {
            // After a point comes a word, which does not begin with a digit.
            if (out.is_empty() || out.ends_with('.')) && !(c.is_ascii_alphabetic() || c == '_' || c == '$') {
                out.push('_');
            }
            out.push(c);
        } else {
            out.push('_');
        }
    }
    if out.is_empty() || out.ends_with('.') {
        out.push('_');
    }
    out
}

pub(crate) fn name_of(image: &Image, addr: u64) -> String {
    image.name_at(addr).map_or_else(|| format!("sub_{addr:x}"), String::from)
}

/// Lifts the function at an address.
pub fn lift(image: &Image, addr: u64, limits: &Limits) -> Result<Lifted, Refusal> {
    let mode = if limits.holes { Mode::Holes } else { Mode::Strict };
    build(image, addr, explored(image, addr, limits, mode)?)
}

/// Finds everything of a function. If that is too much because tables were read whose end is not known, it is tried once
/// more without them.
pub(crate) fn explored<'a>(
    image: &'a Image,
    addr: u64,
    limits: &'a Limits,
    mode: Mode,
) -> Result<Explorer<'a>, Refusal> {
    let run = |af, read_on| {
        let mut x = Explorer::new(image, addr, limits, mode, af, read_on);
        let end = x.run();
        (x, end)
    };
    let mut read_on = true;
    loop {
        let (mut x, mut end) = run(false, read_on);
        if end.is_ok() && x.needs_af {
            (x, end) = run(true, read_on);
        }
        match end {
            Ok(()) => return Ok(x),
            Err(_) if read_on && x.has_read && mode != Mode::Strict => read_on = false,
            Err(e) => return Err(e),
        }
    }
}

/// The nodes that can be reached, with their final form.
pub(crate) fn nodes(x: &mut Explorer, addr: u64) -> Result<BTreeMap<Key, Node>, Refusal> {
    // A jump may ask for the index of a load in a node that is already written.
    loop {
        let news = x.news;
        let nodes = write(x, addr)?;
        if x.news == news {
            return Ok(nodes);
        }
    }
}

fn write(x: &mut Explorer, addr: u64) -> Result<BTreeMap<Key, Node>, Refusal> {
    // What the exploration noted on the way may not hold in the end.
    x.used = explore::Used::default();
    x.holes.clear();
    let mut out = BTreeMap::new();
    let mut todo = vec![Key::At(addr, 0)];
    while let Some(k) = todo.pop() {
        if out.contains_key(&k) {
            continue;
        }
        if matches!(k, Key::At(..)) && !x.knows(&k) {
            let reason = "an inner error: a place that was not explored".into();
            return Err(Refusal { addr, instruction: String::new(), reason });
        }
        let n = x.node(k)?;
        match &n.out {
            Out::Goto(a) | Out::Call(_, a) => todo.push(*a),
            Out::If(_, a, b) => todo.extend([*a, *b]),
            Out::Switch(_, cases, other) => todo.extend(cases.iter().map(|c| c.1).chain(*other)),
            Out::Tail(_) | Out::Ret(_) | Out::Trap(_) | Out::Hole => {}
        }
        out.insert(k, n);
    }
    Ok(out)
}

fn build(image: &Image, addr: u64, mut x: Explorer) -> Result<Lifted, Refusal> {
    let nodes = nodes(&mut x, addr)?;
    // The entry first, then by address.
    let first = Key::At(addr, 0);
    let mut number: BTreeMap<Key, usize> = BTreeMap::new();
    // The auxiliary carry flag is nobody's to rely on at the entry and after a call.
    let af = x.want_af;
    let arbitrary = || vec![Stmt::Havoc(insn::AF)];
    for k in std::iter::once(&first).chain(nodes.keys().filter(|k| **k != first)) {
        number.insert(*k, number.len() + usize::from(af));
    }
    let mut keys: Vec<(&Key, &usize)> = number.iter().collect();
    keys.sort_by_key(|k| k.1);
    // Blocks without a place in the program come behind: the ends of tail calls and of switches.
    let mut extra: Vec<Block> = Vec::new();
    let base = number.len() + usize::from(af);
    let stray = nodes.values().any(|n| matches!(n.out, Out::Switch(.., None))).then(|| {
        extra.push(Block { addr: None, stmts: vec![], term: Some(Term::Trap(TRAP_HOLE)) });
        base
    });
    let mut last_tmp = u32::MAX;
    let mut blocks = Vec::new();
    if af {
        blocks.push(Block { addr: None, stmts: arbitrary(), term: Some(Term::Goto(1)) });
    }
    for (k, _) in keys {
        let n = &nodes[k];
        let mut stmts = n.stmts.clone();
        let place = match k {
            Key::At(a, _) | Key::Hole(a) => Some(*a),
            _ => None,
        };
        let leaves = match (k, &n.out) {
            (Key::Tail(to), _) => Some(Expr::int(64, (*to).into())),
            (_, Out::Tail(e)) => Some(e.clone()),
            _ => None,
        };
        let term = if let Some(target) = leaves {
            // The callee returns for this function: its stack arguments are above the return address, where a call
            // has them once the return address is off the stack.
            last_tmp -= 1;
            let back = Loc::Tmp(last_tmp, 64);
            stmts.push(Stmt::Set(back, Expr::load(8, Expr::reg(RSP))));
            stmts.push(Stmt::Set(Loc::Reg(RSP), Expr::bin(BinOp::Add, Expr::reg(RSP), Expr::int(64, 8))));
            extra.push(Block { addr: None, stmts: vec![], term: Some(Term::Ret(Expr::Loc(back))) });
            Term::Call(target, base + extra.len() - 1)
        } else if let (true, Out::Call(e, to)) = (af, &n.out) {
            extra.push(Block { addr: None, stmts: arbitrary(), term: Some(Term::Goto(number[to])) });
            Term::Call(e.clone(), base + extra.len() - 1)
        } else if *k == Key::Gone {
            Term::Trap(TRAP_GONE)
        } else {
            explore::term(&n.out, |k| number[k], stray.unwrap_or(0))
        };
        blocks.push(Block { addr: place, stmts, term: Some(term) });
    }
    blocks.extend(extra);
    renumber(&mut blocks);
    let raw_name = name_of(image, addr);
    let function = Function { name: legal(&raw_name), addr, abi: image.abi, blocks };
    if let Err(e) = function.check() {
        return Err(Refusal { addr, instruction: String::new(), reason: format!("an inner error: {e}") });
    }
    let tables = x.used.tables.iter().map(|(a, t)| Table { addr: *a, targets: t.clone() }).collect();
    Ok(Lifted {
        function,
        raw_name,
        insns: x.insn_count(),
        assumptions: assumptions(image, &x),
        calls: calls(image, &x),
        tables,
        holes: std::mem::take(&mut x.holes).into_values().collect(),
    })
}

pub(crate) fn calls(image: &Image, x: &Explorer) -> Vec<CallSite> {
    let tail = x.used.tail.iter().map(|t| CallSite {
        addr: *t,
        target: Some(*t),
        name: image.name_at(*t).map(String::from),
        tail: true,
    });
    x.used.calls.values().cloned().chain(tail).collect()
}

fn assumptions(image: &Image, x: &Explorer) -> Vec<String> {
    let u = &x.used;
    let mut out = vec![
        "No access to memory faults, misaligned vector accesses included, and nothing else changes memory while the \
         function runs: no other thread, no signal handler, no debugger."
            .to_string(),
        "The code is as in the file: the program does not change it.".to_string(),
    ];
    if image.format != Format::Raw {
        out.push(format!("The program is loaded at the address it is linked for, {:#x}.", image.base));
    }
    if !u.calls.is_empty() || !u.tail.is_empty() {
        out.push(format!(
            "Every function that is called follows {} and returns normally: once, and to the place behind the call.",
            explore::abi_name(image.abi)
        ));
    }
    out.push(
        "Nothing overwrites the return address and the saved registers on the stack: so the function ends where it \
         returns."
            .into(),
    );
    if u.apart {
        out.push("The stack is not in the memory of the file.".into());
    }
    if u.traps {
        out.push("Where the function stops with an exception, no handler of the program goes on from there.".into());
    }
    if u.constants {
        out.push("Read-only memory has the bytes of the file.".into());
    }
    if u.direction {
        out.push("The direction flag is clear at the entry, as the calling convention demands.".into());
    }
    if u.system_flags {
        out.push(
            "The flags register has the usual system flags: interrupts on; trap, nested task, alignment check and \
             ID off. So the function is not being stepped through."
                .into(),
        );
    }
    for (name, known) in &u.probes {
        out.push(if *known {
            format!("The stack probe {name} writes only to pages of the stack that are new.")
        } else {
            format!(
                "The stack probe {name} changes only r10, r11, the flags, 24 bytes below the stack pointer, and pages of \
                 the stack that are new."
            )
        });
    }
    if !u.gone.is_empty() {
        let names: Vec<&str> = u.gone.iter().map(String::as_str).collect();
        out.push(format!("These functions do not return: {}.", names.join(", ")));
    }
    match x.holes.len() {
        0 => {}
        1 => out.push("The function does not come to the place that is not modelled.".into()),
        n => out.push(format!("The function does not come to the {n} places that are not modelled.")),
    }
    out
}

/// Numbers the temporaries in the order in which they appear.
fn renumber(blocks: &mut [Block]) {
    let mut names: BTreeMap<Loc, Loc> = BTreeMap::from([(insn::AF, insn::AF)]);
    let mut loc = |l: &Loc| match l {
        Loc::Tmp(_, w) => {
            let n = names.len() as u32;
            *names.entry(*l).or_insert(Loc::Tmp(n, *w))
        }
        l => *l,
    };
    for b in blocks {
        for s in &mut b.stmts {
            match s {
                Stmt::Set(l, e) => {
                    *e = rename(e, &mut loc);
                    *l = loc(l);
                }
                Stmt::Store { addr, value, .. } => {
                    *addr = rename(addr, &mut loc);
                    *value = rename(value, &mut loc);
                }
                Stmt::Havoc(l) => *l = loc(l),
            }
        }
        if let Some(Term::If(e, ..) | Term::Switch(e, ..) | Term::Call(e, _) | Term::Ret(e)) = &mut b.term {
            *e = rename(e, &mut loc);
        }
    }
}

fn rename(e: &Expr, f: &mut impl FnMut(&Loc) -> Loc) -> Expr {
    match e {
        Expr::Const(..) => e.clone(),
        Expr::Loc(l) => Expr::Loc(f(l)),
        Expr::Load(n, a) => Expr::load(*n, rename(a, f)),
        Expr::Un(op, a) => Expr::un(*op, rename(a, f)),
        Expr::Bin(op, a, b) => Expr::bin(*op, rename(a, f), rename(b, f)),
        Expr::Cmp(op, a, b) => Expr::cmp(*op, rename(a, f), rename(b, f)),
        Expr::Ite(c, a, b) => Expr::ite(rename(c, f), rename(a, f), rename(b, f)),
        Expr::Zext(w, a) => Expr::zext(*w, rename(a, f)),
        Expr::Sext(w, a) => Expr::sext(*w, rename(a, f)),
        Expr::Extract(h, l, a) => Expr::extract(*h, *l, rename(a, f)),
        Expr::Concat(a, b) => Expr::concat(rename(a, f), rename(b, f)),
    }
}

/// One instruction for itself.
pub struct One {
    /// Block 0 is its beginning. Where control goes is told by the address that is "returned" to.
    pub blocks: Vec<Block>,
    /// What must be true before it.
    pub needs: Vec<Expr>,
}

/// Lifts the instruction at an address without its function; `down` is the direction flag, and the auxiliary carry
/// flag is `t0:1`. For the tests that compare the lifter with a processor.
#[doc(hidden)]
pub fn lift_one(image: &Image, addr: u64, down: bool) -> Result<One, Refusal> {
    let refuse = |instruction: String, reason: String| Refusal { addr, instruction, reason };
    let i = explore::decode(image, addr).map_err(|e| refuse(String::new(), e))?;
    let mut tmp = 0;
    let ctx = insn::Ctx { df: Some(down), af: true };
    let l = insn::lift(&i, ctx, &mut tmp).map_err(|e| refuse(print(&i), e))?;
    let count = l.parts.len();
    let mut ends: BTreeSet<u64> = BTreeSet::new();
    let to = |t: &insn::To, ends: &mut BTreeSet<u64>| {
        if let insn::To::At(a) = t {
            ends.insert(*a);
        }
    };
    for p in &l.parts {
        match &p.end {
            insn::End::Goto(a) => to(a, &mut ends),
            insn::End::If(_, a, b) => {
                to(a, &mut ends);
                to(b, &mut ends);
            }
            _ => {}
        }
    }
    let ends: Vec<u64> = ends.into_iter().collect();
    let number = |t: &insn::To| match t {
        insn::To::Part(p) => *p,
        insn::To::At(a) => count + ends.binary_search(a).unwrap_or(0),
    };
    let mut blocks: Vec<Block> = Vec::new();
    for p in &l.parts {
        let term = match &p.end {
            insn::End::Goto(a) => Term::Goto(number(a)),
            insn::End::If(q, a, b) => Term::If(q.clone(), number(a), number(b)),
            insn::End::Trap(n) => Term::Trap(*n),
            insn::End::Jump(e) | insn::End::Ret(e) | insn::End::Call(e) => Term::Ret(e.clone()),
        };
        blocks.push(Block { addr: Some(addr), stmts: p.stmts.clone(), term: Some(term) });
    }
    for a in ends {
        blocks.push(Block { addr: Some(a), stmts: vec![], term: Some(Term::Ret(Expr::int(64, a.into()))) });
    }
    Ok(One { blocks, needs: l.needs.into_iter().map(|n| n.cond).collect() })
}

#[cfg(test)]
mod tests {
    use super::*;

    /// `call`, padding, and then another function: the callee does not return, and the result says so.
    #[test]
    fn nothing_behind_a_call() {
        // 1000: call 1010; nop. 1006: ret. 1010: jmp 1010.
        let mut code = vec![0xe8, 0x0b, 0, 0, 0, 0x90, 0xc3];
        code.resize(16, 0xc3);
        code.extend([0xeb, 0xfe]);
        let mut image = Image::raw(&code, 0x1000, firefly_ir::Abi::SysV).unwrap();
        let said = |l: &Lifted| l.assumptions.iter().any(|a| a.contains("do not return: sub_1010 (another"));
        let l = lift(&image, 0x1000, &Limits::default()).unwrap();
        assert!(!said(&l) && l.function.blocks.iter().any(|b| matches!(b.term, Some(Term::Ret(_)))));
        image.starts.push((0x1006, 0, How::Symbol));
        let l = lift(&image, 0x1000, &Limits::default()).unwrap();
        assert!(said(&l), "{:?}", l.assumptions);
        assert!(!l.function.blocks.iter().any(|b| matches!(b.term, Some(Term::Ret(_)))));
        // The same in front of a table of jumps.
        let with_table = |code: &[u8]| {
            let mut image = Image::raw(code, 0x1000, firefly_ir::Abi::SysV).unwrap();
            image.tables.add(0x1006, 10);
            lift(&image, 0x1000, &Limits::default())
        };
        let l = with_table(&code).unwrap();
        assert!(l.assumptions.iter().any(|a| a.contains("sub_1010 (a table begins behind the call at 0x1000)")));
        // 1010: ret. It does return, whatever the table says.
        code[16] = 0xc3;
        let mut image = Image::raw(&code, 0x1000, firefly_ir::Abi::SysV).unwrap();
        image.starts.push((0x1006, 0, How::Symbol));
        let l = lift(&image, 0x1000, &Limits::default()).unwrap();
        assert!(l.function.blocks.iter().any(|b| matches!(b.term, Some(Term::Ret(_)))), "{}", l.function);
        assert!(!l.assumptions.iter().any(|a| a.contains("do not return")), "{:?}", l.assumptions);
        assert!(with_table(&code).unwrap_err().reason.contains("no code"));
    }

    /// 1000: call 1010; mov eax, 1; ret. 1010: the code. The function there has this name.
    fn calls(name: &str, code: &[u8]) -> Image {
        let mut all = vec![0xe8, 0x0b, 0, 0, 0, 0xb8, 1, 0, 0, 0, 0xc3];
        all.resize(16, 0xcc);
        all.extend(code);
        let mut image = Image::raw(&all, 0x1000, firefly_ir::Abi::SysV).unwrap();
        image.names.insert(0x1010, name.into());
        image
    }

    fn returns(l: &Lifted) -> bool {
        l.function.blocks.iter().any(|b| matches!(b.term, Some(Term::Ret(_))))
    }

    /// Anybody can call a function `exit`. If its code comes back that counts.
    #[test]
    fn a_name_is_no_proof() {
        let lifted = |name: &str, code: &[u8]| lift(&calls(name, code), 0x1000, &Limits::default());
        // jmp 1010; ud2; syscall and then jmp to it; int3, ret; int1, ret; int 29, ret; call of what lies behind int3.
        for code in [
            &[0xeb, 0xfe][..],
            &[0x0f, 0x0b],
            &[0x0f, 0x05, 0xeb, 0xfc],
            &[0xcc, 0xc3],
            &[0xf1, 0xc3],
            &[0xcd, 0x29, 0xc3],
            &[0xe8, 1, 0, 0, 0, 0xcc, 0xc3],
        ] {
            let l = lifted("exit", code).unwrap();
            assert!(!returns(&l) && l.assumptions.iter().any(|a| a == "These functions do not return: exit."));
            assert!(returns(&lifted("exits", code).unwrap()));
        }
        // ret; je 1012, ret; call 1016, ret; call 1010, ret; call of the address behind it.
        for code in [
            &[0xc3][..],
            &[0x74, 0, 0xc3],
            &[0xe8, 1, 0, 0, 0, 0xc3, 0xc3],
            &[0x74, 5, 0xe8, 0xf9, 0xff, 0xff, 0xff, 0xc3],
            &[0xe8, 0, 0, 0, 0, 0x58, 0xc3],
            // int 2d, ret: a debugger stops there, and the program goes on.
            &[0xcd, 0x2d, 0xc3],
            // jmp [rax]: who knows where to.
            &[0xff, 0x20],
            // call 1016, int3. 1016: pop rcx, ret, and that is to the caller of the function.
            &[0xe8, 1, 0, 0, 0, 0xcc, 0x59, 0xc3],
            // xbegin 1018; jmp 1016. 1018: ret. The first interrupt ends the transaction, and then it comes back.
            &[0xc7, 0xf8, 2, 0, 0, 0, 0xeb, 0xfe, 0xc3],
            // Nothing that can be read.
            &[0x06],
        ] {
            let l = lifted("exit", code).unwrap();
            assert!(returns(&l), "{code:x?}\n{}", l.function);
            assert!(!l.assumptions.iter().any(|a| a.contains("do not return")), "{:?}", l.assumptions);
        }
        // jmp [rax], which the loader knows as the way to the `exit` of another library.
        let mut image = calls("exit", &[0xff, 0x20]);
        image.stubs.insert(0x1010, "exit".into());
        assert!(!returns(&lift(&image, 0x1000, &Limits::default()).unwrap()));
        // The way back is far away, and then too far to be looked for.
        for n in [100, 3000, 5000] {
            let long = [&vec![0x90; n][..], &[0xc3]].concat();
            assert!(returns(&lifted("exit", &long).unwrap()), "{n}");
        }
        // Code that is called like a stack probe or a thunk, and is none: `rax` is gone behind the call.
        for name in ["__chkstk", "___chkstk_ms", "___chkstk_darwin", "__rust_probestack", "__x86_indirect_thunk_rax"] {
            let l = lifted(name, &[0xc3]).unwrap();
            assert_eq!(l.calls.len(), 1, "{name}");
            assert_eq!((l.calls[0].target, l.calls[0].tail), (Some(0x1010), false));
        }
        for name in ["setjmp", "_setjmp@@GLIBC_2.2.5", "vfork", "__intrinsic_setjmpex"] {
            assert!(lifted(name, &[0xc3]).unwrap_err().reason.contains("twice"), "{name}");
            // The graph for reading goes on, and names the place.
            let g = cfg(&calls(name, &[0xc3]), 0x1000, &Limits::default()).unwrap();
            assert!(g.holes.len() == 1 && g.holes[0].addr == 0x1000, "{:?}", g.holes);
            assert!(g.blocks.iter().flat_map(|b| &b.lines).any(|l| l.addr == 0x1005));
        }
    }

    /// A symbol in the middle of a function. What is jumped to is a tail call, unless the code before it goes on there.
    #[test]
    fn a_name_inside_of_a_function() {
        // 1000: test edi, edi; je 1010. 1004: nop, up to 1010. 1010: mov eax, 1; ret.
        let mut code = vec![0x85, 0xff, 0x74, 0x0c];
        code.resize(16, 0x90);
        code.extend([0xb8, 1, 0, 0, 0, 0xc3]);
        let go = |code: &[u8]| {
            let mut image = Image::raw(code, 0x1000, firefly_ir::Abi::SysV).unwrap();
            image.starts.push((0x1010, 0, How::Symbol));
            lift(&image, 0x1000, &Limits::default()).unwrap()
        };
        let l = go(&code);
        assert!(l.calls.is_empty() && !l.function.to_string().contains("call"), "{}", l.function);
        assert!(!l.assumptions.iter().any(|a| a.contains("called")), "{:?}", l.assumptions);
        let mut image = Image::raw(&code, 0x1000, firefly_ir::Abi::SysV).unwrap();
        image.begin(0x1010);
        let graph = cfg(&image, 0x1000, &Limits::default()).unwrap();
        assert!(graph.calls.is_empty(), "{:?}", graph.calls);
        // 100f: ret.
        code[15] = 0xc3;
        let l = go(&code);
        assert_eq!(l.calls.iter().map(|c| (c.addr, c.tail)).collect::<Vec<_>>(), [(0x1010, true)]);
    }

    /// A pointer from somewhere, or a function of the file if there is none.
    #[test]
    fn a_function_in_place_of_a_pointer() {
        // 1000: test rdi, rdi; je 100a; mov rax, rsi; jmp 1011. 100a: lea rax, [1020]. 1011: jmp rax. 1020: ret.
        let mut code =
            vec![0x48, 0x85, 0xff, 0x74, 5, 0x48, 0x89, 0xf0, 0xeb, 7, 0x48, 0x8d, 5, 15, 0, 0, 0, 0xff, 0xe0];
        code.resize(0x20, 0xcc);
        code.push(0xc3);
        let mut image = Image::raw(&code, 0x1000, firefly_ir::Abi::SysV).unwrap();
        assert!(lift(&image, 0x1000, &Limits::default()).unwrap_err().reason.contains("could not be found"));
        image.starts.push((0x1020, 0, How::Unwind));
        let l = lift(&image, 0x1000, &Limits::default()).unwrap();
        assert_eq!(l.calls.iter().map(|c| (c.addr, c.target, c.tail)).collect::<Vec<_>>(), [(0x1011, None, true)]);
    }

    /// From another library: a stack probe, by its name, and functions that return twice or never.
    #[test]
    fn calls_of_imports() {
        // 1000: push rdi; mov eax, 1000; call [1100]; mov rax, [rsp]; lea rsp, [rsp+8]; ret.
        let mut code = vec![0x57, 0xb8, 0, 0x10, 0, 0, 0xff, 0x15, 0xf4, 0, 0, 0, 0x48, 0x8b, 4, 0x24];
        code.extend([0x48, 0x8d, 0x64, 0x24, 8, 0xc3]);
        code.resize(0x108, 0xcc);
        // The same through code that only jumps there and that no table of the file knows: 1080: jmp [1100]. 1090: endbr64;
        // jmp 1080.
        code[0x80..0x86].copy_from_slice(&[0xff, 0x25, 0x7a, 0, 0, 0]);
        code[0x90..0x96].copy_from_slice(&[0xf3, 0x0f, 0x1e, 0xfa, 0xeb, 0xea]);
        let through = |to: u32| {
            let mut code = code.clone();
            // call; nop.
            code[6] = 0xe8;
            code[7..11].copy_from_slice(&(to - 0x100b).to_le_bytes());
            code[11] = 0x90;
            code
        };
        let ways = [code.clone(), through(0x1080), through(0x1090)];
        let from = |code: &[u8], name: &str| {
            let mut image = Image::raw(code, 0x1000, firefly_ir::Abi::SysV).unwrap();
            image.slots.insert(0x1100, name.into());
            image.fixes.insert(0x1100, image::Fix::Unknown);
            let l = lift(&image, 0x1000, &Limits::default());
            // Nothing else comes out if the file says that a function begins there.
            image.begin(0x1080);
            let again = lift(&image, 0x1000, &Limits::default());
            let short = |l: &Result<Lifted, Refusal>| l.as_ref().map(returns).map_err(|r| r.reason.clone());
            assert_eq!(short(&l), short(&again), "{name}");
            l
        };
        for way in &ways {
            assert!(from(way, "setjmp").unwrap_err().reason.contains("twice"));
            let l = from(way, "abort").unwrap();
            assert!(!returns(&l) && l.assumptions.iter().any(|a| a == "These functions do not return: abort."));
            let l = from(way, "__chkstk").unwrap();
            assert!(l.calls.is_empty() && l.assumptions.iter().any(|a| a.contains("The stack probe __chkstk changes")));
            let l = from(way, "puts").unwrap();
            assert!(returns(&l) && l.calls.len() == 1 && l.calls[0].name.as_deref() == Some("puts"));
        }
        // 1080 has a name of its own: what it goes on to counts.
        let named = |code: &[u8], at: u64, own: &str, import: &str| {
            let mut image = Image::raw(code, 0x1000, firefly_ir::Abi::SysV).unwrap();
            image.slots.insert(0x1100, import.into());
            image.fixes.insert(0x1100, image::Fix::Unknown);
            image.names.insert(at, own.into());
            lift(&image, 0x1000, &Limits::default())
        };
        let no_return = |l: &Lifted, who: &str| {
            !returns(l) && l.assumptions.contains(&format!("These functions do not return: {who}."))
        };
        assert!(no_return(&named(&through(0x1080), 0x1080, "die", "abort").unwrap(), "die (goes on to abort)"));
        let l = named(&through(0x1080), 0x1080, "exit", "puts").unwrap();
        assert!(returns(&l) && l.calls[0].name.as_deref() == Some("exit"));
        assert!(named(&through(0x1080), 0x1080, "die", "setjmp").unwrap_err().reason.contains("twice"));
        // 10a0: inc eax; jmp [1100]. That is a function of the file, with a tail call.
        let mut inner = through(0x10a0);
        inner[0xa0..0xa8].copy_from_slice(&[0xff, 0xc0, 0xff, 0x25, 0x58, 0, 0, 0]);
        assert!(no_return(&named(&inner, 0x10a0, "exit", "abort").unwrap(), "exit"));
        assert!(returns(&named(&inner, 0x10a0, "exit", "puts").unwrap()));
        assert!(returns(&named(&inner, 0x10a0, "die", "abort").unwrap()));
        // A jump to such code is a tail call.
        let mut jump = code.clone();
        jump[..5].copy_from_slice(&[0xe9, 0x7b, 0, 0, 0]);
        assert!(from(&jump, "setjmp").unwrap_err().reason.contains("twice"));
        assert!(from(&jump, "puts").unwrap().calls[0].tail);
        let go = |name: &str| from(&code, name);
        for name in ["__chkstk", "___chkstk_ms", "___chkstk_darwin"] {
            let l = go(name).unwrap();
            let text = l.function.to_string();
            assert!(l.calls.is_empty() && returns(&l), "{text}");
            for gone in ["r10", "r11", "zf", "cf", "of", "sf", "pf"] {
                assert!(text.contains(&format!("havoc {gone}")), "{gone}: {text}");
            }
            // The `push`, and what the probe may leave below.
            assert_eq!(text.matches("mem64[rsp - ").count(), 1 + 3, "{text}");
            assert!(l.assumptions.iter().any(|a| a.contains(&format!("The stack probe {name} changes only"))));
        }
    }

    #[test]
    fn names() {
        for (raw, want) in [
            ("main", "main"),
            ("foo.cold.1", "foo.cold._1"),
            ("_ZN3foo3barEv", "_ZN3foo3barEv"),
            ("operator new(unsigned long)", "operator_new_unsigned_long_"),
            ("9lives", "_9lives"),
            ("", "_"),
            ("a..b", "a._.b"),
            ("x.", "x._"),
            ("\u{202e}evil\n}", "_evil__"),
            (".L1", "_.L1"),
        ] {
            let got = legal(raw);
            assert_eq!(got, want, "{raw:?}");
            let f = Function {
                name: got,
                addr: 1,
                abi: firefly_ir::Abi::SysV,
                blocks: vec![Block { addr: None, stmts: vec![], term: Some(Term::Trap(0)) }],
            };
            assert_eq!(firefly_ir::text::parse(&f.to_string()).unwrap(), f);
        }
    }
}
