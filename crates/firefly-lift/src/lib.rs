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
    let mut x = Explorer::new(image, addr, limits, mode, false);
    x.run()?;
    if x.needs_af {
        x = Explorer::new(image, addr, limits, mode, true);
        x.run()?;
    }
    build(image, addr, x)
}

/// The nodes that can be reached, with their final form.
pub(crate) fn nodes(x: &mut Explorer, addr: u64) -> Result<BTreeMap<Key, Node>, Refusal> {
    // A jump may ask for the index of a load in a node that is already written.
    loop {
        let kept = x.kept.len();
        let nodes = write(x, addr)?;
        if x.kept.len() == kept {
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
        let n = x.node(k)?;
        match &n.out {
            Out::Goto(a) | Out::Call(_, a) => todo.push(*a),
            Out::If(_, a, b) => todo.extend([*a, *b]),
            Out::Switch(_, cases) => todo.extend(cases.iter().map(|c| c.1)),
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
    let stray = nodes.values().any(|n| matches!(n.out, Out::Switch(..))).then(|| {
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
        "No access to memory faults, misaligned vector accesses included, and no other thread changes memory."
            .to_string(),
        "The code is as in the file: the program does not change it.".to_string(),
    ];
    if image.format != Format::Raw {
        out.push(format!("The program is loaded at the address it is linked for, {:#x}.", image.base));
    }
    if !u.calls.is_empty() || !u.tail.is_empty() {
        out.push(format!(
            "Every function that is called follows {}, returns normally, and nothing overwrites the saved registers \
             and the return address on the stack.",
            explore::abi_name(image.abi)
        ));
    } else {
        out.push("Nothing overwrites the return address and the saved registers on the stack.".into());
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
    if u.probe {
        out.push("The stack probe (__chkstk) only touches the new pages of the stack and changes no register.".into());
    }
    if !u.gone.is_empty() {
        let names: Vec<&str> = u.gone.iter().map(String::as_str).collect();
        out.push(format!("These functions do not return: {}.", names.join(", ")));
    }
    if !x.holes.is_empty() {
        out.push(format!("The function does not come to the {} places that are not modelled.", x.holes.len()));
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
        // 1000: call 1010; nop. 1006: ret. 1010: ret.
        let mut code = vec![0xe8, 0x0b, 0, 0, 0, 0x90, 0xc3];
        code.resize(17, 0xc3);
        let mut image = Image::raw(&code, 0x1000, firefly_ir::Abi::SysV).unwrap();
        let said = |l: &Lifted| l.assumptions.iter().any(|a| a.contains("do not return: sub_1010 (another"));
        let l = lift(&image, 0x1000, &Limits::default()).unwrap();
        assert!(!said(&l) && l.function.blocks.iter().any(|b| matches!(b.term, Some(Term::Ret(_)))));
        image.starts.push((0x1006, 0, How::Symbol));
        let l = lift(&image, 0x1000, &Limits::default()).unwrap();
        assert!(said(&l), "{:?}", l.assumptions);
        assert!(!l.function.blocks.iter().any(|b| matches!(b.term, Some(Term::Ret(_)))));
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
