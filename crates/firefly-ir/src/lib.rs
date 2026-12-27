//! The language Firefly lifts machine code to.
//!
//! A [`Function`] is a list of blocks over registers, flags, temporaries and byte-addressed little-endian
//! memory. Its meaning is fixed by [`eval`] and [`interp`]: the lifter must produce it, the prover must
//! encode it, and an agent reads and writes it in the form of [`text`]. Nothing here knows about x86 but
//! for the names of the registers.
//!
//! Every value is a bit vector of 1 to 128 bits. There is no undefined result: division by zero gives all
//! ones, the remainder by zero the dividend, and a shift by the width or more gives zero (or copies of the
//! sign), as in SMT-LIB. An instruction that faults is lifted to a branch to [`Term::Trap`]. What a processor
//! leaves undefined is [`Stmt::Havoc`]: any value, a new one each time.

pub mod eval;
pub mod interp;
pub mod text;

use std::sync::Arc;

use serde::{Deserialize, Serialize};

/// The number of bits of a value: 1 to 128.
pub type Width = u8;

/// The general registers of x86-64, in the order of their encoding.
pub const REGS: [&str; 16] =
    ["rax", "rcx", "rdx", "rbx", "rsp", "rbp", "rsi", "rdi", "r8", "r9", "r10", "r11", "r12", "r13", "r14", "r15"];
pub const RSP: u8 = 4;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord, Serialize, Deserialize)]
pub enum Flag {
    Cf,
    Zf,
    Sf,
    Of,
    Pf,
}

impl Flag {
    pub const ALL: [Flag; 5] = [Flag::Cf, Flag::Zf, Flag::Sf, Flag::Of, Flag::Pf];

    pub fn name(self) -> &'static str {
        match self {
            Flag::Cf => "cf",
            Flag::Zf => "zf",
            Flag::Sf => "sf",
            Flag::Of => "of",
            Flag::Pf => "pf",
        }
    }
}

/// The two segments of x86-64 that have a base: thread-local data, the stack cookie, the TEB.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord, Serialize, Deserialize)]
pub enum Seg {
    Fs,
    Gs,
}

impl Seg {
    pub const ALL: [Seg; 2] = [Seg::Fs, Seg::Gs];

    pub fn name(self) -> &'static str {
        match self {
            Seg::Fs => "fsbase",
            Seg::Gs => "gsbase",
        }
    }
}

/// A place that holds a value between statements.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord, Serialize, Deserialize)]
pub enum Loc {
    /// A general register, 64 bits, an index into [`REGS`].
    Reg(u8),
    /// 1 bit.
    Flag(Flag),
    /// A temporary. Its width is part of its name: `t3:32` and `t3:64` are two of them.
    Tmp(u32, Width),
    /// A vector register, 128 bits (the upper half of a ymm register is not modelled).
    Xmm(u8),
    /// The base address of a segment, 64 bits. An unknown input that nothing changes, a call neither:
    /// [`Function::check`] refuses to set it.
    Base(Seg),
}

impl Loc {
    pub fn width(self) -> Width {
        match self {
            Loc::Reg(_) | Loc::Base(_) => 64,
            Loc::Flag(_) => 1,
            Loc::Tmp(_, w) => w,
            Loc::Xmm(_) => 128,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum UnOp {
    Not,
    Neg,
}

/// Both operands and the result have the same width.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum BinOp {
    Add,
    Sub,
    Mul,
    UDiv,
    URem,
    SDiv,
    SRem,
    And,
    Or,
    Xor,
    Shl,
    LShr,
    AShr,
}

/// Both operands have the same width, the result has 1 bit.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum CmpOp {
    Eq,
    Ne,
    Ult,
    Ule,
    Slt,
    Sle,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Expr {
    /// The value has no bits above the width.
    Const(Width, u128),
    Loc(Loc),
    /// 1, 2, 4, 8 or 16 bytes at a 64-bit address.
    Load(u8, Arc<Expr>),
    Un(UnOp, Arc<Expr>),
    Bin(BinOp, Arc<Expr>, Arc<Expr>),
    Cmp(CmpOp, Arc<Expr>, Arc<Expr>),
    /// The condition has 1 bit.
    Ite(Arc<Expr>, Arc<Expr>, Arc<Expr>),
    /// To a width that is greater or the same.
    Zext(Width, Arc<Expr>),
    Sext(Width, Arc<Expr>),
    /// Bits `hi` down to `lo`, both included.
    Extract(u8, u8, Arc<Expr>),
    /// The first operand is the upper part.
    Concat(Arc<Expr>, Arc<Expr>),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Stmt {
    Set(Loc, Expr),
    /// `value` has 8 × `bytes` bits.
    Store {
        bytes: u8,
        addr: Expr,
        value: Expr,
    },
    /// Any value.
    Havoc(Loc),
}

/// How a block ends. A block is named by its index in [`Function::blocks`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Term {
    Goto(usize),
    If(Expr, usize, usize),
    /// A jump to a known set of targets: the first pair whose value equals the 64-bit selector, or the default.
    Switch(Expr, Vec<(u64, usize)>, usize),
    /// Calls the function at the address and goes on at the block. The return address is not in memory. The
    /// callee follows the calling convention of the function's [`Abi`]: it may change the registers that are not
    /// preserved (on Windows `xmm6` to `xmm15` are preserved, elsewhere no vector register), the flags, and memory.
    /// Of the stack frame of its caller it changes only what is its own, [`Abi::home`] and its arguments on the
    /// stack, unless it was given an address.
    Call(Expr, usize),
    /// Returns to the address. `rsp` has been raised already.
    Ret(Expr),
    /// Stops abnormally: a breakpoint, a division fault, `ud2`.
    Trap(u8),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Default, Serialize, Deserialize)]
pub enum Abi {
    /// Linux, macOS, BSD.
    #[default]
    SysV,
    Windows,
}

impl Abi {
    /// Registers that carry arguments, in order.
    pub fn args(self) -> &'static [u8] {
        match self {
            Abi::SysV => &[7, 6, 2, 1, 8, 9],
            Abi::Windows => &[1, 2, 8, 9],
        }
    }

    /// Registers that a call leaves as they were. `rsp` is among them.
    pub fn preserved(self) -> &'static [u8] {
        match self {
            Abi::SysV => &[3, 4, 5, 12, 13, 14, 15],
            Abi::Windows => &[3, 4, 5, 6, 7, 12, 13, 14, 15],
        }
    }

    /// So many bytes from `rsp` of a call on belong to the callee, whatever it is: on Windows it may write there, and
    /// the caller must have left the room.
    pub fn home(self) -> u8 {
        match self {
            Abi::SysV => 0,
            Abi::Windows => 32,
        }
    }
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Block {
    /// Where the block was in the program, if it was there.
    pub addr: Option<u64>,
    pub stmts: Vec<Stmt>,
    pub term: Option<Term>,
}

/// Entered at block 0. At the entry the 8 bytes at `rsp` are the return address.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Function {
    pub name: String,
    pub addr: u64,
    pub abi: Abi,
    pub blocks: Vec<Block>,
}

pub fn mask(w: Width) -> u128 {
    if w >= 128 { u128::MAX } else { (1 << w) - 1 }
}

impl Expr {
    pub fn int(w: Width, v: u128) -> Expr {
        Expr::Const(w, v & mask(w))
    }

    pub fn reg(r: u8) -> Expr {
        Expr::Loc(Loc::Reg(r))
    }

    pub fn un(op: UnOp, a: Expr) -> Expr {
        Expr::Un(op, Arc::new(a))
    }

    pub fn bin(op: BinOp, a: Expr, b: Expr) -> Expr {
        Expr::Bin(op, Arc::new(a), Arc::new(b))
    }

    pub fn cmp(op: CmpOp, a: Expr, b: Expr) -> Expr {
        Expr::Cmp(op, Arc::new(a), Arc::new(b))
    }

    pub fn ite(c: Expr, a: Expr, b: Expr) -> Expr {
        Expr::Ite(Arc::new(c), Arc::new(a), Arc::new(b))
    }

    pub fn load(bytes: u8, addr: Expr) -> Expr {
        Expr::Load(bytes, Arc::new(addr))
    }

    pub fn zext(w: Width, a: Expr) -> Expr {
        Expr::Zext(w, Arc::new(a))
    }

    pub fn sext(w: Width, a: Expr) -> Expr {
        Expr::Sext(w, Arc::new(a))
    }

    pub fn extract(hi: u8, lo: u8, a: Expr) -> Expr {
        Expr::Extract(hi, lo, Arc::new(a))
    }

    pub fn concat(hi: Expr, lo: Expr) -> Expr {
        Expr::Concat(Arc::new(hi), Arc::new(lo))
    }

    /// The width of a well-formed expression, or what is wrong with it.
    pub fn width(&self) -> Result<Width, String> {
        let same = |a: &Expr, b: &Expr| {
            let (x, y) = (a.width()?, b.width()?);
            if x == y { Ok(x) } else { Err(format!("operands of {x} and {y} bits: {self}")) }
        };
        let wide = |w: Width| {
            if (1..=128).contains(&w) { Ok(w) } else { Err(format!("a width of {w} bits: {self}")) }
        };
        match self {
            Expr::Const(w, v) => {
                if *v & !mask(wide(*w)?) == 0 {
                    Ok(*w)
                } else {
                    Err(format!("{v:#x} has more than {w} bits"))
                }
            }
            Expr::Loc(Loc::Reg(r) | Loc::Xmm(r)) if *r > 15 => Err(format!("there is no register {r}")),
            Expr::Loc(l) => wide(l.width()),
            Expr::Load(n, a) => {
                check_access(*n, a)?;
                Ok(n * 8)
            }
            Expr::Un(_, a) => a.width(),
            Expr::Bin(_, a, b) => same(a, b),
            Expr::Cmp(_, a, b) => same(a, b).map(|_| 1),
            Expr::Ite(c, a, b) => {
                if c.width()? != 1 {
                    return Err(format!("a condition of more than 1 bit: {c}"));
                }
                same(a, b)
            }
            Expr::Zext(w, a) | Expr::Sext(w, a) => {
                if a.width()? <= wide(*w)? {
                    Ok(*w)
                } else {
                    Err(format!("extended to fewer bits: {self}"))
                }
            }
            Expr::Extract(hi, lo, a) => {
                if lo <= hi && *hi < a.width()? {
                    Ok(hi - lo + 1)
                } else {
                    Err(format!("bits out of range: {self}"))
                }
            }
            Expr::Concat(a, b) => {
                let w = u16::from(a.width()?) + u16::from(b.width()?);
                u8::try_from(w).ok().filter(|w| *w <= 128).ok_or(format!("a width of {w} bits: {self}"))
            }
        }
    }

    /// Calls `f` for this expression and all in it.
    pub fn visit(&self, f: &mut impl FnMut(&Expr)) {
        f(self);
        match self {
            Expr::Const(..) | Expr::Loc(_) => {}
            Expr::Load(_, a) | Expr::Un(_, a) | Expr::Zext(_, a) | Expr::Sext(_, a) | Expr::Extract(_, _, a) => {
                a.visit(f);
            }
            Expr::Bin(_, a, b) | Expr::Cmp(_, a, b) | Expr::Concat(a, b) => {
                a.visit(f);
                b.visit(f);
            }
            Expr::Ite(c, a, b) => {
                c.visit(f);
                a.visit(f);
                b.visit(f);
            }
        }
    }
}

fn check_access(bytes: u8, addr: &Expr) -> Result<(), String> {
    if !matches!(bytes, 1 | 2 | 4 | 8 | 16) {
        return Err(format!("an access of {bytes} bytes"));
    }
    if addr.width()? != 64 {
        return Err(format!("an address that is not 64 bits wide: {addr}"));
    }
    Ok(())
}

impl Term {
    pub fn targets(&self) -> Vec<usize> {
        match self {
            Term::Goto(a) | Term::Call(_, a) => vec![*a],
            Term::If(_, a, b) => vec![*a, *b],
            Term::Switch(_, cases, other) => cases.iter().map(|c| c.1).chain([*other]).collect(),
            Term::Ret(_) | Term::Trap(_) => vec![],
        }
    }
}

impl Function {
    /// Whether every width fits, every block ends, and every target exists. All other parts of Firefly
    /// take functions that pass.
    pub fn check(&self) -> Result<(), String> {
        if self.blocks.is_empty() {
            return Err("a function without blocks".into());
        }
        for (i, b) in self.blocks.iter().enumerate() {
            let at = |e: String| format!("bb{i}: {e}");
            let is = |e: &Expr, w: Width| match e.width() {
                Ok(x) if x == w => Ok(()),
                Ok(x) => Err(at(format!("{x} bits where {w} are needed: {e}"))),
                Err(e) => Err(at(e)),
            };
            for s in &b.stmts {
                match s {
                    Stmt::Set(l @ Loc::Base(_), _) | Stmt::Havoc(l @ Loc::Base(_)) => {
                        return Err(at(format!("{l} cannot be changed")));
                    }
                    Stmt::Set(l, e) => {
                        Expr::Loc(*l).width().map_err(at)?;
                        is(e, l.width())?;
                    }
                    Stmt::Store { bytes, addr, value } => {
                        check_access(*bytes, addr).map_err(at)?;
                        is(value, bytes * 8)?;
                    }
                    Stmt::Havoc(l) => {
                        Expr::Loc(*l).width().map_err(at)?;
                    }
                }
            }
            let term = b.term.as_ref().ok_or_else(|| at("does not end".into()))?;
            match term {
                Term::If(c, ..) => is(c, 1)?,
                Term::Switch(e, ..) | Term::Call(e, _) | Term::Ret(e) => is(e, 64)?,
                Term::Goto(_) | Term::Trap(_) => {}
            }
            if let Some(t) = term.targets().into_iter().find(|t| *t >= self.blocks.len()) {
                return Err(at(format!("goes to bb{t}, which does not exist")));
            }
        }
        Ok(())
    }
}
