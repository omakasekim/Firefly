//! What a proof consists of. The search finds it, the kernel checks it, and a certificate stores it. Nothing in here
//! is believed: a wrong proof is a proof that the kernel or the solver refuses.

use std::fmt;

use firefly_ir::{BinOp, CmpOp, Expr, Loc, UnOp, Width, eval};
use serde::{Deserialize, Serialize};

/// The size of the stack area below the stack pointer at the entry that counts as the function's own frame.
pub const STACK: u64 = 1 << 20;

/// Something of one side that has a value between two blocks.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord, Serialize, Deserialize)]
pub enum Item {
    Loc(Loc),
    /// So many bytes of the frame, at this distance from the stack pointer at the entry.
    Slot(i64, u8),
    /// So many bytes of memory at a pointer plus an offset. This is no place of its own: it says something about the
    /// memory that both sides have.
    At(Pointer, i32, u8),
}

/// Where a pointer is held.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord, Serialize, Deserialize)]
pub enum Pointer {
    Loc(Loc),
    /// 8 bytes of the frame.
    Slot(i64),
}

impl Pointer {
    pub fn item(self) -> Item {
        match self {
            Pointer::Loc(l) => Item::Loc(l),
            Pointer::Slot(off) => Item::Slot(off, 8),
        }
    }
}

impl Item {
    pub fn width(self) -> Width {
        match self {
            Item::Loc(l) => l.width(),
            Item::Slot(_, n) | Item::At(_, _, n) => n * 8,
        }
    }
}

impl fmt::Display for Item {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            Item::Loc(l) => write!(f, "{l}"),
            Item::Slot(off, n) if *off < 0 => write!(f, "mem{}[sp - {:#x}]", u16::from(*n) * 8, off.unsigned_abs()),
            Item::Slot(off, n) => write!(f, "mem{}[sp + {off:#x}]", u16::from(*n) * 8),
            Item::At(p, off, n) => write!(f, "mem{}[{} + {off}]", u16::from(*n) * 8, p.item()),
        }
    }
}

/// The original, or the candidate.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord, Serialize, Deserialize)]
pub enum Side {
    Original,
    Candidate,
}

impl Side {
    pub const BOTH: [Side; 2] = [Side::Original, Side::Candidate];
}

/// A value in terms of the items of both sides.
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord, Serialize, Deserialize)]
pub enum Value {
    Const(Width, #[serde(with = "hex")] u128),
    /// The stack pointer at the entry plus an offset.
    Sp(i64),
    Item(Side, Item),
    Bin(Op, Box<Value>, Box<Value>),
    Zext(Width, Box<Value>),
    Sext(Width, Box<Value>),
    Extract(u8, u8, Box<Value>),
    /// The first above the second.
    Concat(Box<Value>, Box<Value>),
}

/// [`BinOp`] with an order, so that values can be sorted.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord, Serialize, Deserialize)]
pub enum Op {
    Add,
    Mul,
    Xor,
    Sub,
    And,
    Or,
    Shl,
    LShr,
    AShr,
}

impl Op {
    pub fn bin(self) -> BinOp {
        match self {
            Op::Add => BinOp::Add,
            Op::Mul => BinOp::Mul,
            Op::Xor => BinOp::Xor,
            Op::Sub => BinOp::Sub,
            Op::And => BinOp::And,
            Op::Or => BinOp::Or,
            Op::Shl => BinOp::Shl,
            Op::LShr => BinOp::LShr,
            Op::AShr => BinOp::AShr,
        }
    }

    pub fn of(op: BinOp) -> Option<Op> {
        use Op::*;
        [Add, Mul, Xor, Sub, And, Or, Shl, LShr, AShr].into_iter().find(|o| o.bin() == op)
    }
}

impl Value {
    pub fn bin(op: Op, a: Value, b: Value) -> Value {
        Value::Bin(op, Box::new(a), Box::new(b))
    }

    /// The same as an expression over the locations of one side, if it can be said.
    pub fn from_expr(side: Side, e: &Expr) -> Option<Value> {
        let of = |e: &Expr| Some(Box::new(Value::from_expr(side, e)?));
        Some(match e {
            Expr::Const(w, v) => Value::Const(*w, *v),
            Expr::Loc(Loc::Base(_)) => return None,
            Expr::Loc(l) => Value::Item(side, Item::Loc(*l)),
            Expr::Un(op, a) => {
                let w = e.width().ok()?;
                let ones = Box::new(Value::Const(w, firefly_ir::mask(w)));
                // Minus one times something is its negative, and all ones flip every bit.
                Value::Bin(if *op == UnOp::Not { Op::Xor } else { Op::Mul }, of(a)?, ones)
            }
            Expr::Bin(op, a, b) => Value::Bin(Op::of(*op)?, of(a)?, of(b)?),
            Expr::Zext(w, a) => Value::Zext(*w, of(a)?),
            Expr::Sext(w, a) => Value::Sext(*w, of(a)?),
            Expr::Extract(h, l, a) => Value::Extract(*h, *l, of(a)?),
            Expr::Concat(a, b) => Value::Concat(of(a)?, of(b)?),
            Expr::Load(..) | Expr::Cmp(..) | Expr::Ite(..) => return None,
        })
    }

    /// The value, if the items have the given ones.
    pub fn eval(&self, sp: u64, item: &impl Fn(Side, Item) -> Option<u128>) -> Option<u128> {
        let w = self.width()?;
        let m = firefly_ir::mask(w);
        Some(match self {
            Value::Const(_, v) => *v,
            Value::Sp(o) => sp.wrapping_add(*o as u64).into(),
            Value::Item(s, i) => item(*s, *i)?,
            Value::Bin(op, a, b) => eval::bin(op.bin(), w, a.eval(sp, item)?, b.eval(sp, item)?),
            Value::Zext(_, a) => a.eval(sp, item)?,
            Value::Sext(_, a) => eval::signed(a.width()?, a.eval(sp, item)?) as u128 & m,
            Value::Extract(_, l, a) => a.eval(sp, item)? >> l & m,
            Value::Concat(a, b) => a.eval(sp, item)? << b.width()? | b.eval(sp, item)?,
        })
    }

    /// The width, if the parts fit together.
    pub fn width(&self) -> Option<Width> {
        match self {
            Value::Const(w, v) => (1..=128).contains(w).then_some(*w).filter(|w| *v & !firefly_ir::mask(*w) == 0),
            Value::Sp(_) => Some(64),
            Value::Item(_, i) => Some(i.width()),
            Value::Bin(_, a, b) => a.width().filter(|w| b.width() == Some(*w)),
            Value::Zext(w, a) | Value::Sext(w, a) => a.width().filter(|x| x <= w && *w <= 128).map(|_| *w),
            Value::Extract(h, l, a) => a.width().filter(|w| l <= h && h < w).map(|_| h - l + 1),
            Value::Concat(a, b) => a.width()?.checked_add(b.width()?).filter(|w| *w <= 128),
        }
    }

    pub fn items(&self, f: &mut impl FnMut(Side, Item)) {
        match self {
            Value::Const(..) | Value::Sp(_) => {}
            Value::Item(s, i) => f(*s, *i),
            Value::Bin(_, a, b) | Value::Concat(a, b) => {
                a.items(f);
                b.items(f);
            }
            Value::Zext(_, a) | Value::Sext(_, a) | Value::Extract(_, _, a) => a.items(f),
        }
    }
}

impl fmt::Display for Value {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            Value::Const(_, v) => write!(f, "{v:#x}"),
            Value::Sp(o) if *o < 0 => write!(f, "sp - {:#x}", o.unsigned_abs()),
            Value::Sp(o) => write!(f, "sp + {o:#x}"),
            Value::Item(Side::Original, i) => write!(f, "{i}"),
            Value::Item(Side::Candidate, i) => write!(f, "{i}'"),
            Value::Bin(op, a, b) => {
                let op = match op {
                    Op::Add => "+",
                    Op::Mul => "*",
                    Op::Xor => "^",
                    Op::Sub => "-",
                    Op::And => "&",
                    Op::Or => "|",
                    Op::Shl => "<<",
                    Op::LShr => ">>u",
                    Op::AShr => ">>s",
                };
                write!(f, "({a} {op} {b})")
            }
            Value::Zext(w, a) => write!(f, "zx{w}({a})"),
            Value::Sext(w, a) => write!(f, "sx{w}({a})"),
            Value::Extract(h, l, a) => write!(f, "{a}[{h}:{l}]"),
            Value::Concat(a, b) => write!(f, "cat({a}, {b})"),
        }
    }
}

/// What is known about one item at a cut. A value may use only items that stand before it.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Def {
    pub side: Side,
    pub item: Item,
    /// Nothing means that any value is possible.
    pub is: Option<Value>,
    /// It may have been computed from the stack pointer.
    pub tainted: bool,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Fact(pub CmpOp, pub Value, pub Value);

impl fmt::Display for Fact {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        let op = match self.0 {
            CmpOp::Eq => "==",
            CmpOp::Ne => "!=",
            CmpOp::Ult => "<u",
            CmpOp::Ule => "<=u",
            CmpOp::Slt => "<s",
            CmpOp::Sle => "<=s",
        };
        write!(f, "{} {op} {}", self.1, self.2)
    }
}

/// What holds whenever both sides are at a cut. Beside what is listed, all memory is the same on both sides, but for
/// the frame: with [`Memory::Split`] nothing is known of a byte of the frame that is not in a listed slot; else only
/// listed slots may differ.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct Relation {
    pub defs: Vec<Def>,
    pub facts: Vec<Fact>,
    /// Addresses of bytes that are not in the frame. The original has used them before, or others that say the same.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub far: Vec<Value>,
    /// Whether the frame of a side may hold a value that was computed from the stack pointer.
    pub frame_tainted: [bool; 2],
}

/// How the frame is told apart from other memory.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum Memory {
    /// The frame is only used at constant distances from the entry stack pointer, and its address never leaves the
    /// function: each byte is a variable of its own. Assumes that other addresses do not point into the frame.
    Split,
    /// One memory; addresses that were computed from the stack pointer may be anything. The frame's address never
    /// leaves the function. The same assumption.
    Private,
    /// One memory and no assumption.
    Flat,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Case {
    #[serde(with = "hex")]
    pub value: u128,
    pub to: usize,
}

/// A node of a [`Cover`]: one copy of a block.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Node {
    pub block: usize,
    /// One for each target of the block's end, in the order of [`firefly_ir::Term::targets`].
    pub next: Vec<Edge>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum Edge {
    To(usize),
    /// Chooses the copy by the value of an item.
    By(Item, Vec<Case>, Box<Edge>),
    /// Claimed to be impossible. This has to be proven.
    Never,
}

/// The blocks of a function, some of them copied: this unrolls loops and tells the states of a dispatcher apart.
/// Entered at node 0. As every edge goes to a copy of the block it went to before, a cover does what the function
/// does, whatever the search thought when it made it.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct Cover {
    pub nodes: Vec<Node>,
}

/// A pair of points at which both sides are at the same time, and what holds there. Both are before the first
/// statement of the node.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Cut {
    pub at: [usize; 2],
    /// Other copies of the same two blocks, from which both sides go on. So a loop can be told in one way up to here
    /// and in another way afterwards: four rounds at once first, and then one by one.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub on: Option<[usize; 2]>,
    pub relation: Relation,
    /// More registers that are the same on both sides. The proof does without this. Only what is said beside it rests on
    /// that, and it is shown as well.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub same: Vec<Loc>,
}

impl Cut {
    /// The nodes from which both sides go on.
    pub fn start(&self) -> [usize; 2] {
        self.on.unwrap_or(self.at)
    }
}

/// The place of a havoc statement: node of the cover, index of the statement.
pub type Site = (usize, usize);

/// How a question is put. In every way `unsat` means that the goals hold.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct How {
    /// In the normal form of [`crate::mba`].
    pub normal: bool,
    /// Without the conditions that seem to have nothing to do with the goal, and without those about memory.
    pub slice: bool,
    /// With functions of which nothing is known in the place of products, quotients and remainders. What holds for all
    /// functions holds for these, and where both sides compute the same products on different ways it is much easier to
    /// see.
    pub apart: bool,
    /// With a goal of its own for each way that the two sides may have come, and with one address in the place of another
    /// that seems to be the same. That it is the same is asked as well.
    pub parts: bool,
}

/// How one question is put.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Way {
    pub cut: usize,
    /// The number of the obligation at the cut.
    pub question: usize,
    /// With a number, each goal of the obligation is a question of its own, and this is about that one.
    pub goal: Option<usize>,
    pub how: How,
}

/// Memory that always holds the same bytes, such as the jump tables of a program.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct Constant {
    pub addr: u64,
    pub bytes: Vec<u8>,
}

impl Constant {
    pub fn holds(&self, a: u64) -> bool {
        self.has(a, 1)
    }

    /// Whether all of `n` bytes are in it.
    pub fn has(&self, a: u64, n: u8) -> bool {
        let (d, len) = (a.wrapping_sub(self.addr), self.bytes.len() as u64);
        d < len && len - d >= n.into()
    }
}

/// A call that happens at the same time on both sides.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Call {
    /// The nodes of the covers.
    pub at: [usize; 2],
    /// How many bytes of the stack the callee takes as arguments at most. `None` compares everything that one of the
    /// functions has put there.
    pub args: Option<u32>,
    /// Takes for granted that the callee leaves its arguments on the stack as they were. They belong to it, so
    /// otherwise nothing is known of them after the call.
    pub kept: bool,
    /// The callee may leave something in every byte of the stack below this offset, and in none from it on. Nothing if
    /// the stack pointer is not at a constant distance.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub dead: Option<i64>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Proof {
    pub memory: Memory,
    /// Whether the entry stack pointer may be taken to be aligned as the calling convention says.
    pub aligned: bool,
    pub covers: [Cover; 2],
    /// The first is the entry.
    pub cuts: Vec<Cut>,
    pub calls: Vec<Call>,
    /// Undefined values that are the same on both sides.
    pub havoc: Vec<(Site, Site)>,
    /// What is compared at a return beside the return address, rax, the preserved registers and memory.
    pub outputs: Vec<Loc>,
    /// The questions that the solver cannot answer in the plain way.
    pub ways: Vec<Way>,
    /// Assumed to be in memory whenever it is read.
    pub constants: Vec<Constant>,
    /// So many bytes of the function's own arguments on the stack belong to its frame.
    #[serde(default, skip_serializing_if = "none")]
    pub args: u32,
    /// Bytes of the frame that a side writes at constant distances.
    pub written: [Vec<(i64, u8)>; 2],
}

pub(crate) fn none(n: &u32) -> bool {
    *n == 0
}

/// 128-bit numbers do not survive every JSON reader, so they are written as text.
pub mod hex {
    use serde::{Deserialize, Deserializer, Serializer, de::Error};

    pub fn serialize<S: Serializer>(v: &u128, s: S) -> Result<S::Ok, S::Error> {
        s.serialize_str(&format!("{v:#x}"))
    }

    pub fn deserialize<'de, D: Deserializer<'de>>(d: D) -> Result<u128, D::Error> {
        let s = String::deserialize(d)?;
        let h = s.strip_prefix("0x").ok_or_else(|| D::Error::custom("0x expected"))?;
        u128::from_str_radix(h, 16).map_err(D::Error::custom)
    }
}
