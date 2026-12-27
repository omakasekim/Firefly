//! One x86-64 instruction in the language of Firefly.
//!
//! What is written here is checked against an emulator and a processor, instruction by instruction
//! (tests/semantics.rs). What the manual leaves undefined is havoc. What is not here is refused by its name.

use firefly_ir::{BinOp, CmpOp, Expr, Flag, Loc, RSP, Seg, Stmt, UnOp, Width};
use iced_x86::{ConditionCode, Instruction, Mnemonic, OpKind, Register};

/// Where control goes inside the lifter: to a later part of the same instruction or to an address.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum To {
    Part(usize),
    At(u64),
}

#[derive(Clone, Debug)]
pub(crate) enum End {
    Goto(To),
    If(Expr, To, To),
    Trap(u8),
    /// A jump to an address that is computed.
    Jump(Expr),
    /// `rsp` is as it was before the call.
    Call(Expr),
    /// `rsp` has been raised; the address was at the top of the stack.
    Ret(Expr),
}

#[derive(Clone, Debug)]
pub(crate) struct Part {
    pub stmts: Vec<Stmt>,
    pub end: End,
}

/// Something that must hold before the instruction, or it may not be lifted this way.
#[derive(Clone, Debug)]
pub(crate) struct Need {
    pub cond: Expr,
    pub what: &'static str,
}

#[derive(Clone, Debug)]
pub(crate) struct Lifted {
    pub parts: Vec<Part>,
    pub needs: Vec<Need>,
    /// The direction flag after the instruction, if it changes it.
    pub df: Option<bool>,
    /// Whether it reads the auxiliary carry flag.
    pub reads_af: bool,
}

/// What the lifter knows before an instruction.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub(crate) struct Ctx {
    /// The direction flag, which the language does not have.
    pub df: Option<bool>,
    /// Keep the auxiliary carry flag in [`AF`]. Only functions that read it need that.
    pub af: bool,
}

/// The language has no auxiliary carry flag. A function that reads it gets it in this temporary.
pub(crate) const AF: Loc = Loc::Tmp(0, 1);

/// Bits of the flags register that a program can set and that change how the processor works.
const SYSTEM: u128 = 0x24_4500;

type Res<T> = Result<T, String>;

struct B<'a> {
    i: &'a Instruction,
    ctx: Ctx,
    tmp: &'a mut u32,
    stmts: Vec<Stmt>,
    parts: Vec<Part>,
    needs: Vec<Need>,
    df: Option<bool>,
    reads_af: bool,
}

fn c(w: Width, v: u128) -> Expr {
    Expr::int(w, v)
}
fn bin(op: BinOp, a: &Expr, b: &Expr) -> Expr {
    if let (Expr::Const(w, x), Expr::Const(_, y)) = (a, b) {
        return c(*w, firefly_ir::eval::bin(op, *w, *x, *y));
    }
    Expr::bin(op, a.clone(), b.clone())
}
fn add(a: &Expr, b: &Expr) -> Expr {
    bin(BinOp::Add, a, b)
}
fn sub(a: &Expr, b: &Expr) -> Expr {
    bin(BinOp::Sub, a, b)
}
fn mul(a: &Expr, b: &Expr) -> Expr {
    bin(BinOp::Mul, a, b)
}
fn and(a: &Expr, b: &Expr) -> Expr {
    bin(BinOp::And, a, b)
}
fn or(a: &Expr, b: &Expr) -> Expr {
    bin(BinOp::Or, a, b)
}
fn xor(a: &Expr, b: &Expr) -> Expr {
    bin(BinOp::Xor, a, b)
}
fn shl(a: &Expr, b: &Expr) -> Expr {
    bin(BinOp::Shl, a, b)
}
fn shr(a: &Expr, b: &Expr) -> Expr {
    bin(BinOp::LShr, a, b)
}
fn sar(a: &Expr, b: &Expr) -> Expr {
    bin(BinOp::AShr, a, b)
}
fn not(a: &Expr) -> Expr {
    if let Expr::Const(w, v) = a {
        return c(*w, !v);
    }
    Expr::un(UnOp::Not, a.clone())
}
fn neg(a: &Expr) -> Expr {
    Expr::un(UnOp::Neg, a.clone())
}
fn cmp(op: CmpOp, a: &Expr, b: &Expr) -> Expr {
    if let (Expr::Const(w, x), Expr::Const(_, y)) = (a, b) {
        return c(1, firefly_ir::eval::cmp(op, *w, *x, *y).into());
    }
    Expr::cmp(op, a.clone(), b.clone())
}
fn eq(a: &Expr, b: &Expr) -> Expr {
    cmp(CmpOp::Eq, a, b)
}
fn ne(a: &Expr, b: &Expr) -> Expr {
    cmp(CmpOp::Ne, a, b)
}
fn ult(a: &Expr, b: &Expr) -> Expr {
    cmp(CmpOp::Ult, a, b)
}
fn ule(a: &Expr, b: &Expr) -> Expr {
    cmp(CmpOp::Ule, a, b)
}
fn ite(q: &Expr, a: &Expr, b: &Expr) -> Expr {
    if let Expr::Const(_, v) = q {
        return if *v == 1 { a.clone() } else { b.clone() };
    }
    Expr::ite(q.clone(), a.clone(), b.clone())
}
fn ext(hi: u8, lo: u8, a: &Expr) -> Expr {
    if let Expr::Const(_, v) = a {
        return c(hi - lo + 1, v >> lo);
    }
    if lo == 0 && a.width() == Ok(hi + 1) { a.clone() } else { Expr::extract(hi, lo, a.clone()) }
}
fn bit(a: &Expr, n: u8) -> Expr {
    ext(n, n, a)
}
fn cat(a: &Expr, b: &Expr) -> Expr {
    Expr::concat(a.clone(), b.clone())
}
fn zx(w: Width, a: &Expr) -> Expr {
    match a {
        Expr::Const(_, v) => c(w, *v),
        _ if a.width() == Ok(w) => a.clone(),
        _ => Expr::zext(w, a.clone()),
    }
}
fn sx(w: Width, a: &Expr) -> Expr {
    match a {
        Expr::Const(from, v) => c(w, firefly_ir::eval::signed(*from, *v) as u128),
        _ if a.width() == Ok(w) => a.clone(),
        _ => Expr::sext(w, a.clone()),
    }
}
fn flag(f: Flag) -> Expr {
    Expr::Loc(Loc::Flag(f))
}
fn reg(r: u8) -> Expr {
    Expr::reg(r)
}
fn all(w: Width) -> Expr {
    c(w, u128::MAX)
}

/// The lanes of a vector, the lowest first, as one value.
fn join(lanes: &[Expr]) -> Expr {
    let mut it = lanes.iter();
    let first = it.next().cloned().unwrap_or(c(1, 0));
    it.fold(first, |low, l| cat(l, &low))
}

fn lanes(a: &Expr, w: Width) -> Vec<Expr> {
    (0..128 / w).map(|i| ext(i * w + w - 1, i * w, a)).collect()
}

/// Whether the lowest 8 bits have an even number of ones.
fn even(r: &Expr) -> Expr {
    // Bit n of the constant tells it for the four bits n.
    let n = xor(&ext(7, 4, r), &ext(3, 0, r));
    bit(&shr(&c(16, 0x9669), &zx(16, &n)), 0)
}

/// The number of a general register, its lowest bit and its width.
fn gpr(r: Register) -> Option<(u8, u8, Width)> {
    if !r.is_gpr() {
        return None;
    }
    let n = r.full_register().number() as u8;
    let high = matches!(r, Register::AH | Register::BH | Register::CH | Register::DH);
    Some((n, if high { 8 } else { 0 }, r.size() as u8 * 8))
}

pub(crate) fn condition(cc: ConditionCode) -> Option<Expr> {
    use ConditionCode as C;
    let (cf, zf, sf, of, pf) = (flag(Flag::Cf), flag(Flag::Zf), flag(Flag::Sf), flag(Flag::Of), flag(Flag::Pf));
    Some(match cc {
        C::o => of,
        C::no => not(&of),
        C::b => cf,
        C::ae => not(&cf),
        C::e => zf,
        C::ne => not(&zf),
        C::be => or(&cf, &zf),
        C::a => not(&or(&cf, &zf)),
        C::s => sf,
        C::ns => not(&sf),
        C::p => pf,
        C::np => not(&pf),
        C::l => ne(&sf, &of),
        C::ge => eq(&sf, &of),
        C::le => or(&zf, &ne(&sf, &of)),
        C::g => and(&not(&zf), &eq(&sf, &of)),
        _ => return None,
    })
}

/// Lifts one instruction. Temporaries are numbered from `tmp` on.
pub(crate) fn lift(i: &Instruction, ctx: Ctx, tmp: &mut u32) -> Res<Lifted> {
    let mut b = B { i, ctx, tmp, stmts: vec![], parts: vec![], needs: vec![], df: None, reads_af: false };
    b.go()?;
    if !b.stmts.is_empty() || b.parts.is_empty() {
        b.end(End::Goto(To::At(i.next_ip())));
    }
    Ok(Lifted { parts: b.parts, needs: b.needs, df: b.df, reads_af: b.reads_af })
}

impl B<'_> {
    // ----- statements -----

    fn set(&mut self, l: Loc, e: Expr) {
        self.stmts.push(Stmt::Set(l, e));
    }

    /// Puts a value into a new temporary, unless it is as simple as one.
    fn t(&mut self, e: Expr) -> Expr {
        if matches!(e, Expr::Const(..) | Expr::Loc(Loc::Tmp(..))) {
            return e;
        }
        let l = self.fresh(e.width().unwrap_or(1));
        self.set(l, e);
        Expr::Loc(l)
    }

    fn fresh(&mut self, w: Width) -> Loc {
        *self.tmp += 1;
        Loc::Tmp(*self.tmp, w)
    }

    /// A value the processor does not define.
    fn any(&mut self, w: Width) -> Expr {
        let l = self.fresh(w);
        self.stmts.push(Stmt::Havoc(l));
        Expr::Loc(l)
    }

    fn end(&mut self, end: End) {
        self.parts.push(Part { stmts: std::mem::take(&mut self.stmts), end });
    }

    fn flag(&mut self, f: Flag, e: Expr) {
        self.set(Loc::Flag(f), e);
    }

    fn undefined(&mut self, flags: &[Flag]) {
        for f in flags {
            self.stmts.push(Stmt::Havoc(Loc::Flag(*f)));
        }
    }

    fn af(&mut self, e: impl FnOnce() -> Expr) {
        if self.ctx.af {
            self.set(AF, e());
        }
    }

    fn af_undefined(&mut self) {
        if self.ctx.af {
            self.stmts.push(Stmt::Havoc(AF));
        }
    }

    // ----- operands -----

    fn addr(&self, segment: bool) -> Res<Expr> {
        let i = self.i;
        let (base, index) = (i.memory_base(), i.memory_index());
        let disp = i.memory_displacement64();
        if base == Register::RIP || base == Register::EIP {
            // iced has added the address of the next instruction already.
            return self.segment(c(64, disp.into()), segment);
        }
        let narrow = [base, index].iter().any(|r| r.is_gpr32())
            || (base == Register::None && index == Register::None && i.memory_displ_size() == 4);
        let w: Width = if narrow { 32 } else { 64 };
        let mut sum: Option<Expr> = None;
        for (r, scale) in [(base, 1), (index, i.memory_index_scale())] {
            if r == Register::None {
                continue;
            }
            let Some((n, 0, size)) = gpr(r) else { return Err(format!("an address with {r:?}")) };
            if size != w {
                return Err("a 16-bit address".into());
            }
            let v = ext(w - 1, 0, &reg(n));
            let v = if scale == 1 { v } else { mul(&v, &c(w, scale.into())) };
            sum = Some(match sum {
                Some(s) => add(&s, &v),
                None => v,
            });
        }
        let d = u128::from(disp) & firefly_ir::mask(w);
        let e = match sum {
            None => c(w, d),
            Some(s) if d == 0 => s,
            Some(s) if d >> (w - 1) == 1 => sub(&s, &c(w, d.wrapping_neg())),
            Some(s) => add(&s, &c(w, d)),
        };
        self.segment(zx(64, &e), segment)
    }

    fn segment(&self, e: Expr, wanted: bool) -> Res<Expr> {
        if !wanted {
            return Ok(e);
        }
        match self.i.memory_segment() {
            Register::FS => Ok(add(&Expr::Loc(Loc::Base(Seg::Fs)), &e)),
            Register::GS => Ok(add(&Expr::Loc(Loc::Base(Seg::Gs)), &e)),
            _ => Ok(e),
        }
    }

    /// The width of an operand.
    fn width(&self, n: u32) -> Res<Width> {
        match self.i.op_kind(n) {
            OpKind::Register => {
                let r = self.i.op_register(n);
                if r.is_gpr() || r.is_xmm() {
                    Ok((r.size() * 8) as u8)
                } else {
                    Err(format!("the register {r:?} is not modelled"))
                }
            }
            OpKind::Memory => match self.i.memory_size().size() {
                s @ (1 | 2 | 4 | 8 | 16) => Ok(s as u8 * 8),
                s => Err(format!("a memory operand of {s} bytes")),
            },
            k => Err(format!("an operand of the kind {k:?}")),
        }
    }

    fn is_mem(&self, n: u32) -> bool {
        self.i.op_kind(n) == OpKind::Memory
    }

    fn read_reg(&self, r: Register) -> Res<Expr> {
        if r.is_xmm() && r.number() < 16 {
            return Ok(Expr::Loc(Loc::Xmm(r.number() as u8)));
        }
        let (n, lo, w) = gpr(r).ok_or_else(|| format!("the register {r:?} is not modelled"))?;
        Ok(ext(lo + w - 1, lo, &reg(n)))
    }

    /// Reads an operand. Memory is read once, into a temporary. `w` is the width of immediates.
    fn read(&mut self, n: u32, w: Width) -> Res<Expr> {
        match self.i.op_kind(n) {
            OpKind::Register => self.read_reg(self.i.op_register(n)),
            OpKind::Memory => {
                let bytes = self.width(n)? / 8;
                let a = self.addr(true)?;
                Ok(self.t(Expr::load(bytes, a)))
            }
            k if self.i.try_immediate(n).is_ok() => {
                let v = self.i.immediate(n);
                if w < 8 {
                    return Err(format!("an operand of the kind {k:?}"));
                }
                Ok(c(w, v.into()))
            }
            k => Err(format!("an operand of the kind {k:?}")),
        }
    }

    fn write_reg(&mut self, r: Register, v: &Expr) -> Res<()> {
        if r.is_xmm() && r.number() < 16 {
            self.set(Loc::Xmm(r.number() as u8), v.clone());
            return Ok(());
        }
        let (n, lo, w) = gpr(r).ok_or_else(|| format!("the register {r:?} is not modelled"))?;
        let old = reg(n);
        let new = match (w, lo) {
            (64, _) => v.clone(),
            (32, _) => zx(64, v),
            (_, 0) => cat(&ext(63, w, &old), v),
            _ => cat(&ext(63, 16, &old), &cat(v, &ext(7, 0, &old))),
        };
        self.set(Loc::Reg(n), new);
        Ok(())
    }

    fn write(&mut self, n: u32, v: &Expr) -> Res<()> {
        match self.i.op_kind(n) {
            OpKind::Register => self.write_reg(self.i.op_register(n), v),
            OpKind::Memory => {
                let addr = self.addr(true)?;
                let bytes = self.width(n)? / 8;
                self.stmts.push(Stmt::Store { bytes, addr, value: v.clone() });
                Ok(())
            }
            k => Err(format!("a result to an operand of the kind {k:?}")),
        }
    }

    fn push(&mut self, v: &Expr) {
        let bytes = v.width().unwrap_or(64) / 8;
        let to = sub(&reg(RSP), &c(64, bytes.into()));
        // The value may use the old rsp, so the store comes first.
        self.stmts.push(Stmt::Store { bytes, addr: to.clone(), value: v.clone() });
        self.set(Loc::Reg(RSP), to);
    }

    fn pop(&mut self, bytes: u8) -> Expr {
        let v = self.t(Expr::load(bytes, reg(RSP)));
        self.set(Loc::Reg(RSP), add(&reg(RSP), &c(64, bytes.into())));
        v
    }

    // ----- flags -----

    fn szp(&mut self, r: &Expr, w: Width) {
        self.flag(Flag::Zf, eq(r, &c(w, 0)));
        self.flag(Flag::Sf, bit(r, w - 1));
        self.flag(Flag::Pf, even(r));
    }

    /// a + b + carry with all flags.
    fn sum(&mut self, a: &Expr, b: &Expr, carry: Option<Expr>, w: Width) -> Expr {
        let r;

        let cf = match carry {
            None => {
                r = self.t(add(a, b));
                ult(&r, a)
            }
            Some(f) => {
                let f = self.t(f);
                r = self.t(add(&add(a, b), &zx(w, &f)));
                let n = w + 1;
                bit(&add(&add(&zx(n, a), &zx(n, b)), &zx(n, &f)), w)
            }
        };
        self.flag(Flag::Cf, cf);
        self.flag(Flag::Of, bit(&and(&xor(a, &r), &xor(b, &r)), w - 1));
        self.af(|| bit(&xor(&xor(a, b), &r), 4));
        self.szp(&r, w);
        r
    }

    /// a - b - borrow with all flags.
    fn difference(&mut self, a: &Expr, b: &Expr, borrow: Option<Expr>, w: Width) -> Expr {
        let r;
        let cf;
        match borrow {
            None => {
                r = self.t(sub(a, b));
                cf = ult(a, b);
            }
            Some(f) => {
                let f = self.t(f);
                r = self.t(sub(&sub(a, b), &zx(w, &f)));
                let n = w + 1;
                cf = bit(&sub(&sub(&zx(n, a), &zx(n, b)), &zx(n, &f)), w);
            }
        }
        self.flag(Flag::Cf, cf);
        self.flag(Flag::Of, bit(&and(&xor(a, b), &xor(a, &r)), w - 1));
        self.af(|| bit(&xor(&xor(a, b), &r), 4));
        self.szp(&r, w);
        r
    }

    fn logic(&mut self, r: &Expr, w: Width) {
        self.flag(Flag::Cf, c(1, 0));
        self.flag(Flag::Of, c(1, 0));
        self.af_undefined();
        self.szp(r, w);
    }

    /// The value of a flag after a shift by a variable count: unchanged when the count is 0.
    fn unless_zero(&mut self, f: Flag, zero: &Expr, v: Expr) {
        let v = ite(zero, &flag(f), &v);
        self.flag(f, v);
    }

    /// The count of a shift, masked, 8 bits.
    fn count(&mut self, n: u32, w: Width) -> Res<Expr> {
        let m = if w == 64 { 63 } else { 31 };
        let v = self.read(n, 8)?;
        Ok(match ext(7, 0, &v) {
            Expr::Const(_, v) => c(8, v & m),
            v => self.t(and(&v, &c(8, m))),
        })
    }

    fn shift(&mut self) -> Res<()> {
        let w = self.width(0)?;
        let m = self.i.mnemonic();
        let k = self.count(1, w)?;
        let a = self.read(0, w)?;
        if let Expr::Const(_, 0) = k {
            // Nothing changes, but a 32-bit register is written all the same.
            return if self.is_mem(0) { Ok(()) } else { self.write(0, &a) };
        }
        let n = zx(w, &k);
        let past = zx(w + 1, &k);
        let tail = cat(&a, &c(1, 0));
        let r = self.t(match m {
            Mnemonic::Shl | Mnemonic::Sal => shl(&a, &n),
            Mnemonic::Shr => shr(&a, &n),
            _ => sar(&a, &n),
        });
        let mut cf = match (m, &k) {
            (Mnemonic::Shl | Mnemonic::Sal, Expr::Const(_, n)) if *n <= w.into() => bit(&a, w - *n as u8),
            (Mnemonic::Shr | Mnemonic::Sar, Expr::Const(_, n)) if *n <= w.into() => bit(&a, *n as u8 - 1),
            (Mnemonic::Shl | Mnemonic::Sal, _) => bit(&shl(&zx(w + 1, &a), &past), w),
            (Mnemonic::Shr, _) => bit(&shr(&tail, &past), 0),
            _ => bit(&sar(&tail, &past), 0),
        };
        // The bit shifted out last is not defined once the operand is shifted out whole.
        if m != Mnemonic::Sar && w < 32 {
            let u = self.any(1);
            cf = ite(&ult(&k, &c(8, w.into())), &cf, &u);
        }
        let cf = self.t(cf);
        let of = match m {
            Mnemonic::Shl | Mnemonic::Sal => xor(&bit(&r, w - 1), &cf),
            Mnemonic::Shr => bit(&a, w - 1),
            _ => c(1, 0),
        };
        if let Expr::Const(_, v) = k {
            self.flag(Flag::Cf, cf);
            if v == 1 {
                self.flag(Flag::Of, of)
            } else {
                self.undefined(&[Flag::Of])
            }
            self.af_undefined();
            self.szp(&r, w);
        } else {
            let zero = self.t(eq(&k, &c(8, 0)));
            let u = self.any(1);
            self.unless_zero(Flag::Cf, &zero, cf);
            self.unless_zero(Flag::Of, &zero, ite(&eq(&k, &c(8, 1)), &of, &u));
            if self.ctx.af {
                let u = self.any(1);
                self.set(AF, ite(&zero, &Expr::Loc(AF), &u));
            }
            self.unless_zero(Flag::Zf, &zero, eq(&r, &c(w, 0)));
            self.unless_zero(Flag::Sf, &zero, bit(&r, w - 1));
            self.unless_zero(Flag::Pf, &zero, even(&r));
        }
        self.write(0, &r)
    }

    fn rotate(&mut self) -> Res<()> {
        let w = self.width(0)?;
        let m = self.i.mnemonic();
        let k = self.count(1, w)?;
        let a = self.read(0, w)?;
        if let Expr::Const(_, 0) = k {
            return if self.is_mem(0) { Ok(()) } else { self.write(0, &a) };
        }
        let through = matches!(m, Mnemonic::Rcl | Mnemonic::Rcr);
        let left = matches!(m, Mnemonic::Rol | Mnemonic::Rcl);
        // What turns: the operand, or the operand with the carry above it.
        let (x, n) = if through { (cat(&flag(Flag::Cf), &a), w + 1) } else { (a, w) };
        let x = self.t(x);
        let turns = |v: u128| v % u128::from(n);
        let (go, back) = match &k {
            Expr::Const(_, v) => (c(n, turns(*v)), c(n, u128::from(n) - turns(*v))),
            _ => {
                let v = if n < 32 { bin(BinOp::URem, &k, &c(8, n.into())) } else { k.clone() };
                let v = self.t(v);
                (zx(n, &v), zx(n, &sub(&c(8, n.into()), &v)))
            }
        };
        let y = if left { or(&shl(&x, &go), &shr(&x, &back)) } else { or(&shr(&x, &go), &shl(&x, &back)) };
        let y = self.t(y);
        let r = ext(w - 1, 0, &y);
        let cf = match (through, left) {
            (true, _) => bit(&y, w),
            (false, true) => bit(&r, 0),
            (false, false) => bit(&r, w - 1),
        };
        let of = if left { xor(&bit(&r, w - 1), &cf) } else { xor(&bit(&r, w - 1), &bit(&r, w - 2)) };
        if let Expr::Const(_, v) = k {
            if v == 1 {
                self.flag(Flag::Of, of)
            } else {
                self.undefined(&[Flag::Of])
            }
            self.flag(Flag::Cf, cf);
        } else {
            let zero = self.t(eq(&k, &c(8, 0)));
            let u = self.any(1);
            self.unless_zero(Flag::Of, &zero, ite(&eq(&k, &c(8, 1)), &of, &u));
            self.unless_zero(Flag::Cf, &zero, cf);
        }
        self.write(0, &r)
    }

    /// `shld` and `shrd`.
    fn double_shift(&mut self) -> Res<()> {
        let w = self.width(0)?;
        let left = self.i.mnemonic() == Mnemonic::Shld;
        let k = self.count(2, w)?;
        let a = self.read(0, w)?;
        if let Expr::Const(_, 0) = k {
            return if self.is_mem(0) { Ok(()) } else { self.write(0, &a) };
        }
        let b = self.read(1, w)?;
        let n = zx(2 * w, &k);
        let mut r =
            if left { ext(2 * w - 1, w, &shl(&cat(&a, &b), &n)) } else { ext(w - 1, 0, &shr(&cat(&b, &a), &n)) };
        let past = zx(w + 1, &k);
        let mut cf = if left { bit(&shl(&zx(w + 1, &a), &past), w) } else { bit(&shr(&cat(&a, &c(1, 0)), &past), 0) };
        let zero = eq(&k, &c(8, 0));
        // More than the operand is wide: nothing is defined.
        let over = ult(&c(8, w.into()), &k);
        let wild = w == 16;
        if wild {
            let (u, v) = (self.any(w), self.any(1));
            r = ite(&over, &u, &r);
            cf = ite(&over, &v, &cf);
        }
        let r = self.t(r);
        let of = xor(&bit(&r, w - 1), &bit(&a, w - 1));
        let u = self.any(1);
        self.unless_zero(Flag::Cf, &zero, cf);
        self.unless_zero(Flag::Of, &zero, ite(&eq(&k, &c(8, 1)), &of, &u));
        if self.ctx.af {
            let u = self.any(1);
            self.set(AF, ite(&zero, &Expr::Loc(AF), &u));
        }
        let (mut zf, mut sf, mut pf) = (eq(&r, &c(w, 0)), bit(&r, w - 1), even(&r));
        if wild {
            for f in [&mut zf, &mut sf, &mut pf] {
                let u = self.any(1);
                *f = ite(&over, &u, f);
            }
        }
        self.unless_zero(Flag::Zf, &zero, zf);
        self.unless_zero(Flag::Sf, &zero, sf);
        self.unless_zero(Flag::Pf, &zero, pf);
        self.write(0, &r)
    }

    /// The number of ones.
    fn ones(&mut self, x: &Expr, w: Width) -> Expr {
        let rep = |b: u8| c(w, u128::from_le_bytes([b; 16]));
        let by = |n: u8| c(w, n.into());
        let x = self.t(sub(x, &and(&shr(x, &by(1)), &rep(0x55))));
        let x = self.t(add(&and(&x, &rep(0x33)), &and(&shr(&x, &by(2)), &rep(0x33))));
        let mut x = self.t(and(&add(&x, &shr(&x, &by(4))), &rep(0x0f)));
        let mut n = 8;
        while n < w {
            x = self.t(add(&x, &shr(&x, &by(n))));
            n *= 2;
        }
        and(&x, &c(w, 0x7f))
    }

    /// Zeros below the lowest one; the width if there is none.
    fn trailing(&mut self, x: &Expr, w: Width) -> Expr {
        let below = self.t(and(&not(x), &sub(x, &c(w, 1))));
        self.ones(&below, w)
    }

    /// Zeros above the highest one; the width if there is none.
    fn leading(&mut self, x: &Expr, w: Width) -> Expr {
        let mut x = x.clone();
        let mut n = 1;
        while n < w {
            x = self.t(or(&x, &shr(&x, &c(w, n.into()))));
            n *= 2;
        }
        let above = self.t(not(&x));
        self.ones(&above, w)
    }

    fn bits(&mut self) -> Res<()> {
        let w = self.width(0)?;
        let a = self.read(1, w)?;
        let a = self.t(a);
        let empty = eq(&a, &c(w, 0));
        use Flag::*;
        match self.i.mnemonic() {
            Mnemonic::Popcnt => {
                let r = self.ones(&a, w);
                for f in [Cf, Of, Sf, Pf] {
                    self.flag(f, c(1, 0));
                }
                self.af(|| c(1, 0));
                self.flag(Zf, empty);
                self.write(0, &r)
            }
            m @ (Mnemonic::Bsf | Mnemonic::Bsr) => {
                let r = if m == Mnemonic::Bsf {
                    self.trailing(&a, w)
                } else {
                    let n = self.leading(&a, w);
                    sub(&c(w, u128::from(w) - 1), &n)
                };
                let r = self.t(r);
                self.undefined(&[Cf, Of, Sf, Pf]);
                self.af_undefined();
                self.flag(Zf, empty.clone());
                // Without a one the whole register is undefined, also the half that a 32-bit result clears.
                let n = gpr(self.i.op_register(0)).ok_or("a result to memory")?.0;
                self.write(0, &r)?;
                let keep = if w == 16 { 16 } else { 64 };
                let u = self.any(keep);
                let v = ite(&empty, &u, &ext(keep - 1, 0, &reg(n)));
                self.set(Loc::Reg(n), if w == 16 { cat(&ext(63, 16, &reg(n)), &v) } else { v });
                Ok(())
            }
            m => {
                let r = if m == Mnemonic::Tzcnt { self.trailing(&a, w) } else { self.leading(&a, w) };
                let r = self.t(r);
                self.flag(Cf, empty);
                self.flag(Zf, eq(&r, &c(w, 0)));
                self.undefined(&[Of, Sf, Pf]);
                self.af_undefined();
                self.write(0, &r)
            }
        }
    }

    /// `bt`, `bts`, `btr`, `btc`.
    fn bit_test(&mut self) -> Res<()> {
        let w = self.width(0)?;
        let mut place = None;
        let index = self.read(1, w)?;
        let n = self.t(and(&index, &c(w, u128::from(w) - 1)));
        let a = if self.is_mem(0) {
            let mut addr = self.addr(true)?;
            // An index in a register reaches past the operand, in both directions.
            if self.i.op_kind(1) == OpKind::Register {
                let (step, log) = (w / 8, w.trailing_zeros());
                let far = mul(&sx(64, &sar(&index, &c(w, log.into()))), &c(64, step.into()));
                addr = self.t(add(&addr, &far));
            }
            place = Some(addr.clone());
            self.t(Expr::load(w / 8, addr))
        } else {
            self.read(0, w)?
        };
        let one = shl(&c(w, 1), &n);
        let r = match self.i.mnemonic() {
            Mnemonic::Bts => Some(or(&a, &one)),
            Mnemonic::Btr => Some(and(&a, &not(&one))),
            Mnemonic::Btc => Some(xor(&a, &one)),
            _ => None,
        };
        let r = r.map(|r| self.t(r));
        self.flag(Flag::Cf, bit(&shr(&a, &n), 0));
        self.undefined(&[Flag::Of, Flag::Sf, Flag::Pf]);
        self.af_undefined();
        match (r, place) {
            (Some(value), Some(addr)) => self.stmts.push(Stmt::Store { bytes: w / 8, addr, value }),
            (Some(r), None) => self.write(0, &r)?,
            _ => {}
        }
        Ok(())
    }

    /// The registers that hold a double-width value: the upper and the lower half.
    fn pair(&self, w: Width) -> (Expr, Expr) {
        if w == 8 {
            (ext(15, 8, &reg(0)), ext(7, 0, &reg(0)))
        } else {
            (ext(w - 1, 0, &reg(2)), ext(w - 1, 0, &reg(0)))
        }
    }

    fn write_pair(&mut self, w: Width, hi: &Expr, lo: &Expr) -> Res<()> {
        let (h, l) = match w {
            8 => return self.write_reg(Register::AX, &cat(hi, lo)),
            16 => (Register::DX, Register::AX),
            32 => (Register::EDX, Register::EAX),
            _ => (Register::RDX, Register::RAX),
        };
        self.write_reg(l, lo)?;
        self.write_reg(h, hi)
    }

    fn multiply(&mut self) -> Res<()> {
        let signed = self.i.mnemonic() == Mnemonic::Imul;
        let w = self.width(0)?;
        let one = self.i.op_count() == 1;
        let wide = |a: &Expr| if signed { sx(2 * w, a) } else { zx(2 * w, a) };
        let (a, b) = match self.i.op_count() {
            1 => (self.pair(w).1, self.read(0, w)?),
            2 => (self.read(0, w)?, self.read(1, w)?),
            _ => (self.read(1, w)?, self.read(2, w)?),
        };
        let p = self.t(mul(&wide(&a), &wide(&b)));
        let (hi, lo) = (ext(2 * w - 1, w, &p), ext(w - 1, 0, &p));
        let lost = self.t(if signed { ne(&p, &sx(2 * w, &lo)) } else { ne(&hi, &c(w, 0)) });
        self.flag(Flag::Cf, lost.clone());
        self.flag(Flag::Of, lost);
        self.undefined(&[Flag::Sf, Flag::Zf, Flag::Pf]);
        self.af_undefined();
        if one { self.write_pair(w, &hi, &lo) } else { self.write(0, &lo) }
    }

    fn divide(&mut self) -> Res<()> {
        let signed = self.i.mnemonic() == Mnemonic::Idiv;
        let w = self.width(0)?;
        let d = self.read(0, w)?;
        let (hi, lo) = self.pair(w);
        let n = self.t(cat(&hi, &lo));
        let d = self.t(if signed { sx(2 * w, &d) } else { zx(2 * w, &d) });
        let (div, rem) = if signed { (BinOp::SDiv, BinOp::SRem) } else { (BinOp::UDiv, BinOp::URem) };
        let q = self.t(bin(div, &n, &d));
        let low = ext(w - 1, 0, &q);
        let fits = eq(&q, &if signed { sx(2 * w, &low) } else { zx(2 * w, &low) });
        let ok = and(&ne(&d, &c(2 * w, 0)), &fits);
        let here = self.parts.len();
        self.end(End::If(ok, To::Part(here + 1), To::Part(here + 2)));
        let r = self.t(bin(rem, &n, &d));
        let r = ext(w - 1, 0, &r);
        self.write_pair(w, &r, &low)?;
        self.undefined(&[Flag::Cf, Flag::Of, Flag::Sf, Flag::Zf, Flag::Pf]);
        self.af_undefined();
        self.end(End::Goto(To::At(self.i.next_ip())));
        self.end(End::Trap(0));
        Ok(())
    }

    // ----- strings -----

    fn string(&mut self) -> Res<()> {
        use Mnemonic::*;
        let i = self.i;
        let m = i.mnemonic();
        let (from, to) = match m {
            Movsb | Movsw | Movsd | Movsq | Cmpsb | Cmpsw | Cmpsd | Cmpsq => (true, true),
            Lodsb | Lodsw | Lodsd | Lodsq => (true, false),
            _ => (false, true),
        };
        let bytes = i.memory_size().size() as u8;
        let w = bytes * 8;
        for n in 0..i.op_count() {
            if matches!(
                i.op_kind(n),
                OpKind::MemorySegSI
                    | OpKind::MemorySegESI
                    | OpKind::MemoryESDI
                    | OpKind::MemoryESEDI
                    | OpKind::MemorySegDI
                    | OpKind::MemorySegEDI
            ) {
                return Err("a string instruction with 32-bit addresses".into());
            }
        }
        let down = self.ctx.df.ok_or("the direction flag is not known here")?;
        let compares = matches!(m, Cmpsb | Cmpsw | Cmpsd | Cmpsq | Scasb | Scasw | Scasd | Scasq);
        let (rep, repne) = (i.has_rep_prefix(), i.has_repne_prefix());
        if repne && !compares {
            return Err("repne before a string instruction that does not compare".into());
        }
        let loops = rep || repne;
        let (si, di, cx) = (6u8, 7u8, 1u8);
        let next = To::At(i.next_ip());
        if loops {
            // The head of the loop has to be a block of its own: what comes before is not repeated.
            self.end(End::Goto(To::Part(1)));
            self.end(End::If(eq(&reg(cx), &c(64, 0)), next, To::Part(2)));
        }
        let source = self.segment(reg(si), true)?;
        let acc = match bytes {
            1 => Register::AL,
            2 => Register::AX,
            4 => Register::EAX,
            _ => Register::RAX,
        };
        match m {
            Movsb | Movsw | Movsd | Movsq => {
                let v = self.t(Expr::load(bytes, source));
                self.stmts.push(Stmt::Store { bytes, addr: reg(di), value: v });
            }
            Stosb | Stosw | Stosd | Stosq => {
                let value = self.read_reg(acc)?;
                self.stmts.push(Stmt::Store { bytes, addr: reg(di), value });
            }
            Lodsb | Lodsw | Lodsd | Lodsq => {
                let v = self.t(Expr::load(bytes, source));
                self.write_reg(acc, &v)?;
            }
            _ => {
                let a = if from { self.t(Expr::load(bytes, source)) } else { self.read_reg(acc)? };
                let b = self.t(Expr::load(bytes, reg(di)));
                self.difference(&a, &b, None, w);
            }
        }
        for (r, moves) in [(si, from), (di, to)] {
            if moves {
                let n = c(64, bytes.into());
                self.set(Loc::Reg(r), if down { sub(&reg(r), &n) } else { add(&reg(r), &n) });
            }
        }
        if loops {
            self.set(Loc::Reg(cx), sub(&reg(cx), &c(64, 1)));
            self.end(if !compares {
                End::Goto(To::Part(1))
            } else if rep {
                End::If(flag(Flag::Zf), To::Part(1), next)
            } else {
                End::If(flag(Flag::Zf), next, To::Part(1))
            });
        }
        Ok(())
    }

    // ----- vectors -----

    /// An xmm register or 16 bytes of memory.
    fn vector(&mut self, n: u32) -> Res<Expr> {
        let v = self.read(n, 128)?;
        if v.width() == Ok(128) { Ok(v) } else { Err("a vector operand that is not 128 bits wide".into()) }
    }

    /// Lane by lane.
    fn each(&mut self, w: Width, f: impl Fn(&Expr, &Expr) -> Expr) -> Res<()> {
        let (a, b) = (self.vector(0)?, self.vector(1)?);
        let r: Vec<Expr> = lanes(&a, w).iter().zip(&lanes(&b, w)).map(|(a, b)| f(a, b)).collect();
        self.write(0, &join(&r))
    }

    fn whole(&mut self, f: impl Fn(&Expr, &Expr) -> Expr) -> Res<()> {
        let (a, b) = (self.vector(0)?, self.vector(1)?);
        self.write(0, &f(&a, &b))
    }

    fn vector_shift(&mut self, w: Width, op: BinOp) -> Res<()> {
        let a = self.vector(0)?;
        let by = if self.i.op_kind(1) == OpKind::Immediate8 {
            c(w, u128::from(self.i.immediate8()).min(w.into()))
        } else {
            let b = self.vector(1)?;
            let n = ext(63, 0, &b);
            // Shifting by the width or more is the same as shifting by the width.
            self.t(ite(&ult(&n, &c(64, w.into())), &ext(w - 1, 0, &n), &c(w, w.into())))
        };
        let r: Vec<Expr> = lanes(&a, w).iter().map(|a| bin(op, a, &by)).collect();
        self.write(0, &join(&r))
    }

    /// `punpck`: the lanes of the lower or upper halves by turns.
    fn unpack(&mut self, w: Width, high: bool) -> Res<()> {
        let (a, b) = (self.vector(0)?, self.vector(1)?);
        let (a, b) = (lanes(&a, w), lanes(&b, w));
        let half = a.len() / 2;
        let from = if high { half } else { 0 };
        let r: Vec<Expr> = (from..from + half).flat_map(|k| [a[k].clone(), b[k].clone()]).collect();
        self.write(0, &join(&r))
    }

    /// `pack`: to half the width, with limits.
    fn pack(&mut self, w: Width, signed: bool) -> Res<()> {
        let (a, b) = (self.vector(0)?, self.vector(1)?);
        let h = w / 2;
        let (low, high) = if signed {
            (c(w, (1u128 << (h - 1)).wrapping_neg()), c(w, (1 << (h - 1)) - 1))
        } else {
            (c(w, 0), c(w, (1 << h) - 1))
        };
        let clamp = |v: &Expr| {
            let v = ite(&cmp(CmpOp::Slt, v, &low), &low, &ite(&cmp(CmpOp::Slt, &high, v), &high, v));
            ext(h - 1, 0, &v)
        };
        let r: Vec<Expr> = lanes(&a, w).iter().chain(&lanes(&b, w)).map(clamp).collect();
        self.write(0, &join(&r))
    }

    /// Takes each lane of the result from a lane of the operand, two bits of the immediate for each.
    fn shuffle(&mut self, a: &Expr, w: Width) -> Vec<Expr> {
        let imm = self.i.immediate8();
        let l = lanes(a, w);
        (0..4).map(|k| l[usize::from(imm >> (2 * k) & 3)].clone()).collect()
    }

    /// Reads the lower bits of an operand that may be an xmm register or memory of just that size.
    fn low(&mut self, n: u32, w: Width) -> Res<Expr> {
        let v = self.read(n, w)?;
        if v.width()? < w {
            return Err("an operand that is too narrow".into());
        }
        Ok(ext(w - 1, 0, &v))
    }

    fn sse(&mut self) -> Res<bool> {
        use Mnemonic::*;
        let i = self.i;
        let x = |n: u32| i.op_kind(n) == OpKind::Register && i.op_register(n).is_xmm();
        let sat = |w: Width, signed: bool, op: BinOp| {
            move |a: &Expr, b: &Expr| {
                let n = w + 2;
                let e = |v: &Expr| if signed { sx(n, v) } else { zx(n, v) };
                let r = bin(op, &e(a), &e(b));
                let (low, high) = if signed {
                    (c(n, (1u128 << (w - 1)).wrapping_neg()), c(n, (1 << (w - 1)) - 1))
                } else {
                    (c(n, 0), c(n, (1 << w) - 1))
                };
                let r = ite(&cmp(CmpOp::Slt, &r, &low), &low, &ite(&cmp(CmpOp::Slt, &high, &r), &high, &r));
                ext(w - 1, 0, &r)
            }
        };
        let pick = |op: CmpOp, greater: bool| {
            move |a: &Expr, b: &Expr| if greater { ite(&cmp(op, a, b), b, a) } else { ite(&cmp(op, a, b), a, b) }
        };
        let mask_of = |w: Width, op: CmpOp, swap: bool| {
            move |a: &Expr, b: &Expr| {
                let q = if swap { cmp(op, b, a) } else { cmp(op, a, b) };
                ite(&q, &all(w), &c(w, 0))
            }
        };
        match i.mnemonic() {
            Movaps | Movups | Movapd | Movupd | Movdqa | Movdqu | Lddqu | Movntdq | Movntps | Movntpd | Movntdqa => {
                let v = self.vector(1)?;
                self.write(0, &v)?;
            }
            Movd | Movq => {
                // Between general registers, memory and the lower part of a vector.
                let w = if x(0) { self.width(1)? } else { self.width(0)? }.min(64);
                let v = self.low(1, w)?;
                self.write(0, &if x(0) { zx(128, &v) } else { v })?;
            }
            m @ (Movss | Movsd) => {
                let w = if m == Movss { 32 } else { 64 };
                let v = self.low(1, w)?;
                if !x(0) {
                    self.write(0, &v)?;
                } else if x(1) {
                    let a = self.vector(0)?;
                    self.write(0, &cat(&ext(127, w, &a), &v))?;
                } else {
                    self.write(0, &zx(128, &v))?;
                }
            }
            m @ (Movlps | Movlpd | Movhps | Movhpd | Movlhps | Movhlps) => {
                if !x(0) {
                    let v = self.vector(1)?;
                    let high = matches!(m, Movhps | Movhpd);
                    self.write(0, &if high { ext(127, 64, &v) } else { ext(63, 0, &v) })?;
                } else {
                    let a = self.vector(0)?;
                    let v = self.read(1, 64)?;
                    let v = if m == Movhlps { ext(127, 64, &v) } else { ext(63, 0, &v) };
                    let low = matches!(m, Movlps | Movlpd | Movhlps);
                    self.write(0, &if low { cat(&ext(127, 64, &a), &v) } else { cat(&v, &ext(63, 0, &a)) })?;
                }
            }
            Movddup => {
                let v = self.low(1, 64)?;
                self.write(0, &cat(&v, &v))?;
            }
            m @ (Movshdup | Movsldup) => {
                let v = lanes(&self.vector(1)?, 32);
                let k = usize::from(m == Movshdup);
                self.write(0, &join(&[v[k].clone(), v[k].clone(), v[k + 2].clone(), v[k + 2].clone()]))?;
            }
            Pand | Andps | Andpd => self.whole(and)?,
            Por | Orps | Orpd => self.whole(or)?,
            Pxor | Xorps | Xorpd => self.whole(xor)?,
            Pandn | Andnps | Andnpd => self.whole(|a, b| and(&not(a), b))?,
            Paddb => self.each(8, add)?,
            Paddw => self.each(16, add)?,
            Paddd => self.each(32, add)?,
            Paddq => self.each(64, add)?,
            Psubb => self.each(8, sub)?,
            Psubw => self.each(16, sub)?,
            Psubd => self.each(32, sub)?,
            Psubq => self.each(64, sub)?,
            Paddusb => self.each(8, sat(8, false, BinOp::Add))?,
            Paddusw => self.each(16, sat(16, false, BinOp::Add))?,
            Paddsb => self.each(8, sat(8, true, BinOp::Add))?,
            Paddsw => self.each(16, sat(16, true, BinOp::Add))?,
            Psubusb => self.each(8, sat(8, false, BinOp::Sub))?,
            Psubusw => self.each(16, sat(16, false, BinOp::Sub))?,
            Psubsb => self.each(8, sat(8, true, BinOp::Sub))?,
            Psubsw => self.each(16, sat(16, true, BinOp::Sub))?,
            Pmullw => self.each(16, mul)?,
            Pmulld => self.each(32, mul)?,
            Pmulhw => self.each(16, |a, b| ext(31, 16, &mul(&sx(32, a), &sx(32, b))))?,
            Pmulhuw => self.each(16, |a, b| ext(31, 16, &mul(&zx(32, a), &zx(32, b))))?,
            Pmuludq => self.each(64, |a, b| mul(&zx(64, &ext(31, 0, a)), &zx(64, &ext(31, 0, b))))?,
            Pmuldq => self.each(64, |a, b| mul(&sx(64, &ext(31, 0, a)), &sx(64, &ext(31, 0, b))))?,
            Pmaddwd => self.each(32, |a, b| {
                let p = |hi, lo| mul(&sx(32, &ext(hi, lo, a)), &sx(32, &ext(hi, lo, b)));
                add(&p(15, 0), &p(31, 16))
            })?,
            Pavgb => self.each(8, |a, b| ext(8, 1, &add(&add(&zx(9, a), &zx(9, b)), &c(9, 1))))?,
            Pavgw => self.each(16, |a, b| ext(16, 1, &add(&add(&zx(17, a), &zx(17, b)), &c(17, 1))))?,
            Psadbw => self.each(64, |a, b| {
                let gap = |k: u8| {
                    let (a, b) = (ext(8 * k + 7, 8 * k, a), ext(8 * k + 7, 8 * k, b));
                    zx(64, &ite(&ult(&a, &b), &sub(&b, &a), &sub(&a, &b)))
                };
                (1..8).fold(gap(0), |s, k| add(&s, &gap(k)))
            })?,
            Pminub => self.each(8, pick(CmpOp::Ult, false))?,
            Pminuw => self.each(16, pick(CmpOp::Ult, false))?,
            Pminud => self.each(32, pick(CmpOp::Ult, false))?,
            Pminsb => self.each(8, pick(CmpOp::Slt, false))?,
            Pminsw => self.each(16, pick(CmpOp::Slt, false))?,
            Pminsd => self.each(32, pick(CmpOp::Slt, false))?,
            Pmaxub => self.each(8, pick(CmpOp::Ult, true))?,
            Pmaxuw => self.each(16, pick(CmpOp::Ult, true))?,
            Pmaxud => self.each(32, pick(CmpOp::Ult, true))?,
            Pmaxsb => self.each(8, pick(CmpOp::Slt, true))?,
            Pmaxsw => self.each(16, pick(CmpOp::Slt, true))?,
            Pmaxsd => self.each(32, pick(CmpOp::Slt, true))?,
            Pabsb | Pabsw | Pabsd => {
                let w = match i.mnemonic() {
                    Pabsb => 8,
                    Pabsw => 16,
                    _ => 32,
                };
                let v = self.vector(1)?;
                let r: Vec<Expr> = lanes(&v, w).iter().map(|a| ite(&bit(a, w - 1), &neg(a), a)).collect();
                self.write(0, &join(&r))?;
            }
            Pcmpeqb => self.each(8, mask_of(8, CmpOp::Eq, false))?,
            Pcmpeqw => self.each(16, mask_of(16, CmpOp::Eq, false))?,
            Pcmpeqd => self.each(32, mask_of(32, CmpOp::Eq, false))?,
            Pcmpeqq => self.each(64, mask_of(64, CmpOp::Eq, false))?,
            Pcmpgtb => self.each(8, mask_of(8, CmpOp::Slt, true))?,
            Pcmpgtw => self.each(16, mask_of(16, CmpOp::Slt, true))?,
            Pcmpgtd => self.each(32, mask_of(32, CmpOp::Slt, true))?,
            Pcmpgtq => self.each(64, mask_of(64, CmpOp::Slt, true))?,
            Psllw => self.vector_shift(16, BinOp::Shl)?,
            Pslld => self.vector_shift(32, BinOp::Shl)?,
            Psllq => self.vector_shift(64, BinOp::Shl)?,
            Psrlw => self.vector_shift(16, BinOp::LShr)?,
            Psrld => self.vector_shift(32, BinOp::LShr)?,
            Psrlq => self.vector_shift(64, BinOp::LShr)?,
            Psraw => self.vector_shift(16, BinOp::AShr)?,
            Psrad => self.vector_shift(32, BinOp::AShr)?,
            m @ (Pslldq | Psrldq) => {
                let a = self.vector(0)?;
                let by = c(128, u128::from(i.immediate8()).min(16) * 8);
                self.write(0, &if m == Pslldq { shl(&a, &by) } else { shr(&a, &by) })?;
            }
            Punpcklbw => self.unpack(8, false)?,
            Punpcklwd => self.unpack(16, false)?,
            Punpckldq | Unpcklps => self.unpack(32, false)?,
            Punpcklqdq | Unpcklpd => self.unpack(64, false)?,
            Punpckhbw => self.unpack(8, true)?,
            Punpckhwd => self.unpack(16, true)?,
            Punpckhdq | Unpckhps => self.unpack(32, true)?,
            Punpckhqdq | Unpckhpd => self.unpack(64, true)?,
            Packsswb => self.pack(16, true)?,
            Packssdw => self.pack(32, true)?,
            Packuswb => self.pack(16, false)?,
            Packusdw => self.pack(32, false)?,
            Pshufd => {
                let a = self.vector(1)?;
                let r = self.shuffle(&a, 32);
                self.write(0, &join(&r))?;
            }
            m @ (Pshuflw | Pshufhw) => {
                let a = self.vector(1)?;
                let (lo, hi) = (ext(63, 0, &a), ext(127, 64, &a));
                let r = if m == Pshuflw {
                    let r = self.shuffle(&a, 16);
                    cat(&hi, &join(&r))
                } else {
                    let l = lanes(&a, 16);
                    let r: Vec<Expr> =
                        (0..4).map(|k| l[4 + usize::from(i.immediate8() >> (2 * k) & 3)].clone()).collect();
                    cat(&join(&r), &lo)
                };
                self.write(0, &r)?;
            }
            Shufps => {
                let (a, b) = (self.vector(0)?, self.vector(1)?);
                let (p, q) = (self.shuffle(&a, 32), self.shuffle(&b, 32));
                self.write(0, &join(&[p[0].clone(), p[1].clone(), q[2].clone(), q[3].clone()]))?;
            }
            Shufpd => {
                let (a, b) = (lanes(&self.vector(0)?, 64), lanes(&self.vector(1)?, 64));
                let k = i.immediate8();
                self.write(0, &join(&[a[usize::from(k & 1)].clone(), b[usize::from(k >> 1 & 1)].clone()]))?;
            }
            Pshufb => {
                let (a, b) = (self.vector(0)?, self.vector(1)?);
                let r: Vec<Expr> = lanes(&b, 8)
                    .iter()
                    .map(|s| {
                        let by = zx(128, &cat(&ext(3, 0, s), &c(3, 0)));
                        ite(&bit(s, 7), &c(8, 0), &ext(7, 0, &shr(&a, &by)))
                    })
                    .collect();
                self.write(0, &join(&r))?;
            }
            Palignr => {
                let (a, b) = (self.vector(0)?, self.vector(1)?);
                let l: Vec<Expr> = lanes(&b, 8).into_iter().chain(lanes(&a, 8)).collect();
                let from = usize::from(i.immediate8());
                let r: Vec<Expr> = (from..from + 16).map(|k| l.get(k).cloned().unwrap_or(c(8, 0))).collect();
                self.write(0, &join(&r))?;
            }
            m @ (Pblendw | Blendps | Blendpd) => {
                let w = match m {
                    Pblendw => 16,
                    Blendps => 32,
                    _ => 64,
                };
                let (a, b) = (lanes(&self.vector(0)?, w), lanes(&self.vector(1)?, w));
                let k = i.immediate8();
                let r: Vec<Expr> = (0..a.len()).map(|n| if k >> n & 1 == 1 { &b } else { &a }[n].clone()).collect();
                self.write(0, &join(&r))?;
            }
            m @ (Pblendvb | Blendvps | Blendvpd) => {
                let w = match m {
                    Pblendvb => 8,
                    Blendvps => 32,
                    _ => 64,
                };
                let (a, b) = (lanes(&self.vector(0)?, w), lanes(&self.vector(1)?, w));
                let q = lanes(&Expr::Loc(Loc::Xmm(0)), w);
                let r: Vec<Expr> = (0..a.len()).map(|n| ite(&bit(&q[n], w - 1), &b[n], &a[n])).collect();
                self.write(0, &join(&r))?;
            }
            m @ (Pmovzxbw | Pmovzxbd | Pmovzxbq | Pmovzxwd | Pmovzxwq | Pmovzxdq | Pmovsxbw | Pmovsxbd | Pmovsxbq
            | Pmovsxwd | Pmovsxwq | Pmovsxdq) => {
                let (from, to): (Width, Width) = match m {
                    Pmovzxbw | Pmovsxbw => (8, 16),
                    Pmovzxbd | Pmovsxbd => (8, 32),
                    Pmovzxbq | Pmovsxbq => (8, 64),
                    Pmovzxwd | Pmovsxwd => (16, 32),
                    Pmovzxwq | Pmovsxwq => (16, 64),
                    _ => (32, 64),
                };
                let signed = matches!(m, Pmovsxbw | Pmovsxbd | Pmovsxbq | Pmovsxwd | Pmovsxwq | Pmovsxdq);
                let n = 128 / to;
                let v = self.low(1, n * from)?;
                let r: Vec<Expr> = (0..n)
                    .map(|k| ext(k * from + from - 1, k * from, &v))
                    .map(|v| if signed { sx(to, &v) } else { zx(to, &v) })
                    .collect();
                self.write(0, &join(&r))?;
            }
            m @ (Pmovmskb | Movmskps | Movmskpd) => {
                let w = match m {
                    Pmovmskb => 8,
                    Movmskps => 32,
                    _ => 64,
                };
                let v = self.vector(1)?;
                let bits: Vec<Expr> = lanes(&v, w).iter().map(|l| bit(l, w - 1)).collect();
                let to = self.width(0)?;
                self.write(0, &zx(to, &join(&bits)))?;
            }
            m @ (Pextrb | Pextrw | Pextrd | Pextrq) => {
                let w: Width = match m {
                    Pextrb => 8,
                    Pextrw => 16,
                    Pextrd => 32,
                    _ => 64,
                };
                let v = lanes(&self.vector(1)?, w);
                let l = &v[usize::from(i.immediate8()) % v.len()];
                let to = self.width(0)?;
                self.write(0, &zx(to, l))?;
            }
            m @ (Pinsrb | Pinsrw | Pinsrd | Pinsrq) => {
                let w: Width = match m {
                    Pinsrb => 8,
                    Pinsrw => 16,
                    Pinsrd => 32,
                    _ => 64,
                };
                let v = self.low(1, w)?;
                let mut l = lanes(&self.vector(0)?, w);
                let k = usize::from(i.immediate8()) % l.len();
                l[k] = v;
                self.write(0, &join(&l))?;
            }
            Ptest => {
                let (a, b) = (self.vector(0)?, self.vector(1)?);
                self.flag(Flag::Zf, eq(&and(&a, &b), &c(128, 0)));
                self.flag(Flag::Cf, eq(&and(&not(&a), &b), &c(128, 0)));
                for f in [Flag::Of, Flag::Sf, Flag::Pf] {
                    self.flag(f, c(1, 0));
                }
                self.af(|| c(1, 0));
            }
            _ => return Ok(false),
        }
        Ok(true)
    }

    // ----- everything -----

    fn go(&mut self) -> Res<()> {
        use Mnemonic::*;
        let i = self.i;
        let next = To::At(i.next_ip());
        let unknown = || format!("the instruction `{:?}` is not modelled", i.mnemonic()).to_lowercase();
        if i.is_string_instruction() {
            return match i.mnemonic() {
                Insb | Insw | Insd | Outsb | Outsw | Outsd => Err(unknown()),
                _ => self.string(),
            };
        }
        match i.mnemonic() {
            Mov => {
                let w = self.width(0)?;
                let v = self.read(1, w)?;
                self.write(0, &v)
            }
            Movzx | Movsx | Movsxd => {
                let w = self.width(0)?;
                if i.mnemonic() == Movsxd && w != 64 {
                    return Err("movsxd to less than 64 bits, on which implementations differ".into());
                }
                let v = self.read(1, w)?;
                let v = if i.mnemonic() == Movzx { zx(w, &v) } else { sx(w, &v) };
                self.write(0, &v)
            }
            Movbe | Bswap => {
                let w = self.width(0)?;
                let source = if i.mnemonic() == Bswap { 0 } else { 1 };
                if i.mnemonic() == Bswap && w == 16 {
                    let u = self.any(16);
                    return self.write(0, &u);
                }
                let v = self.read(source, w)?;
                let bytes: Vec<Expr> = (0..w / 8).rev().map(|k| ext(8 * k + 7, 8 * k, &v)).collect();
                self.write(0, &join(&bytes))
            }
            Lea => {
                let w = self.width(0)?;
                let a = self.addr(false)?;
                self.write(0, &ext(w - 1, 0, &a))
            }
            Xchg => {
                let w = self.width(0)?;
                let a = self.read(0, w)?;
                let a = self.t(a);
                let b = self.read(1, w)?;
                let b = if self.is_mem(0) || self.is_mem(1) { b } else { self.t(b) };
                self.write(0, &b)?;
                self.write(1, &a)
            }
            Add | Adc | Xadd => {
                let w = self.width(0)?;
                let (a, b) = (self.read(0, w)?, self.read(1, w)?);
                let carry = (i.mnemonic() == Adc).then(|| flag(Flag::Cf));
                if i.mnemonic() == Xadd {
                    let a = self.t(a);
                    let r = self.sum(&a, &b, carry, w);
                    if self.is_mem(0) {
                        // The address may use the second register.
                        self.write(0, &r)?;
                        return self.write(1, &a);
                    }
                    self.write(1, &a)?;
                    return self.write(0, &r);
                }
                let r = self.sum(&a, &b, carry, w);
                self.write(0, &r)
            }
            Adcx | Adox => {
                let w = self.width(0)?;
                let f = if i.mnemonic() == Adcx { Flag::Cf } else { Flag::Of };
                let (a, b) = (self.read(0, w)?, self.read(1, w)?);
                let n = w + 1;
                let s = self.t(add(&add(&zx(n, &a), &zx(n, &b)), &zx(n, &flag(f))));
                self.flag(f, bit(&s, w));
                self.write(0, &ext(w - 1, 0, &s))
            }
            Sub | Sbb | Cmp => {
                let w = self.width(0)?;
                let (a, b) = (self.read(0, w)?, self.read(1, w)?);
                let borrow = (i.mnemonic() == Sbb).then(|| flag(Flag::Cf));
                let r = self.difference(&a, &b, borrow, w);
                if i.mnemonic() == Cmp { Ok(()) } else { self.write(0, &r) }
            }
            And | Or | Xor | Test => {
                let w = self.width(0)?;
                let (a, b) = (self.read(0, w)?, self.read(1, w)?);
                let same = i.op0_kind() == OpKind::Register
                    && i.op1_kind() == OpKind::Register
                    && i.op0_register() == i.op1_register();
                let r = match i.mnemonic() {
                    Xor if same => c(w, 0),
                    _ if same => a,
                    Or => or(&a, &b),
                    Xor => xor(&a, &b),
                    _ => and(&a, &b),
                };
                let r = self.t(r);
                self.logic(&r, w);
                if i.mnemonic() == Test { Ok(()) } else { self.write(0, &r) }
            }
            Not => {
                let w = self.width(0)?;
                let a = self.read(0, w)?;
                self.write(0, &not(&a))
            }
            Neg => {
                let w = self.width(0)?;
                let a = self.read(0, w)?;
                let r = self.difference(&c(w, 0), &a, None, w);
                self.write(0, &r)
            }
            Inc | Dec => {
                let w = self.width(0)?;
                let a = self.read(0, w)?;
                let one = c(w, 1);
                let (r, edge) = if i.mnemonic() == Inc {
                    (add(&a, &one), 1u128 << (w - 1))
                } else {
                    (sub(&a, &one), (1u128 << (w - 1)) - 1)
                };
                let r = self.t(r);
                self.flag(Flag::Of, eq(&r, &c(w, edge)));
                self.af(|| bit(&xor(&a, &r), 4));
                self.szp(&r, w);
                self.write(0, &r)
            }
            Mul | Imul => self.multiply(),
            Div | Idiv => self.divide(),
            Shl | Sal | Shr | Sar => self.shift(),
            Rol | Ror | Rcl | Rcr => self.rotate(),
            Shld | Shrd => self.double_shift(),
            Popcnt | Bsf | Bsr | Tzcnt | Lzcnt => self.bits(),
            Bt | Bts | Btr | Btc => self.bit_test(),
            Cbw => self.widen(Register::AL, Register::AX),
            Cwde => self.widen(Register::AX, Register::EAX),
            Cdqe => self.widen(Register::EAX, Register::RAX),
            Cwd | Cdq | Cqo => {
                let (from, to) = match i.mnemonic() {
                    Cwd => (Register::AX, Register::DX),
                    Cdq => (Register::EAX, Register::EDX),
                    _ => (Register::RAX, Register::RDX),
                };
                let a = self.read_reg(from)?;
                let w = a.width()?;
                self.write_reg(to, &sar(&a, &c(w, u128::from(w) - 1)))
            }
            Cmpxchg => {
                let w = self.width(0)?;
                // The manuals leave open which upper halves a 32-bit one clears, and implementations differ.
                if w == 32 {
                    if !self.is_mem(0) {
                        return Err("a 32-bit cmpxchg of registers, on which implementations differ".into());
                    }
                    let cond = eq(&ext(63, 32, &reg(0)), &c(32, 0));
                    self.needs.push(Need {
                        cond,
                        what: "the upper half of rax may not be 0, on which implementations of cmpxchg differ",
                    });
                }
                let old = self.read(0, w)?;
                let old = self.t(old);
                let new = self.read(1, w)?;
                let acc = ext(w - 1, 0, &reg(0));
                let same = self.t(eq(&acc, &old));
                self.difference(&acc, &old, None, w);
                let v = self.t(ite(&same, &new, &old));
                // The accumulator is written only if the values differ: then a 32-bit one is extended.
                let to_acc = if w == 32 { zx(64, &old) } else { old.clone() };
                let keep = if w == 32 { reg(0) } else { acc };
                let to_acc = self.t(ite(&same, &keep, &to_acc));
                self.write(0, &v)?;
                let into_acc = !self.is_mem(0) && gpr(i.op0_register()).is_some_and(|r| r.0 == 0 && r.1 == 0);
                if into_acc {
                    // The destination is the accumulator: they are equal, and it has its new value.
                    return Ok(());
                }
                let r = match w {
                    8 => Register::AL,
                    16 => Register::AX,
                    _ => Register::RAX,
                };
                self.write_reg(r, &to_acc)
            }
            Cmpxchg8b | Cmpxchg16b => {
                let w: Width = if i.mnemonic() == Cmpxchg8b { 32 } else { 64 };
                let addr = self.addr(true)?;
                let addr = self.t(addr);
                let old = self.t(Expr::load(w / 4, addr.clone()));
                let half = |r: u8| ext(w - 1, 0, &reg(r));
                let same = self.t(eq(&cat(&half(2), &half(0)), &old));
                let value = ite(&same, &cat(&half(1), &half(3)), &old);
                self.stmts.push(Stmt::Store { bytes: w / 4, addr, value });
                self.flag(Flag::Zf, same.clone());
                for (r, v) in [(0u8, ext(w - 1, 0, &old)), (2, ext(2 * w - 1, w, &old))] {
                    self.set(Loc::Reg(r), ite(&same, &reg(r), &zx(64, &v)));
                }
                Ok(())
            }
            Andn => {
                let w = self.width(0)?;
                let (a, b) = (self.read(1, w)?, self.read(2, w)?);
                let r = self.t(and(&not(&a), &b));
                self.flag(Flag::Cf, c(1, 0));
                self.flag(Flag::Of, c(1, 0));
                self.bmi(&r, w, &[Flag::Pf])?;
                self.write(0, &r)
            }
            Blsi | Blsr | Blsmsk => {
                let w = self.width(0)?;
                let a = self.read(1, w)?;
                let less = sub(&a, &c(w, 1));
                let zero = eq(&a, &c(w, 0));
                let (r, cf) = match i.mnemonic() {
                    Blsi => (and(&neg(&a), &a), not(&zero)),
                    Blsr => (and(&less, &a), zero),
                    _ => (xor(&less, &a), zero),
                };
                let r = self.t(r);
                self.flag(Flag::Cf, cf);
                self.flag(Flag::Of, c(1, 0));
                self.bmi(&r, w, &[Flag::Pf])?;
                self.write(0, &r)
            }
            Bextr | Bzhi => {
                if i.op2_kind() != OpKind::Register {
                    return Err("the AMD form of bextr".into());
                }
                let w = self.width(0)?;
                let (a, k) = (self.read(1, w)?, self.read(2, w)?);
                let low = zx(w, &ext(7, 0, &k));
                let keep = |n: &Expr| not(&shl(&all(w), n));
                if i.mnemonic() == Bextr {
                    let n = zx(w, &ext(15, 8, &k));
                    let r = self.t(and(&shr(&a, &low), &keep(&n)));
                    self.flag(Flag::Cf, c(1, 0));
                    self.flag(Flag::Of, c(1, 0));
                    self.bmi(&r, w, &[Flag::Pf, Flag::Sf])?;
                    self.write(0, &r)
                } else {
                    let r = self.t(and(&a, &keep(&low)));
                    self.flag(Flag::Cf, ule(&c(w, w.into()), &low));
                    self.flag(Flag::Of, c(1, 0));
                    self.bmi(&r, w, &[Flag::Pf])?;
                    self.write(0, &r)
                }
            }
            Mulx => {
                let w = self.width(0)?;
                let a = self.read_reg(if w == 32 { Register::EDX } else { Register::RDX })?;
                let b = self.read(2, w)?;
                let p = self.t(mul(&zx(2 * w, &a), &zx(2 * w, &b)));
                self.write(1, &ext(w - 1, 0, &p))?;
                self.write(0, &ext(2 * w - 1, w, &p))
            }
            Rorx => {
                let w = self.width(0)?;
                let a = self.read(1, w)?;
                let n = u128::from(i.immediate8()) % u128::from(w);
                self.write(0, &or(&shr(&a, &c(w, n)), &shl(&a, &c(w, u128::from(w) - n))))
            }
            Sarx | Shlx | Shrx => {
                let w = self.width(0)?;
                let (a, k) = (self.read(1, w)?, self.read(2, w)?);
                let k = and(&k, &c(w, u128::from(w) - 1));
                let r = match i.mnemonic() {
                    Sarx => sar(&a, &k),
                    Shlx => shl(&a, &k),
                    _ => shr(&a, &k),
                };
                self.write(0, &r)
            }
            Pdep | Pext => {
                let w = self.width(0)?;
                let (a, m) = (self.read(1, w)?, self.read(2, w)?);
                let (mut r, mut k) = (c(w, 0), c(8, 0));
                for n in 0..w {
                    let on = bit(&m, n);
                    let at = zx(w, &k);
                    let v = if i.mnemonic() == Pext {
                        shl(&zx(w, &bit(&a, n)), &at)
                    } else {
                        shl(&zx(w, &bit(&shr(&a, &at), 0)), &c(w, n.into()))
                    };
                    r = self.t(ite(&on, &or(&r, &v), &r));
                    k = self.t(add(&k, &zx(8, &on)));
                }
                self.write(0, &r)
            }
            Push => {
                let w = match i.op0_kind() {
                    OpKind::Immediate16 | OpKind::Immediate8to16 => 16,
                    OpKind::Register | OpKind::Memory => self.width(0)?,
                    _ => 64,
                };
                if w != 64 && w != 16 {
                    return Err(unknown());
                }
                let v = self.read(0, w)?;
                self.push(&v);
                Ok(())
            }
            Pop => {
                let w = self.width(0)?;
                if w != 64 && w != 16 {
                    return Err(unknown());
                }
                // An address with rsp counts from the raised one.
                let v = self.pop(w / 8);
                self.write(0, &v)
            }
            Leave if i.op_count() == 0 && i.code() == iced_x86::Code::Leaveq => {
                self.set(Loc::Reg(RSP), reg(5));
                let v = self.pop(8);
                self.set(Loc::Reg(5), v);
                Ok(())
            }
            Enter if i.code() == iced_x86::Code::Enterq_imm16_imm8 && i.immediate8_2nd() == 0 => {
                self.push(&reg(5));
                self.set(Loc::Reg(5), reg(RSP));
                self.set(Loc::Reg(RSP), sub(&reg(RSP), &c(64, i.immediate16().into())));
                Ok(())
            }
            Clc => {
                self.flag(Flag::Cf, c(1, 0));
                Ok(())
            }
            Stc => {
                self.flag(Flag::Cf, c(1, 1));
                Ok(())
            }
            Cmc => {
                self.flag(Flag::Cf, not(&flag(Flag::Cf)));
                Ok(())
            }
            Cld | Std => {
                self.df = Some(i.mnemonic() == Std);
                Ok(())
            }
            Lahf => {
                self.reads_af = true;
                let v = self.status();
                self.write_reg(Register::AH, &v)
            }
            Sahf => {
                let v = self.read_reg(Register::AH)?;
                let v = self.t(v);
                self.take_status(&v);
                Ok(())
            }
            Pushfq => {
                self.reads_af = true;
                let df = self.ctx.df.ok_or("the direction flag is not known here")?;
                // Bits 8 to 11: trap, interrupt, direction, overflow.
                let upper = cat(&flag(Flag::Of), &c(3, if df { 0b110 } else { 0b010 }));
                let v = self.status();
                let v = self.t(cat(&c(52, 0), &cat(&upper, &v)));
                self.push(&v);
                Ok(())
            }
            Popfq => {
                let top = Expr::load(8, reg(RSP));
                let what = "popfq could change flags that rule the processor";
                self.needs.push(Need { cond: eq(&and(&top, &c(64, SYSTEM)), &c(64, 0)), what });
                let v = self.pop(8);
                self.take_status(&ext(7, 0, &v));
                self.flag(Flag::Of, bit(&v, 11));
                self.df = Some(false);
                Ok(())
            }
            Xlatb => {
                if i.op0_kind() != OpKind::Memory {
                    return Err(unknown());
                }
                let a = self.segment(add(&reg(3), &zx(64, &ext(7, 0, &reg(0)))), true)?;
                if i.memory_base() != Register::RBX {
                    return Err("xlatb with a 32-bit address".into());
                }
                let v = self.t(Expr::load(1, a));
                self.write_reg(Register::AL, &v)
            }
            Nop | Endbr64 | Endbr32 | Pause | Lfence | Mfence | Sfence | Prefetchnta | Prefetcht0 | Prefetcht1
            | Prefetcht2 | Prefetchw => Ok(()),
            Int3 => self.stop(3),
            Int1 => self.stop(1),
            Ud2 | Ud0 | Ud1 => self.stop(6),
            Hlt => self.stop(13),
            Int if i.immediate8() == 0x29 => self.stop(0x29),
            Loop | Loope | Loopne | Jrcxz | Jecxz => {
                if matches!(
                    i.code(),
                    iced_x86::Code::Loop_rel8_64_ECX
                        | iced_x86::Code::Loope_rel8_64_ECX
                        | iced_x86::Code::Loopne_rel8_64_ECX
                ) {
                    return Err("a loop that counts in ecx".into());
                }
                let m = i.mnemonic();
                let q = match m {
                    Jrcxz => eq(&reg(1), &c(64, 0)),
                    Jecxz => eq(&ext(31, 0, &reg(1)), &c(32, 0)),
                    _ => {
                        self.set(Loc::Reg(1), sub(&reg(1), &c(64, 1)));
                        let more = ne(&reg(1), &c(64, 0));
                        match m {
                            Loope => and(&more, &flag(Flag::Zf)),
                            Loopne => and(&more, &not(&flag(Flag::Zf))),
                            _ => more,
                        }
                    }
                };
                self.end(End::If(q, To::At(i.near_branch_target()), next));
                Ok(())
            }
            Jmp => {
                if self.branch() {
                    self.end(End::Goto(To::At(i.near_branch_target())));
                } else {
                    let v = self.far(0)?;
                    self.end(End::Jump(v));
                }
                Ok(())
            }
            Call => {
                let v = if self.branch() { c(64, i.near_branch_target().into()) } else { self.far(0)? };
                self.end(End::Call(v));
                Ok(())
            }
            Ret => {
                if i.op_count() == 1 && i.immediate16() > 0x7fff {
                    return Err("a return that drops 32 KiB or more, on which implementations differ".into());
                }
                if !matches!(i.code(), iced_x86::Code::Retnq | iced_x86::Code::Retnq_imm16) {
                    return Err(unknown());
                }
                let v = self.pop(8);
                if i.op_count() == 1 {
                    self.set(Loc::Reg(RSP), add(&reg(RSP), &c(64, i.immediate16().into())));
                }
                self.end(End::Ret(v));
                Ok(())
            }
            _ if i.is_jcc_short_or_near() => {
                let q = condition(i.condition_code()).ok_or_else(unknown)?;
                if i.op0_kind() != OpKind::NearBranch64 {
                    return Err("a jump with a 16-bit target".into());
                }
                self.end(End::If(q, To::At(i.near_branch_target()), next));
                Ok(())
            }
            _ if i.condition_code() != ConditionCode::None && i.op_count() == 1 => {
                let q = condition(i.condition_code()).ok_or_else(unknown)?;
                self.write(0, &zx(8, &q))
            }
            _ if i.condition_code() != ConditionCode::None && i.op_count() == 2 => {
                let q = condition(i.condition_code()).ok_or_else(unknown)?;
                let w = self.width(0)?;
                let (a, b) = (self.read(0, w)?, self.read(1, w)?);
                self.write(0, &ite(&q, &b, &a))
            }
            _ => {
                if self.sse()? {
                    Ok(())
                } else {
                    Err(unknown())
                }
            }
        }
    }

    fn branch(&self) -> bool {
        self.i.op0_kind() == OpKind::NearBranch64
    }

    /// The target of an indirect jump or call.
    fn far(&mut self, n: u32) -> Res<Expr> {
        if !matches!(self.i.code(), iced_x86::Code::Jmp_rm64 | iced_x86::Code::Call_rm64) {
            return Err("a far or 16-bit jump".into());
        }
        self.read(n, 64)
    }

    fn stop(&mut self, n: u8) -> Res<()> {
        self.end(End::Trap(n));
        Ok(())
    }

    fn widen(&mut self, from: Register, to: Register) -> Res<()> {
        let a = self.read_reg(from)?;
        self.write_reg(to, &sx((to.size() * 8) as u8, &a))
    }

    /// Zero and sign of a result, the others undefined, as the bit instructions have it.
    fn bmi(&mut self, r: &Expr, w: Width, undefined: &[Flag]) -> Res<()> {
        self.flag(Flag::Zf, eq(r, &c(w, 0)));
        if !undefined.contains(&Flag::Sf) {
            self.flag(Flag::Sf, bit(r, w - 1));
        }
        self.undefined(undefined);
        self.af_undefined();
        Ok(())
    }

    /// The lower byte of the flags register.
    fn status(&self) -> Expr {
        let parts =
            [flag(Flag::Cf), c(1, 1), flag(Flag::Pf), c(1, 0), Expr::Loc(AF), c(1, 0), flag(Flag::Zf), flag(Flag::Sf)];
        join(&parts)
    }

    fn take_status(&mut self, v: &Expr) {
        for (f, n) in [(Flag::Cf, 0), (Flag::Pf, 2), (Flag::Zf, 6), (Flag::Sf, 7)] {
            self.flag(f, bit(v, n));
        }
        self.af(|| bit(v, 4));
    }
}
