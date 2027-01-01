//! The text form of a function, for people and agents. Printing and parsing are inverse to each other.
//!
//! ```text
//! fn check @ 0x401000 sysv {
//! bb0: # 0x401000
//!   t0:32 = rdi[31:0] ^ 0x5a
//!   mem32[rsp - 0x8] = t0:32
//!   zf = t0:32 == 0
//!   if zf goto bb1 else bb2
//! bb1:
//!   rax = zx64(mem8[rsi])
//!   call 0x401200 then bb2
//! bb2:
//!   havoc cf
//!   ret mem64[rsp]
//! }
//! ```
//!
//! Operators, from the weakest: `== != <u <=u <s <=s >u >=u >s >=s`, `|`, `^`, `&`, `<< >>u >>s`, `+ -`,
//! `* /u %u /s %s`, then `~ -` in front and `[hi:lo]` behind. Functions: `zxN(e)`, `sxN(e)`, `ite(c, a, b)`,
//! `cat(hi, lo)`. A number takes the width of what it stands beside, or is written with one: `0x5a:32`. A
//! comment goes from `#` to the end of the line.

use std::fmt;

use crate::{Abi, BinOp, Block, CmpOp, Expr, Flag, Function, Loc, REGS, Seg, Stmt, Term, UnOp, Width, mask};

impl fmt::Display for Loc {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            Loc::Reg(r) => f.write_str(REGS.get(usize::from(*r)).unwrap_or(&"r?")),
            Loc::Flag(x) => f.write_str(x.name()),
            Loc::Tmp(n, w) => write!(f, "t{n}:{w}"),
            Loc::Xmm(n) => write!(f, "xmm{n}"),
            Loc::Base(s) => f.write_str(s.name()),
        }
    }
}

fn bin_text(op: BinOp) -> (&'static str, u8) {
    match op {
        BinOp::Or => ("|", 2),
        BinOp::Xor => ("^", 3),
        BinOp::And => ("&", 4),
        BinOp::Shl => ("<<", 5),
        BinOp::LShr => (">>u", 5),
        BinOp::AShr => (">>s", 5),
        BinOp::Add => ("+", 6),
        BinOp::Sub => ("-", 6),
        BinOp::Mul => ("*", 7),
        BinOp::UDiv => ("/u", 7),
        BinOp::URem => ("%u", 7),
        BinOp::SDiv => ("/s", 7),
        BinOp::SRem => ("%s", 7),
    }
}

fn cmp_text(op: CmpOp) -> &'static str {
    match op {
        CmpOp::Eq => "==",
        CmpOp::Ne => "!=",
        CmpOp::Ult => "<u",
        CmpOp::Ule => "<=u",
        CmpOp::Slt => "<s",
        CmpOp::Sle => "<=s",
    }
}

struct Num(u128);

impl fmt::Display for Num {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        if self.0 < 10 { write!(f, "{}", self.0) } else { write!(f, "{:#x}", self.0) }
    }
}

/// Whether the parser can tell the width without help.
fn known(e: &Expr) -> bool {
    match e {
        Expr::Const(..) => false,
        Expr::Un(_, a) => known(a),
        Expr::Bin(_, a, b) | Expr::Ite(_, a, b) => known(a) || known(b),
        _ => true,
    }
}

/// `prec`: how strongly what is around it binds. `bare`: a number needs no width here.
fn put(e: &Expr, prec: u8, bare: bool, f: &mut fmt::Formatter) -> fmt::Result {
    let two = |f: &mut fmt::Formatter, a: &Expr, op: &str, b: &Expr, p: u8, left: bool, bare: bool| {
        let open = p < prec;
        if open {
            f.write_str("(")?;
        }
        // One of two numbers has to have its width.
        put(a, if left { p } else { p + 1 }, bare || known(b), f)?;
        write!(f, " {op} ")?;
        put(b, p + 1, bare || known(a) || !known(b), f)?;
        if open { f.write_str(")") } else { Ok(()) }
    };
    match e {
        Expr::Const(_, v) if bare => write!(f, "{}", Num(*v)),
        Expr::Const(w, v) => write!(f, "{}:{w}", Num(*v)),
        Expr::Loc(l) => write!(f, "{l}"),
        Expr::Load(n, a) => {
            write!(f, "mem{}[", u16::from(*n) * 8)?;
            put(a, 0, true, f)?;
            f.write_str("]")
        }
        Expr::Un(op, a) => {
            let open = prec > 9;
            f.write_str(if open { "(" } else { "" })?;
            f.write_str(if *op == UnOp::Not { "~" } else { "-" })?;
            put(a, 9, bare, f)?;
            f.write_str(if open { ")" } else { "" })
        }
        Expr::Bin(op, a, b) => {
            let (text, p) = bin_text(*op);
            two(f, a, text, b, p, true, bare)
        }
        Expr::Cmp(op, a, b) => two(f, a, cmp_text(*op), b, 1, false, false),
        Expr::Ite(c, a, b) => {
            f.write_str("ite(")?;
            put(c, 0, true, f)?;
            f.write_str(", ")?;
            put(a, 0, bare || known(b), f)?;
            f.write_str(", ")?;
            put(b, 0, bare || known(a) || !known(b), f)?;
            f.write_str(")")
        }
        Expr::Zext(w, a) | Expr::Sext(w, a) => {
            write!(f, "{}{w}(", if matches!(e, Expr::Zext(..)) { "zx" } else { "sx" })?;
            put(a, 0, false, f)?;
            f.write_str(")")
        }
        Expr::Extract(hi, lo, a) => {
            put(a, 10, false, f)?;
            write!(f, "[{hi}:{lo}]")
        }
        Expr::Concat(a, b) => {
            f.write_str("cat(")?;
            put(a, 0, false, f)?;
            f.write_str(", ")?;
            put(b, 0, false, f)?;
            f.write_str(")")
        }
    }
}

struct Bare<'a>(&'a Expr);

impl fmt::Display for Bare<'_> {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        put(self.0, 0, true, f)
    }
}

impl fmt::Display for Expr {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        put(self, 0, false, f)
    }
}

impl fmt::Display for Stmt {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            Stmt::Set(l, e) => write!(f, "{l} = {}", Bare(e)),
            Stmt::Store { bytes, addr, value } => {
                write!(f, "mem{}[{}] = {}", u16::from(*bytes) * 8, Bare(addr), Bare(value))
            }
            Stmt::Havoc(l) => write!(f, "havoc {l}"),
        }
    }
}

impl fmt::Display for Term {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            Term::Goto(a) => write!(f, "goto bb{a}"),
            Term::If(c, a, b) => write!(f, "if {} goto bb{a} else bb{b}", Bare(c)),
            Term::Switch(e, cases, other) => {
                write!(f, "switch {} {{", Bare(e))?;
                for (v, t) in cases {
                    write!(f, " {}: bb{t},", Num((*v).into()))?;
                }
                write!(f, " else: bb{other} }}")
            }
            Term::Call(e, next) => write!(f, "call {} then bb{next}", Bare(e)),
            Term::Ret(e) => write!(f, "ret {}", Bare(e)),
            Term::Trap(n) => write!(f, "trap {n}"),
        }
    }
}

impl fmt::Display for Function {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        let abi = match self.abi {
            Abi::SysV => "sysv",
            Abi::Windows => "windows",
        };
        writeln!(f, "fn {} @ {:#x} {abi} {{", self.name, self.addr)?;
        for (i, b) in self.blocks.iter().enumerate() {
            write!(f, "bb{i}:")?;
            match b.addr {
                Some(a) => writeln!(f, " # {a:#x}")?,
                None => writeln!(f)?,
            }
            for s in &b.stmts {
                writeln!(f, "  {s}")?;
            }
            if let Some(t) = &b.term {
                writeln!(f, "  {t}")?;
            }
        }
        writeln!(f, "}}")
    }
}

// ----- parsing -----

/// What is wrong with a text, and in which line (from 1).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Error {
    pub line: usize,
    pub what: String,
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        write!(f, "line {}: {}", self.line, self.what)
    }
}

impl std::error::Error for Error {}

type Res<T> = Result<T, Error>;

#[derive(Clone, Debug, PartialEq)]
enum Tok {
    Word(String),
    Num(u128),
    Sign(&'static str),
    End,
}

/// Longer ones first.
const SIGNS: [&str; 36] = [
    ">>u", ">>s", "<=u", "<=s", ">=u", ">=s", "<<", "==", "!=", "<u", "<s", ">u", ">s", "/u", "/s", "%u", "%s", "(",
    ")", "[", "]", "{", "}", ",", ":", "=", "+", "-", "*", "&", "|", "^", "~", "@", ".", "?",
];

/// Deeper than this, a text is refused: the parser is recursive.
const DEPTH: usize = 200;
/// An expression with more operators than this one inside of the other is refused, also without parentheses: in
/// `a + b + c` the first sum is a part of the second. Everybody who works on an expression goes down into it.
const DEEP: usize = 1000;
/// More blocks than this are refused: a text could name block 4000000000.
const BLOCKS: usize = 1 << 20;

struct Parser {
    toks: Vec<(usize, Tok)>,
    at: usize,
    depth: usize,
    /// How many operators are one inside of the other in the expression that was read last.
    deep: usize,
}

fn tokens(text: &str) -> Res<Vec<(usize, Tok)>> {
    let mut out = Vec::new();
    let mut last = 1;
    for (n, line) in text.lines().enumerate() {
        let line_no = n + 1;
        last = line_no;
        let mut rest = line.split('#').next().unwrap_or("").trim_start();
        while let Some(c) = rest.chars().next() {
            let word = |s: &str| s.find(|c: char| !c.is_alphanumeric() && c != '_' && c != '$').unwrap_or(s.len());
            if c.is_ascii_digit() {
                let (num, r) = rest.split_at(word(rest));
                let v = match num.strip_prefix("0x") {
                    Some(h) => u128::from_str_radix(h, 16),
                    None => num.parse(),
                };
                let what = format!("not a number of up to 128 bits: {num}");
                out.push((line_no, Tok::Num(v.map_err(|_| Error { line: line_no, what })?)));
                rest = r;
            } else if c.is_alphabetic() || c == '_' || c == '$' {
                let (w, r) = rest.split_at(word(rest));
                out.push((line_no, Tok::Word(w.into())));
                rest = r;
            } else if let Some(s) = SIGNS.iter().find(|s| rest.starts_with(**s)) {
                out.push((line_no, Tok::Sign(s)));
                rest = &rest[s.len()..];
            } else {
                return Err(Error { line: line_no, what: format!("unexpected `{c}`") });
            }
            rest = rest.trim_start();
        }
    }
    out.push((last, Tok::End));
    Ok(out)
}

/// An expression whose numbers may not know their width yet.
enum Half {
    Whole(Expr),
    Open(Box<dyn Fn(Width) -> Result<Expr, String>>),
}

impl Parser {
    fn new(text: &str) -> Res<Parser> {
        Ok(Parser { toks: tokens(text)?, at: 0, depth: 0, deep: 0 })
    }

    fn peek(&self) -> &Tok {
        &self.toks[self.at].1
    }

    fn next(&mut self) -> Tok {
        let t = self.toks[self.at].1.clone();
        if self.at + 1 < self.toks.len() {
            self.at += 1;
        }
        t
    }

    fn fail<T>(&self, what: impl Into<String>) -> Res<T> {
        Err(Error { line: self.toks[self.at.saturating_sub(1)].0, what: what.into() })
    }

    fn lift<T>(&self, r: Result<T, String>) -> Res<T> {
        r.or_else(|e| self.fail(e))
    }

    fn is(&mut self, s: &str) -> bool {
        let yes = matches!(self.peek(), Tok::Sign(x) if *x == s) || matches!(self.peek(), Tok::Word(x) if x == s);
        if yes {
            self.next();
        }
        yes
    }

    fn need(&mut self, s: &str) -> Res<()> {
        if self.is(s) {
            return Ok(());
        }
        let got = self.next();
        self.fail(format!("`{s}` expected, not {got:?}"))
    }

    fn word(&mut self) -> Res<String> {
        match self.next() {
            Tok::Word(w) => Ok(w),
            t => self.fail(format!("a name expected, not {t:?}")),
        }
    }

    fn num(&mut self) -> Res<u128> {
        match self.next() {
            Tok::Num(n) => Ok(n),
            t => self.fail(format!("a number expected, not {t:?}")),
        }
    }

    fn num64(&mut self) -> Res<u64> {
        let n = self.num()?;
        u64::try_from(n).or_else(|_| self.fail(format!("{n:#x} has more than 64 bits")))
    }

    fn width(&mut self) -> Res<Width> {
        let n = self.num()?;
        match u8::try_from(n) {
            Ok(w) if (1..=128).contains(&w) => Ok(w),
            _ => self.fail(format!("a width of {n} bits")),
        }
    }

    fn block(&mut self) -> Res<usize> {
        let w = self.word()?;
        match w.strip_prefix("bb").and_then(|n| n.parse().ok()) {
            Some(n) if n < BLOCKS => Ok(n),
            _ => self.fail(format!("a block expected, not `{w}`")),
        }
    }

    /// A location, if the word names one.
    fn loc(&mut self, w: &str) -> Res<Option<Loc>> {
        if let Some(r) = REGS.iter().position(|r| *r == w) {
            return Ok(Some(Loc::Reg(r as u8)));
        }
        if let Some(x) = Flag::ALL.iter().find(|x| x.name() == w) {
            return Ok(Some(Loc::Flag(*x)));
        }
        if let Some(s) = Seg::ALL.iter().find(|s| s.name() == w) {
            return Ok(Some(Loc::Base(*s)));
        }
        if let Some(n) = w.strip_prefix("xmm").and_then(|n| n.parse().ok()).filter(|n| *n < 16) {
            return Ok(Some(Loc::Xmm(n)));
        }
        if let Some(n) = w.strip_prefix('t').and_then(|n| n.parse().ok()) {
            self.need(":")?;
            return Ok(Some(Loc::Tmp(n, self.width()?)));
        }
        Ok(None)
    }

    fn need_loc(&mut self) -> Res<Loc> {
        let w = self.word()?;
        match self.loc(&w)? {
            Some(l) => Ok(l),
            None => self.fail(format!("a register, flag or temporary expected, not `{w}`")),
        }
    }

    /// An expression of this width.
    fn expr(&mut self, w: Width) -> Res<Expr> {
        let h = self.half(0)?;
        let e = self.close(h, w)?;
        let got = self.lift(e.width())?;
        if got == w { Ok(e) } else { self.fail(format!("{got} bits where {w} are needed: {e}")) }
    }

    fn close(&self, h: Half, w: Width) -> Res<Expr> {
        match h {
            Half::Whole(e) => Ok(e),
            Half::Open(f) => self.lift(f(w)),
        }
    }

    /// An expression that knows its own width.
    fn whole(&mut self) -> Res<Expr> {
        match self.half(0)? {
            Half::Whole(e) => {
                self.lift(e.width())?;
                Ok(e)
            }
            Half::Open(_) => self.fail("a number needs its width here, as in 0x10:32"),
        }
    }

    fn pair(&self, a: Half, b: Half, make: impl Fn(Expr, Expr) -> Expr + 'static) -> Res<Half> {
        Ok(match (a, b) {
            (Half::Whole(a), b) => {
                let w = self.lift(a.width())?;
                Half::Whole(make(a, self.close(b, w)?))
            }
            (a, Half::Whole(b)) => {
                let w = self.lift(b.width())?;
                Half::Whole(make(self.close(a, w)?, b))
            }
            (Half::Open(a), Half::Open(b)) => Half::Open(Box::new(move |w| Ok(make(a(w)?, b(w)?)))),
        })
    }

    /// One more operator around what was read, of which so many were inside of each other.
    fn around(&mut self, inner: usize) -> Res<()> {
        self.deep = inner + 1;
        if self.deep > DEEP { self.fail("nested too deeply") } else { Ok(()) }
    }

    fn half(&mut self, prec: u8) -> Res<Half> {
        self.depth += 1;
        if self.depth > DEPTH {
            return self.fail("nested too deeply");
        }
        let mut a = self.prefix()?;
        while let Tok::Sign(s) = *self.peek() {
            let left = self.deep;
            let bin = [
                BinOp::Or,
                BinOp::Xor,
                BinOp::And,
                BinOp::Shl,
                BinOp::LShr,
                BinOp::AShr,
                BinOp::Add,
                BinOp::Sub,
                BinOp::Mul,
                BinOp::UDiv,
                BinOp::URem,
                BinOp::SDiv,
                BinOp::SRem,
            ];
            if let Some((op, p)) = bin.iter().map(|o| (*o, bin_text(*o))).find(|o| o.1.0 == s).map(|o| (o.0, o.1.1)) {
                if p < prec {
                    break;
                }
                self.next();
                let b = self.half(p + 1)?;
                self.around(left.max(self.deep))?;
                a = self.pair(a, b, move |a, b| Expr::bin(op, a, b))?;
                continue;
            }
            let (op, swap) = match s {
                "==" => (CmpOp::Eq, false),
                "!=" => (CmpOp::Ne, false),
                "<u" => (CmpOp::Ult, false),
                "<=u" => (CmpOp::Ule, false),
                "<s" => (CmpOp::Slt, false),
                "<=s" => (CmpOp::Sle, false),
                ">u" => (CmpOp::Ult, true),
                ">=u" => (CmpOp::Ule, true),
                ">s" => (CmpOp::Slt, true),
                ">=s" => (CmpOp::Sle, true),
                _ => break,
            };
            if prec > 1 {
                break;
            }
            self.next();
            let b = self.half(2)?;
            self.around(left.max(self.deep))?;
            let make = move |a, b| if swap { Expr::cmp(op, b, a) } else { Expr::cmp(op, a, b) };
            a = match self.pair(a, b, make)? {
                Half::Open(_) => return self.fail("two numbers are compared: one needs its width, as in 0x10:32"),
                h => h,
            };
        }
        self.depth -= 1;
        Ok(a)
    }

    fn prefix(&mut self) -> Res<Half> {
        for (s, op) in [("~", UnOp::Not), ("-", UnOp::Neg)] {
            if self.is(s) {
                let a = self.half(9)?;
                self.around(self.deep)?;
                return Ok(match a {
                    Half::Whole(e) => Half::Whole(Expr::un(op, e)),
                    Half::Open(f) => Half::Open(Box::new(move |w| Ok(Expr::un(op, f(w)?)))),
                });
            }
        }
        let mut e = self.atom()?;
        while self.is("[") {
            let Half::Whole(a) = e else {
                return self.fail("a number needs its width before bits are taken from it");
            };
            let hi = self.num()?;
            self.need(":")?;
            let lo = self.num()?;
            self.need("]")?;
            let (Ok(hi), Ok(lo)) = (u8::try_from(hi), u8::try_from(lo)) else {
                return self.fail("bits out of range");
            };
            self.around(self.deep)?;
            let x = Expr::extract(hi, lo, a);
            self.lift(x.width())?;
            e = Half::Whole(x);
        }
        Ok(e)
    }

    fn atom(&mut self) -> Res<Half> {
        if self.is("(") {
            let e = self.half(0)?;
            self.need(")")?;
            return Ok(e);
        }
        self.deep = 0;
        let w = match self.next() {
            Tok::Num(v) => {
                if self.is(":") {
                    let w = self.width()?;
                    return self.lift(sized(w, v)).map(Half::Whole);
                }
                return Ok(Half::Open(Box::new(move |w| sized(w, v))));
            }
            Tok::Word(w) => w,
            t => return self.fail(format!("an expression expected, not {t:?}")),
        };
        let sized_name = |p: &str| w.strip_prefix(p).and_then(|n| n.parse::<u8>().ok());
        if let Some(bits) = sized_name("mem") {
            let bytes = self.access(bits)?;
            self.need("[")?;
            let a = self.expr(64)?;
            self.need("]")?;
            self.around(self.deep)?;
            return Ok(Half::Whole(Expr::load(bytes, a)));
        }
        if let Some((to, signed)) = sized_name("zx").map(|n| (n, false)).or(sized_name("sx").map(|n| (n, true))) {
            self.need("(")?;
            let a = self.whole()?;
            self.need(")")?;
            self.around(self.deep)?;
            let e = if signed { Expr::sext(to, a) } else { Expr::zext(to, a) };
            self.lift(e.width())?;
            return Ok(Half::Whole(e));
        }
        match w.as_str() {
            "ite" => {
                self.need("(")?;
                let c = self.expr(1)?;
                let mut deep = self.deep;
                self.need(",")?;
                let a = self.half(0)?;
                deep = deep.max(self.deep);
                self.need(",")?;
                let b = self.half(0)?;
                self.need(")")?;
                self.around(deep.max(self.deep))?;
                self.pair(a, b, move |a, b| Expr::ite(c.clone(), a, b))
            }
            "cat" => {
                self.need("(")?;
                let a = self.whole()?;
                let left = self.deep;
                self.need(",")?;
                let b = self.whole()?;
                self.need(")")?;
                self.around(left.max(self.deep))?;
                let e = Expr::concat(a, b);
                self.lift(e.width())?;
                Ok(Half::Whole(e))
            }
            _ => match self.loc(&w)? {
                Some(l) => Ok(Half::Whole(Expr::Loc(l))),
                None => self.fail(format!("unknown name `{w}`")),
            },
        }
    }

    fn access(&self, bits: u8) -> Res<u8> {
        if matches!(bits, 8 | 16 | 32 | 64 | 128) {
            Ok(bits / 8)
        } else {
            self.fail(format!("mem{bits}: there are mem8, mem16, mem32, mem64 and mem128"))
        }
    }

    /// A statement, or the end of the block.
    fn line(&mut self) -> Res<Result<Stmt, Term>> {
        let w = self.word()?;
        if let Some(bits) = w.strip_prefix("mem").and_then(|n| n.parse::<u8>().ok()) {
            let bytes = self.access(bits)?;
            self.need("[")?;
            let addr = self.expr(64)?;
            self.need("]")?;
            self.need("=")?;
            return Ok(Ok(Stmt::Store { bytes, addr, value: self.expr(bits)? }));
        }
        Ok(Err(match w.as_str() {
            "havoc" => return Ok(Ok(Stmt::Havoc(self.need_loc()?))),
            "goto" => Term::Goto(self.block()?),
            "if" => {
                let c = self.expr(1)?;
                self.need("goto")?;
                let a = self.block()?;
                self.need("else")?;
                Term::If(c, a, self.block()?)
            }
            "switch" => {
                let e = self.expr(64)?;
                self.need("{")?;
                let mut cases = Vec::new();
                while !self.is("else") {
                    let v = self.num64()?;
                    self.need(":")?;
                    cases.push((v, self.block()?));
                    self.need(",")?;
                }
                self.need(":")?;
                let other = self.block()?;
                self.need("}")?;
                Term::Switch(e, cases, other)
            }
            "call" => {
                let e = self.expr(64)?;
                self.need("then")?;
                Term::Call(e, self.block()?)
            }
            "ret" => Term::Ret(self.expr(64)?),
            "trap" => {
                let n = self.num()?;
                match u8::try_from(n) {
                    Ok(n) => Term::Trap(n),
                    Err(_) => return self.fail("a trap has a number up to 255"),
                }
            }
            _ => {
                let Some(l) = self.loc(&w)? else { return self.fail(format!("unknown name `{w}`")) };
                self.need("=")?;
                return Ok(Ok(Stmt::Set(l, self.expr(l.width())?)));
            }
        }))
    }

    fn function(&mut self) -> Res<Function> {
        self.need("fn")?;
        let mut name = self.word()?;
        while self.is(".") {
            name = format!("{name}.{}", self.word()?);
        }
        self.need("@")?;
        let addr = self.num64()?;
        let abi = match self.word()?.as_str() {
            "sysv" => Abi::SysV,
            "windows" => Abi::Windows,
            w => return self.fail(format!("sysv or windows expected, not `{w}`")),
        };
        self.need("{")?;
        let mut blocks: Vec<Block> = Vec::new();
        while !self.is("}") {
            let n = self.block()?;
            if n != blocks.len() {
                return self.fail(format!("bb{} expected here: blocks are numbered in order", blocks.len()));
            }
            self.need(":")?;
            let mut b = Block::default();
            while b.term.is_none() {
                self.depth = 0;
                match self.line()? {
                    Ok(s) => b.stmts.push(s),
                    Err(t) => b.term = Some(t),
                }
            }
            blocks.push(b);
        }
        let f = Function { name, addr, abi, blocks };
        self.lift(f.check())?;
        Ok(f)
    }
}

fn sized(w: Width, v: u128) -> Result<Expr, String> {
    if v & !mask(w) == 0 { Ok(Expr::Const(w, v)) } else { Err(format!("{v:#x} has more than {w} bits")) }
}

/// Reads one function. What it returns passes [`Function::check`]. Addresses of blocks are comments and are lost.
pub fn parse(text: &str) -> Res<Function> {
    let mut p = Parser::new(text)?;
    let f = p.function()?;
    match p.next() {
        Tok::End => Ok(f),
        t => p.fail(format!("something follows the function: {t:?}")),
    }
}

/// Reads an expression of `w` bits.
pub fn parse_expr(text: &str, w: Width) -> Res<Expr> {
    let mut p = Parser::new(text)?;
    let e = p.expr(w)?;
    match p.next() {
        Tok::End => Ok(e),
        t => p.fail(format!("something follows the expression: {t:?}")),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::interp::mix;

    struct Rng(u64);

    impl Rng {
        fn below(&mut self, n: u64) -> u64 {
            self.0 = self.0.wrapping_add(1);
            mix(self.0) % n
        }

        fn expr(&mut self, w: Width, deep: u8) -> Expr {
            let locs = |r: &mut Rng| match w {
                64 => Expr::reg(r.below(16) as u8),
                1 => Expr::Loc(Loc::Flag(Flag::ALL[r.below(5) as usize])),
                128 => Expr::Loc(Loc::Xmm(r.below(16) as u8)),
                _ => Expr::Loc(Loc::Tmp(r.below(4) as u32, w)),
            };
            if deep == 0 {
                return if self.below(2) == 0 { locs(self) } else { Expr::int(w, mix(self.below(99)).into()) };
            }
            let d = deep - 1;
            match self.below(9) {
                0 => locs(self),
                1 => Expr::un(if self.below(2) == 0 { UnOp::Not } else { UnOp::Neg }, self.expr(w, d)),
                2 if w == 1 => {
                    let ops = [CmpOp::Eq, CmpOp::Ne, CmpOp::Ult, CmpOp::Ule, CmpOp::Slt, CmpOp::Sle];
                    Expr::cmp(ops[self.below(6) as usize], self.expr(32, d), self.expr(32, d))
                }
                3 => Expr::ite(self.expr(1, d), self.expr(w, d), self.expr(w, d)),
                4 if w > 8 => Expr::zext(w, self.expr(8, d)),
                5 if w > 8 => Expr::sext(w, self.expr(8, d)),
                6 if w < 64 => Expr::extract(w + 3, 4, self.expr(128, d)),
                7 if w == 64 => Expr::concat(self.expr(16, d), self.expr(48, d)),
                8 if matches!(w, 8 | 16 | 32 | 64 | 128) => Expr::load(w / 8, self.expr(64, d)),
                _ => {
                    use BinOp::*;
                    let ops = [Add, Sub, Mul, UDiv, URem, SDiv, SRem, And, Or, Xor, Shl, LShr, AShr];
                    Expr::bin(ops[self.below(13) as usize], self.expr(w, d), self.expr(w, d))
                }
            }
        }
    }

    #[test]
    fn what_is_printed_is_read_back() {
        let mut r = Rng(7);
        for i in 0..4000 {
            let w = [1, 8, 32, 48, 64, 128][i % 6];
            let e = r.expr(w, 1 + (i % 4) as u8);
            assert_eq!(e.width(), Ok(w), "{e:?}");
            assert_eq!(parse_expr(&e.to_string(), w).as_ref(), Ok(&e), "{e}");
            assert_eq!(parse_expr(&Bare(&e).to_string(), w).as_ref(), Ok(&e), "{}", Bare(&e));
        }
    }

    const ALL: &str = "fn sub.main @ 0x401000 sysv {
bb0:
  t0:32 = rdi[31:0] ^ 0x5a
  mem32[rsp - 8] = t0:32
  zf = t0:32 == 0
  if zf goto bb1 else bb2
bb1:
  rax = zx64(mem8[fsbase + rsi])
  call 0x401200 then bb3
bb2:
  havoc cf
  ret mem64[rsp]
bb3:
  switch rax { 1: bb2, 0x10: bb1, else: bb4 }
bb4:
  trap 3
}
";

    #[test]
    fn a_function() {
        let f = parse(ALL).unwrap();
        assert_eq!(f.to_string(), ALL);
        assert_eq!(f.blocks.len(), 5);
    }

    /// Without parentheses an expression can be as deep as the text is long. Threads that work on it have small stacks.
    #[test]
    fn a_long_row_of_operators() {
        for (first, more) in [("rdi", " + 1"), ("rdi", "[63:0]"), ("0", " ^ 3")] {
            let e = parse_expr(&format!("{first}{}", more.repeat(DEEP)), 64).unwrap();
            assert_eq!(parse_expr(&e.to_string(), 64).as_ref(), Ok(&e));
            for n in [DEEP + 1, 100_000] {
                let e = parse_expr(&format!("{first}{}", more.repeat(n)), 64).unwrap_err().to_string();
                assert!(e.contains("nested too deeply"), "{more}: {e}");
            }
        }
        // Side by side they may be many.
        let wide = vec![format!("({})", vec!["rdi"; 900].join(" + ")); 50].join(" ^ ");
        assert_eq!(parse_expr(&wide, 64).unwrap().width(), Ok(64));
    }

    #[test]
    fn what_is_refused() {
        for (from, to, why) in [
            ("bb2:", "bb7:", "bb2 expected"),
            ("goto bb1 else", "goto bb9 else", "bb9, which does not exist"),
            ("rdi[31:0]", "rdi[31:64]", "bits out of range"),
            ("t0:32 == 0", "t0:32 == rdi", "operands of 32 and 64 bits"),
            ("0x5a", "0x1ffffffff", "more than 32 bits"),
            ("zx64(mem8[fsbase + rsi])", "mem8[rsi]", "8 bits where 64"),
            ("mem32[", "mem24[", "mem24"),
            ("trap 3", "trap 3 rax", "a block expected, not `rax`"),
            ("havoc cf", "havoc cx", "`cx`"),
            ("havoc cf", "havoc fsbase", "fsbase cannot be changed"),
            ("rax =", "gsbase =", "gsbase cannot be changed"),
        ] {
            assert!(ALL.contains(from));
            let e = parse(&ALL.replacen(from, to, 1)).unwrap_err().to_string();
            assert!(e.contains(why), "{e} / {why}");
        }
        assert!(parse_expr(&"(".repeat(100_000), 64).is_err());
        assert!(parse_expr(&"~".repeat(100_000), 64).is_err());
        assert!(parse("fn f @ 0 sysv { bb0: goto bb4000000000 }").is_err());
    }
}
