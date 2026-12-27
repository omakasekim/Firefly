//! The stack frame: which parts of it are used like variables, and whether anything but constant offsets from
//! the `rsp` of the entry may reach it.

use std::collections::{BTreeMap, HashMap};

use firefly_ir::{Abi, BinOp, Expr, Function, Loc, RSP, Stmt, Term, UnOp, eval, mask};

/// What is known of a value in this respect.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Kind {
    Const(u8, u128),
    /// The `rsp` of the entry and a constant.
    Frame(i64),
    /// Not made from an address in the frame.
    Clean,
    Tainted,
}

impl Kind {
    fn join(self, o: Kind) -> Kind {
        match (self, o) {
            (a, b) if a == b => a,
            (Kind::Const(..) | Kind::Clean, Kind::Const(..) | Kind::Clean) => Kind::Clean,
            _ => Kind::Tainted,
        }
    }

    fn dirty(self) -> bool {
        matches!(self, Kind::Frame(_) | Kind::Tainted)
    }
}

#[derive(Clone, Debug, Default)]
pub struct Frame {
    /// Nothing outside the function can have an address in the frame. A callee is trusted not to guess one.
    pub private: bool,
    /// Parts below the entry `rsp`: offset and bytes. They do not overlap, and every access is made of whole
    /// ones. Empty if the frame is not private.
    pub parts: Vec<(i64, u8)>,
    /// The lowest `rsp` (as an offset) at any call.
    pub lowest_call: Option<i64>,
    pub highest_call: Option<i64>,
    /// The end of the highest access.
    pub top: i64,
}

/// More parts than this are left in memory.
const PARTS: usize = 2000;

struct Walk<'a> {
    f: &'a Function,
    /// What was ever stored at an offset with a size.
    stored: BTreeMap<(i64, u8), Kind>,
    grown: bool,
    /// Offset and size of every access, once the rest is known.
    seen: Option<Vec<(i64, u8)>>,
    escaped: bool,
}

type State = HashMap<Loc, Kind>;

fn get(s: &State, l: Loc) -> Kind {
    s.get(&l).copied().unwrap_or(Kind::Clean)
}

impl Walk<'_> {
    fn access(&mut self, addr: Kind, bytes: u8) {
        match addr {
            Kind::Frame(o) => {
                if let Some(s) = &mut self.seen {
                    s.push((o, bytes));
                }
            }
            Kind::Tainted => self.escaped = true,
            _ => {}
        }
    }

    fn eval(&mut self, e: &Expr, s: &State) -> Kind {
        let mix = |a: Kind, b: Kind| if a.dirty() || b.dirty() { Kind::Tainted } else { Kind::Clean };
        match e {
            Expr::Const(w, c) => Kind::Const(*w, *c),
            Expr::Loc(l) => get(s, *l),
            Expr::Load(n, a) => {
                let a = self.eval(a, s);
                self.access(a, *n);
                let Kind::Frame(o) = a else { return Kind::Clean };
                let (from, to) = (o, o.saturating_add((*n).into()));
                let over = self.stored.range((from.saturating_sub(16), 0)..(to, 0));
                over.filter(|((p, k), _)| p.saturating_add((*k).into()) > from).fold(Kind::Clean, |all, ((p, k), v)| {
                    if (*p, *k) == (o, *n) && !matches!(v, Kind::Const(..)) && !all.dirty() { *v } else { mix(all, *v) }
                })
            }
            Expr::Un(op, a) => match (op, self.eval(a, s)) {
                (_, Kind::Const(w, c)) => Kind::Const(w, eval::un(*op, w, c)),
                (UnOp::Not | UnOp::Neg, k) => mix(k, Kind::Clean),
            },
            Expr::Bin(op, a, b) => match (op, self.eval(a, s), self.eval(b, s)) {
                (_, Kind::Const(w, a), Kind::Const(_, b)) => Kind::Const(w, eval::bin(*op, w, a, b)),
                (BinOp::Add, Kind::Frame(o), Kind::Const(_, c)) | (BinOp::Add, Kind::Const(_, c), Kind::Frame(o)) => {
                    Kind::Frame(o.wrapping_add(c as i64))
                }
                (BinOp::Sub, Kind::Frame(o), Kind::Const(_, c)) => Kind::Frame(o.wrapping_sub(c as i64)),
                (_, a, b) => mix(a, b),
            },
            Expr::Cmp(_, a, b) => {
                self.eval(a, s);
                self.eval(b, s);
                Kind::Clean
            }
            Expr::Ite(c, a, b) => {
                self.eval(c, s);
                let (a, b) = (self.eval(a, s), self.eval(b, s));
                a.join(b)
            }
            Expr::Zext(w, a) => match self.eval(a, s) {
                Kind::Const(_, c) => Kind::Const(*w, c),
                k => k,
            },
            Expr::Sext(w, a) => match self.eval(a, s) {
                Kind::Const(from, c) => Kind::Const(*w, eval::signed(from, c) as u128 & mask(*w)),
                k => k,
            },
            Expr::Extract(hi, lo, a) => match self.eval(a, s) {
                Kind::Const(_, c) => Kind::Const(hi - lo + 1, (c >> lo) & mask(hi - lo + 1)),
                k => mix(k, Kind::Clean),
            },
            Expr::Concat(a, b) => {
                let (a, b) = (self.eval(a, s), self.eval(b, s));
                mix(a, b)
            }
        }
    }

    fn block(&mut self, i: usize, s: &mut State) {
        for stmt in &self.f.blocks[i].stmts {
            match stmt {
                Stmt::Set(l, e) => {
                    let k = self.eval(e, s);
                    s.insert(*l, k);
                }
                Stmt::Havoc(l) => {
                    s.insert(*l, Kind::Clean);
                }
                Stmt::Store { bytes, addr, value } => {
                    let (a, v) = (self.eval(addr, s), self.eval(value, s));
                    self.access(a, *bytes);
                    if let Kind::Frame(o) = a {
                        let old = self.stored.get(&(o, *bytes)).copied();
                        let new = old.map_or(v, |k| k.join(v));
                        if old != Some(new) {
                            self.stored.insert((o, *bytes), new);
                            self.grown = true;
                        }
                    } else if v.dirty() {
                        self.escaped = true;
                    }
                }
            }
        }
        match &self.f.blocks[i].term {
            Some(Term::If(e, ..) | Term::Switch(e, ..) | Term::Ret(e)) => {
                self.eval(e, s);
            }
            Some(Term::Call(e, _)) => {
                let k = self.eval(e, s);
                let given = self.f.abi.args().iter().map(|r| Loc::Reg(*r));
                let xmm = (0..8).map(Loc::Xmm);
                if k.dirty() || given.chain(xmm).any(|l| get(s, l).dirty()) || !matches!(sp(s), Kind::Frame(_)) {
                    self.escaped = true;
                }
                clobber(self.f.abi, |l| {
                    s.insert(l, Kind::Clean);
                });
                if let Kind::Frame(o) = sp(s)
                    && let Some((from, to)) = home(self.f.abi, o)
                {
                    for ((o, n), k) in self.stored.range_mut((from.saturating_sub(16), 0)..(to, 0)) {
                        let new = k.join(Kind::Clean);
                        if o.saturating_add((*n).into()) > from && new != *k {
                            *k = new;
                            self.grown = true;
                        }
                    }
                }
            }
            _ => {}
        }
    }
}

fn sp(s: &State) -> Kind {
    get(s, Loc::Reg(RSP))
}

/// Calls `f` for every location that a call leaves with an unknown value.
pub fn clobber(abi: Abi, mut f: impl FnMut(Loc)) {
    (0..16).filter(|r| !abi.preserved().contains(r)).for_each(|r| f(Loc::Reg(r)));
    firefly_ir::Flag::ALL.iter().for_each(|x| f(Loc::Flag(*x)));
    // Windows keeps the upper ten.
    let xmm = if abi == Abi::Windows { 6 } else { 16 };
    (0..xmm).for_each(|x| f(Loc::Xmm(x)));
}

/// The bytes above the return address that a callee may use as it likes, if `rsp` is `sp` where it is called.
pub fn home(abi: Abi, sp: i64) -> Option<(i64, i64)> {
    (abi == Abi::Windows).then(|| (sp, sp.saturating_add(32)))
}

pub fn study(f: &Function) -> Frame {
    let mut w = Walk { f, stored: BTreeMap::new(), grown: false, seen: None, escaped: false };
    let mut entry: Vec<Option<State>> = vec![None; f.blocks.len()];
    entry[0] = Some(HashMap::from([(Loc::Reg(RSP), Kind::Frame(0))]));
    // Every location changes at most three times per block, and so does every slot.
    loop {
        w.grown = false;
        let mut work = vec![0];
        let mut fresh = vec![false; f.blocks.len()];
        fresh[0] = true;
        while let Some(i) = work.pop() {
            let Some(mut s) = entry[i].clone() else { continue };
            w.block(i, &mut s);
            for t in f.blocks[i].term.iter().flat_map(Term::targets) {
                let (mut changed, first) = (false, !std::mem::replace(&mut fresh[t], true));
                match &mut entry[t] {
                    None => {
                        entry[t] = Some(s.clone());
                        changed = true;
                    }
                    Some(old) => {
                        let keys: Vec<Loc> = old.keys().chain(s.keys()).copied().collect();
                        for l in keys {
                            let k = get(old, l).join(get(&s, l));
                            if get(old, l) != k {
                                old.insert(l, k);
                                changed = true;
                            }
                        }
                    }
                }
                if changed || first {
                    work.push(t);
                }
            }
        }
        if w.escaped {
            return Frame::default();
        }
        if !w.grown {
            break;
        }
    }
    w.seen = Some(Vec::new());
    let (mut lowest_call, mut highest_call) = (None, None);
    for (i, s) in entry.iter().enumerate() {
        let Some(mut s) = s.clone() else { continue };
        w.block(i, &mut s);
        if let (Some(Term::Call(..)), Kind::Frame(o)) = (&f.blocks[i].term, sp(&s)) {
            lowest_call = Some(lowest_call.map_or(o, |l: i64| l.min(o)));
            highest_call = Some(highest_call.map_or(o, |l: i64| l.max(o)));
        }
    }
    if w.escaped {
        return Frame::default();
    }
    let seen = w.seen.unwrap_or_default();
    let top = seen.iter().map(|x| x.0.saturating_add(x.1.into())).max().unwrap_or(0);
    Frame { private: true, parts: split(seen), lowest_call, highest_call, top }
}

/// Cuts accesses that overlap at each other's bounds.
fn split(mut seen: Vec<(i64, u8)>) -> Vec<(i64, u8)> {
    seen.sort_unstable();
    seen.dedup();
    let end = |x: &(i64, u8)| x.0.saturating_add(x.1.into());
    let mut out = Vec::new();
    let mut i = 0;
    while i < seen.len() {
        let mut top = end(&seen[i]);
        let mut j = i + 1;
        while j < seen.len() && seen[j].0 < top {
            top = top.max(end(&seen[j]));
            j += 1;
        }
        let group = &seen[i..j];
        i = j;
        // What reaches the return address or lies above it belongs to the caller too.
        if top > 0 {
            continue;
        }
        let mut cuts: Vec<i64> = group.iter().flat_map(|x| [x.0, end(x)]).collect();
        cuts.sort_unstable();
        cuts.dedup();
        out.extend(cuts.windows(2).filter_map(|c| Some((c[0], u8::try_from(c[1] - c[0]).ok()?))));
    }
    if out.len() > PARTS { Vec::new() } else { out }
}

#[cfg(test)]
mod tests {
    use super::*;
    use firefly_ir::text::parse;

    fn of(body: &str) -> Frame {
        study(&parse(&format!("fn f @ 0 sysv {{\n{body}\n}}")).unwrap())
    }

    #[test]
    fn a_plain_frame() {
        let f = of("bb0:
              rsp = rsp - 8
              mem64[rsp] = rbp
              rbp = rsp
              mem32[rbp - 4] = rdi[31:0]
              mem64[rbp - 0x10] = rsi
              rax = zx64(mem8[rbp - 0x10]) + zx64(mem32[rbp - 4])
              rbp = mem64[rsp]
              rsp = rsp + 0x10
              ret mem64[rsp - 8]");
        assert!(f.private);
        assert_eq!(f.parts, [(-0x18, 1), (-0x17, 7), (-0xc, 4), (-8, 8)]);
        assert_eq!(f.lowest_call, None);
    }

    #[test]
    fn what_lets_the_frame_escape() {
        for body in [
            "bb0: mem64[rdi] = rsp - 8 ret mem64[rsp]",
            "bb0: rdi = rsp - 0x20 call 0x10 then bb1 bb1: ret mem64[rsp]",
            "bb0: mem8[rsp - 0x20 + rdi] = 1 ret mem64[rsp]",
            "bb0: mem64[rsp - 8] = rsp - 0x20 goto bb1 bb1: rdi = mem64[rsp - 8] mem64[rsi] = rdi ret mem64[rsp]",
            "bb0: rsp = rsp - 8 if zf goto bb0 else bb1 bb1: rax = mem8[rsp] * 1:8 ret mem64[rsp]",
        ] {
            let f = parse(&format!("fn f @ 0 sysv {{ {body} }}"));
            if let Ok(f) = f {
                assert!(!study(&f).private, "{body}");
            }
        }
        // An address that only decides a branch, or lies in a register that is not an argument, has not escaped.
        assert!(of("bb0: rbx = rsp - 8 zf = rsp == 0 call 0x10 then bb1 bb1: ret mem64[rsp]").private);
    }
}
