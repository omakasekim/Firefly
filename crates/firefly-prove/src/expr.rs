//! Questions about single expressions, for a simplifier that wants to know before it proposes something.
//!
//! What is said here holds for all values of the locations and of memory. It is no verdict about a function.

use std::collections::{BTreeMap, HashMap};

use firefly_ir::{Expr, Loc};
use serde::{Deserialize, Serialize};

use crate::Error;
use crate::concrete::Val;
use crate::mba::Normal;
use crate::solver::{Sat, Solver};
use crate::term::{Node, T, Terms};

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum Answer {
    /// Equal for all values.
    Same,
    /// Different for these values, and some contents of memory if the expressions load.
    Different(Vec<Val>),
    /// No answer in time.
    Unknown,
}

/// Terms of expressions over common locations and one common memory.
struct Exprs {
    t: Terms,
    form: Normal,
    locs: BTreeMap<Loc, T>,
    mem: T,
}

impl Default for Exprs {
    fn default() -> Exprs {
        let mut t = Terms::new(false);
        let mem = t.mem("memory");
        Exprs { t, form: Normal::new(), locs: BTreeMap::new(), mem }
    }
}

impl Exprs {
    fn term(&mut self, e: &Expr) -> T {
        match e {
            Expr::Const(w, v) => self.t.int(*w, *v),
            Expr::Loc(l) => match self.locs.get(l) {
                Some(t) => *t,
                None => {
                    let t = self.t.var(l.width(), &l.to_string(), false);
                    self.locs.insert(*l, t);
                    t
                }
            },
            Expr::Load(n, a) => {
                let a = self.term(a);
                self.t.load(self.mem, a, *n, false)
            }
            Expr::Un(op, a) => {
                let a = self.term(a);
                self.t.un(*op, a)
            }
            Expr::Bin(op, a, b) => {
                let (a, b) = (self.term(a), self.term(b));
                self.t.bin(*op, a, b)
            }
            Expr::Cmp(op, a, b) => {
                let (a, b) = (self.term(a), self.term(b));
                self.t.cmp(*op, a, b)
            }
            Expr::Ite(c, a, b) => {
                let (c, a, b) = (self.term(c), self.term(a), self.term(b));
                self.t.ite(c, a, b)
            }
            Expr::Zext(w, a) => {
                let a = self.term(a);
                self.t.zext(*w, a)
            }
            Expr::Sext(w, a) => {
                let a = self.term(a);
                self.t.sext(*w, a)
            }
            Expr::Extract(h, l, a) => {
                let a = self.term(a);
                self.t.extract(*h, *l, a)
            }
            Expr::Concat(a, b) => {
                let (a, b) = (self.term(a), self.term(b));
                self.t.concat(a, b)
            }
        }
    }

    /// The term as an expression again. `None` if it would have more than `limit` nodes: a term shares its parts, an
    /// expression repeats them.
    fn back(&self, x: T, limit: u64) -> Option<Expr> {
        let names: HashMap<T, Loc> = self.locs.iter().map(|(l, t)| (*t, *l)).collect();
        let mut done: HashMap<T, (Expr, u64)> = HashMap::new();
        for t in self.t.reachable(&[x]) {
            if self.t.width(t) == crate::term::MEM {
                continue;
            }
            let kids = self.t.children_of(t);
            let size = kids.iter().filter_map(|k| done.get(k)).fold(1u64, |s, k| s.saturating_add(k.1));
            if size > limit {
                return None;
            }
            let of = |t: T| done.get(&t).map(|d| d.0.clone());
            let e = match self.t.node(t) {
                Node::Const(w, v) => Expr::Const(w, v),
                Node::Var(..) => Expr::Loc(*names.get(&t)?),
                Node::Mem(_) | Node::Store(..) => return None,
                Node::Un(op, a) => Expr::un(op, of(a)?),
                Node::Bin(op, a, b) => Expr::bin(op, of(a)?, of(b)?),
                Node::Cmp(op, a, b) => Expr::cmp(op, of(a)?, of(b)?),
                Node::Ite(c, a, b) => Expr::ite(of(c)?, of(a)?, of(b)?),
                Node::Zext(w, a) => Expr::zext(w, of(a)?),
                Node::Sext(w, a) => Expr::sext(w, of(a)?),
                Node::Extract(h, l, a) => Expr::extract(h, l, of(a)?),
                Node::Concat(a, b) => Expr::concat(of(a)?, of(b)?),
                Node::Select(_, a) => Expr::load(1, of(a)?),
            };
            done.insert(t, (e, size));
        }
        done.remove(&x).map(|d| d.0)
    }
}

fn checked(e: &Expr) -> Result<u8, Error> {
    e.width().map_err(Error::Input)
}

/// Whether two expressions are equal for all values. A condition is decided by comparing it with `0:1` or `1:1`.
pub fn compare(a: &Expr, b: &Expr, solver: &Solver) -> Result<Answer, Error> {
    if checked(a)? != checked(b)? {
        return Err(Error::Input(format!("expressions of different widths: {a} and {b}")));
    }
    let mut x = Exprs::default();
    let (p, q) = (x.term(a), x.term(b));
    if x.form.equal(&mut x.t, p, q) {
        return Ok(Answer::Same);
    }
    let locs: Vec<(Loc, T)> = x.locs.iter().map(|(l, t)| (*l, *t)).collect();
    let first = Solver { timeout_ms: solver.timeout_ms.min(1000), ..solver.clone() };
    let (roots, merges) = x.form.shrink(&mut x.t, &[p, q]);
    for (roots, solver, again) in
        [(vec![p, q], &first, false), (roots.clone(), solver, merges.is_empty()), (vec![p, q], solver, false)]
    {
        if again {
            continue;
        }
        if roots[0] == roots[1] {
            return Ok(Answer::Same);
        }
        let mut text = String::from("(set-logic QF_ABV)\n");
        let mut all = roots.clone();
        all.extend(locs.iter().map(|l| l.1));
        x.t.smt(&all, &mut text);
        let (r, s) = (x.t.smt_ref(roots[0]), x.t.smt_ref(roots[1]));
        text += &format!("(assert (not (= {r} {s})))\n(check-sat)\n");
        let names: Vec<String> = locs.iter().map(|l| x.t.smt_ref(l.1)).collect();
        match solver.model(&text, &names)? {
            (Sat::No, _) => return Ok(Answer::Same),
            (Sat::Yes, m) => {
                let val =
                    |((loc, _), n): (&(Loc, T), &String)| Val { loc: *loc, value: m.get(n).copied().unwrap_or(0) };
                return Ok(Answer::Different(locs.iter().zip(&names).map(val).collect()));
            }
            (Sat::Unknown, _) => {}
        }
    }
    Ok(Answer::Unknown)
}

/// An equal expression in the normal form for mixed arithmetic ([`crate::mba`]), if it has at most `limit` nodes. Of
/// two equal expressions of linear mixed arithmetic in up to six variables both give the same.
pub fn normal(e: &Expr, limit: u64) -> Result<Option<Expr>, Error> {
    checked(e)?;
    let mut x = Exprs::default();
    // The order of a sum follows the numbers of its variables, so these must not depend on the expression.
    let mut locs = std::collections::BTreeSet::new();
    e.visit(&mut |e| {
        if let Expr::Loc(l) = e {
            locs.insert(*l);
        }
    });
    for l in locs {
        x.term(&Expr::Loc(l));
    }
    let t = x.term(e);
    let t = x.form.form(&mut x.t, t);
    Ok(x.back(t, limit))
}

#[cfg(test)]
mod tests {
    use super::*;
    use firefly_ir::interp::State;
    use firefly_ir::text::parse_expr;

    fn e(s: &str, w: u8) -> Expr {
        parse_expr(s, w).unwrap()
    }

    #[test]
    fn answers() {
        let s = Solver::default();
        let same = |a, b, w| compare(&e(a, w), &e(b, w), &s).unwrap();
        assert_eq!(same("rax * (rax + 1) & 1", "0", 64), Answer::Same);
        assert_eq!(same("(rax * rax) & 3 != 2:64", "1", 1), Answer::Same);
        assert_eq!(same("7 * rcx * rcx - 1 == rax * rax", "0", 1), Answer::Same);
        assert_eq!(same("mem32[rax + 4]", "mem64[rax][63:32]", 32), Answer::Same);
        // The fault condition of a division, unsigned and signed.
        let q = "cat(0:32, rax[31:0]) /u zx64(rcx[31:0])";
        let ok = format!("({q}) == zx64(({q})[31:0])");
        assert_eq!(same(&ok, "rcx[31:0] != 0", 1), Answer::Same);
        let q = "cat((sx64(rax[31:0]))[63:32], rax[31:0]) /s sx64(rcx[31:0])";
        let ok = format!("(rcx[31:0] != 0) & (({q}) == sx64(({q})[31:0]))");
        assert_eq!(
            same(&ok, "(rcx[31:0] != 0) & ~((rax[31:0] == 0x80000000) & (rcx[31:0] == 0xffffffff))", 1),
            Answer::Same
        );
        let Answer::Different(v) = same("rax + 5", "rax | 5", 64) else { panic!() };
        let mut st = State::default();
        v.iter().for_each(|v| st.set(v.loc, v.value));
        assert_ne!(st.eval(&e("rax + 5", 64)), st.eval(&e("rax | 5", 64)));
        assert!(compare(&e("rax", 64), &e("1:8", 8), &s).is_err());
    }

    #[test]
    fn normal_forms() {
        let n = |s: &str| normal(&e(s, 64), 1000).unwrap().unwrap();
        assert_eq!(n("(rax ^ rcx) + 2 * (rax & rcx)"), n("rcx + rax"));
        assert_eq!(n("(rax | rcx) - (~rax & rcx)"), e("rax", 64));
        assert_eq!(n("(rax ^ 0x5a5a) + 2 * (rax & 0x5a5a)"), e("rax + 0x5a5a", 64));
        assert_eq!(normal(&e("mem8[rax] ^ mem8[rcx]", 8), 2).unwrap(), None);
    }
}
