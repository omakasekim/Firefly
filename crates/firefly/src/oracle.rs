//! Asks the solver whether a branch always goes one way.

use std::collections::BTreeMap;

use firefly_ir::{Expr, Loc};
use firefly_prove::Solver;
use firefly_prove::solver::{Clock, Sat};
use firefly_prove::term::{T, Terms};
use firefly_simplify::Oracle;

/// An expression with more nodes than this is not asked about.
const NODES: usize = 4000;

pub struct Z3 {
    solver: Solver,
    /// For all questions together.
    clock: Clock,
    pub questions: u32,
}

impl Z3 {
    /// `solver.timeout_ms` counts for each question, `total_ms` for all.
    pub fn new(solver: Solver, total_ms: u64) -> Z3 {
        Z3 { solver, clock: Clock::new(total_ms), questions: 0 }
    }
}

struct Reader {
    terms: Terms,
    vars: BTreeMap<Loc, T>,
    memory: T,
}

impl Reader {
    fn read(&mut self, e: &Expr) -> T {
        match e {
            Expr::Const(w, c) => self.terms.int(*w, *c),
            Expr::Loc(l) => match self.vars.get(l) {
                Some(t) => *t,
                None => {
                    let t = self.terms.var(l.width(), &l.to_string(), false);
                    self.vars.insert(*l, t);
                    t
                }
            },
            Expr::Load(n, a) => {
                let a = self.read(a);
                self.terms.load(self.memory, a, *n, false)
            }
            Expr::Un(op, a) => {
                let a = self.read(a);
                self.terms.un(*op, a)
            }
            Expr::Bin(op, a, b) => {
                let (a, b) = (self.read(a), self.read(b));
                self.terms.bin(*op, a, b)
            }
            Expr::Cmp(op, a, b) => {
                let (a, b) = (self.read(a), self.read(b));
                self.terms.cmp(*op, a, b)
            }
            Expr::Ite(c, a, b) => {
                let (c, a, b) = (self.read(c), self.read(a), self.read(b));
                self.terms.ite(c, a, b)
            }
            Expr::Zext(w, a) => {
                let a = self.read(a);
                self.terms.zext(*w, a)
            }
            Expr::Sext(w, a) => {
                let a = self.read(a);
                self.terms.sext(*w, a)
            }
            Expr::Extract(hi, lo, a) => {
                let a = self.read(a);
                self.terms.extract(*hi, *lo, a)
            }
            Expr::Concat(a, b) => {
                let (a, b) = (self.read(a), self.read(b));
                self.terms.concat(a, b)
            }
        }
    }
}

impl Oracle for Z3 {
    fn always(&mut self, assumptions: &[Expr], condition: &Expr) -> Option<bool> {
        let mut nodes = 0;
        assumptions.iter().chain([condition]).for_each(|e| e.visit(&mut |_| nodes += 1));
        if nodes > NODES {
            return None;
        }
        let mut terms = Terms::new(false);
        let memory = terms.mem("memory");
        let mut r = Reader { terms, vars: BTreeMap::new(), memory };
        let given: Vec<T> = assumptions.iter().map(|e| r.read(e)).collect();
        let c = r.read(condition);
        if let Some(v) = r.terms.as_int(c) {
            return Some(v == 1);
        }
        for value in [true, false] {
            if self.clock.over() {
                return None;
            }
            let mut text = String::from("(set-logic QF_ABV)\n");
            let roots: Vec<T> = given.iter().copied().chain([c]).collect();
            r.terms.smt(&roots, &mut text);
            for g in &given {
                text += &format!("(assert (= {} #b1))\n", r.terms.smt_ref(*g));
            }
            text += &format!("(assert (= {} #b{}))\n(check-sat)\n", r.terms.smt_ref(c), u8::from(!value));
            self.questions += 1;
            match self.solver.check(&text) {
                Ok(Sat::No) => return Some(value),
                Ok(Sat::Yes) => {}
                // Hard for one side is hard for the other.
                Ok(Sat::Unknown) | Err(_) => return None,
            }
        }
        None
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use firefly_ir::text::parse_expr;

    #[test]
    fn predicates() {
        let mut z = Z3::new(Solver::default(), 60_000);
        let mut ask = |given: &[&str], c: &str| {
            let e = |t: &str| parse_expr(t, 1).unwrap();
            let given: Vec<Expr> = given.iter().map(|t| e(t)).collect();
            z.always(&given, &e(c))
        };
        // 7 y^2 - 1 is never a square.
        assert_eq!(ask(&[], "t0:32 * t0:32 * 7 - 1 == t1:32 * t1:32"), Some(false));
        assert_eq!(ask(&[], "(t0:32 | 1) != 0"), Some(true));
        assert_eq!(ask(&[], "t0:32 <u 5"), None);
        assert_eq!(ask(&["t0:32 <u 3"], "t0:32 <u 5"), Some(true));
        assert_eq!(ask(&["t0:32 >u 9"], "t0:32 <u 5"), Some(false));
        assert_eq!(ask(&[], "mem8[rdi] == mem8[rdi]"), Some(true));
        assert_eq!(ask(&[], "mem8[rdi] == mem8[rsi]"), None);
    }
}
