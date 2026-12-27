//! What remains of a proof: the functions, the proof, and every question with its answer.
//!
//! A certificate can be checked in two ways. [`Certificate::recheck`] asks a solver every question again and needs
//! nothing else, not even this program: `z3 file.smt2` has to print `unsat` for each file. That the questions are
//! the right ones is checked by [`Certificate::verify`], which makes them anew from the functions and the proof.

use std::collections::BTreeSet;

use firefly_ir::{Function, text};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};

use crate::bounded::Bound;
use crate::kernel::{Claim, Extra, Kernel, Refusal, To, check_shape};
use crate::proof::{Call, How, Proof, Way};
use crate::solver::{Sat, Solver};
use crate::{Assumption, Error};
use firefly_ir::{Expr, Loc, Stmt};

/// One question. The answer has to be `unsat`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Question {
    pub name: String,
    /// What follows from the answer.
    pub what: String,
    pub text: String,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Certificate {
    pub version: u32,
    /// Both functions in the text form.
    pub original: String,
    pub candidate: String,
    pub proof: Proof,
    /// What was not shown. The result says so.
    pub open: BTreeSet<Claim>,
    pub questions: Vec<Question>,
    /// Equations that the normal form for mixed arithmetic decided and that some of the questions rest on. A solver
    /// would answer these with `unsat` too, but often not in any reasonable time.
    pub merges: Vec<Question>,
    pub solver: String,
    pub max_terms: usize,
}

/// The questions of a proof, and what it assumes.
#[derive(Debug)]
pub struct Made {
    pub questions: Vec<Question>,
    /// Questions about what a proof can do without.
    pub extras: Vec<(Claim, Question)>,
    pub assumptions: Vec<Assumption>,
    /// See [`Certificate::merges`].
    pub merges: Vec<Question>,
}

pub fn make(f: [&Function; 2], proof: &Proof, max_terms: usize) -> Result<Made, Refusal> {
    questions(f, proof, max_terms, None)
}

/// The questions of a proof, or with a bound those of a check that is none.
pub fn questions(f: [&Function; 2], proof: &Proof, max_terms: usize, bound: Option<Bound>) -> Result<Made, Refusal> {
    check_shape(f, proof)?;
    let mut made = Made { questions: vec![], extras: vec![], assumptions: vec![], merges: vec![] };
    let (mut frame, mut args, mut aligned, mut dead, mut tests) = (false, false, false, false, false);
    let (mut constants, mut kept) = (BTreeSet::new(), BTreeSet::new());
    for cut in 0..proof.cuts.len() {
        let mut k = Kernel::new(f, proof, max_terms).bounded(bound);
        let mut obligations = k.obligations(cut)?;
        obligations.extend(k.accesses()?);
        let mut merged = BTreeSet::new();
        for (n, o) in obligations.iter().enumerate() {
            let how = |goal: Option<usize>| {
                let mine = |w: &&Way| (w.cut, w.question, w.goal) == (cut, n, goal);
                proof.ways.iter().find(mine).map_or(How::default(), |w| w.how)
            };
            let split = proof.ways.iter().any(|w| (w.cut, w.question) == (cut, n) && w.goal.is_some());
            let all: Vec<_> = o.goals.iter().collect();
            let parts: Vec<(String, &[_], How)> = if split {
                all.chunks(1).enumerate().map(|(k, g)| (format!("cut{cut}-{n}-{k}.smt2"), g, how(Some(k)))).collect()
            } else {
                vec![(format!("cut{cut}-{n}.smt2"), &all[..], how(None))]
            };
            for (name, goals, how) in parts {
                let at = proof.cuts[cut].at;
                let mut text = format!("; from nodes {} and {}: {}\n", at[0], at[1], o.what);
                for g in goals {
                    text.push_str(&format!("; {}\n", g.what.replace(['\n', '\r'], " ")));
                }
                let asked = k.question(o, goals, how, Extra::default());
                text.push_str(&asked.text);
                for (a, b) in asked.merges {
                    if merged.insert((a, b)) {
                        let name = format!("cut{cut}-normal{}.smt2", merged.len());
                        let what = "two terms have the same normal form".to_string();
                        made.merges.push(Question { name, what, text: k.differ(a, b) });
                    }
                }
                let q = Question { name, what: o.what.clone(), text };
                match o.to {
                    To::Extra(c) => made.extras.push((c, q)),
                    _ => made.questions.push(q),
                }
            }
        }
        frame |= k.private;
        args |= k.private || k.own_args;
        aligned |= k.t.used_alignment;
        dead |= k.dead_stack;
        tests |= k.stack_tests;
        kept.append(&mut k.kept_args);
        constants.append(&mut k.constants);
    }
    if frame {
        made.assumptions.push(Assumption::PrivateFrame);
    }
    if args && proof.args > 0 {
        made.assumptions.push(Assumption::OwnArgs(proof.args));
    }
    if tests {
        made.assumptions.push(Assumption::StackTests);
    }
    if aligned {
        made.assumptions.push(Assumption::AlignedStack);
    }
    if !constants.is_empty() {
        let of = |k: &usize| proof.constants.get(*k).map(|c| (c.addr, c.bytes.len()));
        made.assumptions.push(Assumption::Constants(constants.iter().filter_map(of).collect()));
    }
    if !proof.calls.is_empty() {
        made.assumptions.push(Assumption::Callees);
    }
    if dead {
        made.assumptions.push(Assumption::DeadStack);
    }
    let callee = |c: &Call| {
        let block = proof.covers[0].nodes[c.at[0]].block;
        match f[0].blocks[block].term.as_ref() {
            Some(firefly_ir::Term::Call(e, _)) => format!("the callee of bb{block} ({e})"),
            _ => format!("the callee of bb{block}"),
        }
    };
    if !kept.is_empty() {
        let named = kept.iter().filter_map(|n| proof.calls.get(*n)).map(callee).collect();
        made.assumptions.push(Assumption::KeptArgs(named));
    }
    let more = |c: &Call| {
        Some(match c.args? {
            0 => callee(c),
            n => format!("{} beyond {n} bytes", callee(c)),
        })
    };
    let named: Vec<String> = proof.calls.iter().filter_map(more).collect();
    if !named.is_empty() {
        made.assumptions.push(Assumption::NoStackArgs(named));
    }
    // If one of them has no hole, the proof has shown that the other reaches none.
    let holed = |f: &Function| f.blocks.iter().any(|b| b.term == Some(firefly_ir::Term::Trap(crate::HOLE)));
    if holed(f[0]) && holed(f[1]) {
        made.assumptions.push(Assumption::NoHoles);
    }
    if f.iter().any(|f| touches_memory(f)) {
        made.assumptions.push(Assumption::Memory);
    }
    Ok(made)
}

fn touches_memory(f: &Function) -> bool {
    let loads = |e: &Expr| {
        let mut yes = false;
        e.visit(&mut |e| yes |= matches!(e, Expr::Load(..)));
        yes
    };
    f.blocks.iter().flat_map(|b| &b.stmts).any(|s| match s {
        Stmt::Store { .. } => true,
        Stmt::Set(_, e) => loads(e),
        Stmt::Havoc(_) => false,
    })
}

impl Certificate {
    /// Asks a solver every question again. `Err` names the first that is not answered with `unsat`.
    pub fn recheck(&self, solver: &Solver) -> Result<(), Error> {
        for q in &self.questions {
            match solver.check(&q.text)? {
                Sat::No => {}
                Sat::Yes => return Err(Error::Input(format!("{} is refuted: {}", q.name, q.what))),
                Sat::Unknown => return Err(Error::Solver(format!("{} has no answer in time", q.name))),
            }
        }
        Ok(())
    }

    /// Asks a solver about the equations that the normal form decided. Returns the names of those that it does not
    /// confirm in time. An equation that it refutes is an error.
    pub fn recheck_merges(&self, solver: &Solver) -> Result<Vec<String>, Error> {
        let mut open = vec![];
        for q in &self.merges {
            match solver.check(&q.text)? {
                Sat::No => {}
                Sat::Yes => return Err(Error::Input(format!("{} is refuted: {}", q.name, q.what))),
                Sat::Unknown => open.push(q.name.clone()),
            }
        }
        Ok(open)
    }

    /// Makes the questions anew from the functions and the proof, compares them with those that are stored, and
    /// asks them. Returns the assumptions, which are made anew as well.
    pub fn verify(&self, solver: &Solver) -> Result<Vec<Assumption>, Error> {
        if self.version != 1 {
            return Err(Error::Input(format!("a certificate of version {}", self.version)));
        }
        let parse = |t: &str| text::parse(t).map_err(|e| Error::Input(format!("in the certificate: {e}")));
        let (a, b) = (parse(&self.original)?, parse(&self.candidate)?);
        let made = make([&a, &b], &self.proof, self.max_terms).map_err(|e| Error::Input(e.to_string()))?;
        // What the kernel does not ask about is plain, or it is no claim at all.
        if !self.open.iter().all(|c| made.extras.iter().any(|e| e.0 == *c)) {
            return Err(Error::Input("the certificate leaves something open that was not asked".into()));
        }
        let extras = made.extras.iter().filter(|(c, _)| !self.open.contains(c)).map(|e| &e.1);
        if !made.questions.iter().chain(extras).eq(&self.questions) {
            return Err(Error::Input("the questions of the certificate are not those of the proof".into()));
        }
        if made.merges != self.merges {
            return Err(Error::Input("the normal forms of the certificate are not those of the proof".into()));
        }
        self.recheck(solver)?;
        Ok(with_open(made.assumptions, &self.open))
    }

    /// SHA-256 of the certificate as JSON.
    pub fn hash(&self) -> Result<String, Error> {
        let json = serde_json::to_vec(self).map_err(|e| Error::Input(e.to_string()))?;
        Ok(Sha256::digest(json).iter().map(|b| format!("{b:02x}")).collect())
    }
}

/// Adds what was not shown.
pub fn with_open(mut a: Vec<Assumption>, open: &BTreeSet<Claim>) -> Vec<Assumption> {
    let same: Vec<Loc> = crate::kernel::extras().into_iter().filter(|l| open.contains(&Claim::Same(*l))).collect();
    let access: Vec<usize> =
        open.iter().filter_map(|c| if let Claim::Access(b) = c { Some(*b) } else { None }).collect();
    if !same.is_empty() {
        a.push(Assumption::NotCompared(same));
    }
    a.extend(open.iter().filter_map(|c| if let Claim::Args(n) = c { Some(Assumption::SpentArgs(*n)) } else { None }));
    if !access.is_empty() {
        a.push(Assumption::MoreAccesses(access));
    }
    a
}
