//! What remains of a proof: the functions, the proof, and every question with its answer.
//!
//! A certificate can be checked in two ways. [`Certificate::recheck`] asks a solver every question again and needs
//! nothing else, not even this program: `z3 file.smt2` has to print `unsat` for each file. That the questions are
//! the right ones is checked by [`Certificate::verify`], which makes them anew from the functions and the proof.

use std::collections::{BTreeMap, BTreeSet};

use firefly_ir::{Abi, Expr, Function, Loc, Stmt, text};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};

use crate::bounded::Bound;
use crate::kernel::{Claim, Extra, Goal, Kernel, Obligation, Refusal, To, check_shape, extras};
use crate::mba::Merge;
use crate::proof::{Call, How, Proof, Way};
use crate::solver::{Sat, Solver};
use crate::{Assumption, Error};

/// The version of the certificates that are made and read.
pub const VERSION: u32 = 2;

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
#[derive(Clone, Debug)]
pub struct Made {
    pub questions: Vec<Question>,
    /// Questions about what a proof can do without.
    pub extras: Vec<Beside>,
    pub assumptions: Vec<Assumption>,
    /// See [`Certificate::merges`]. Some may be there for questions only that stay open.
    merges: Vec<Question>,
    /// Those that the questions of the proof rest on.
    rests: BTreeSet<usize>,
    needs: Needs,
}

/// A question about what a proof can do without.
#[derive(Clone, Debug)]
pub struct Beside {
    pub claim: Claim,
    pub question: Question,
    /// The equations in [`Made::merges`] that it rests on.
    rests: BTreeSet<usize>,
}

/// The question whether a register is the same at a cut where a segment leads, see [`Cut::same`].
#[derive(Clone, Debug)]
pub struct Same {
    pub cut: usize,
    pub register: Loc,
    pub question: Question,
    /// As in [`Beside`].
    rests: BTreeSet<usize>,
}

impl Made {
    /// The questions and the equations that belong into a certificate if these claims stay open.
    pub fn close(self, open: &BTreeSet<Claim>) -> (Vec<Question>, Vec<Question>) {
        let (mut questions, mut rests) = (self.questions, self.rests);
        for b in self.extras.into_iter().filter(|b| !open.contains(&b.claim)) {
            questions.push(b.question);
            rests.extend(b.rests);
        }
        let merges = self.merges.into_iter().enumerate().filter(|(n, _)| rests.contains(n));
        (questions, merges.map(|m| m.1).collect())
    }
}

/// What the questions of all segments take for granted.
#[derive(Clone, Debug, Default)]
struct Needs {
    frame: bool,
    args: bool,
    aligned: bool,
    dead: bool,
    tests: bool,
    constants: BTreeSet<usize>,
    kept: BTreeSet<usize>,
}

/// Writes the questions of one segment.
struct Writer<'a, 'b> {
    k: Kernel<'a>,
    /// The cut where the segment begins.
    cut: usize,
    /// How the names of the equations begin.
    normal: &'static str,
    /// The equations that were written down, by their number in `merges`.
    merged: BTreeMap<Merge, usize>,
    merges: &'b mut Vec<Question>,
}

impl Writer<'_, '_> {
    /// Also returns which equations the question rests on.
    fn write(&mut self, name: String, o: &Obligation, goals: &[&Goal], how: How) -> (Question, BTreeSet<usize>) {
        let (cut, at) = (self.cut, self.k.proof.cuts[self.cut].at);
        let mut text = format!("; from nodes {} and {}: {}\n", at[0], at[1], o.what);
        for g in goals {
            text.push_str(&format!("; {}\n", g.what.replace(['\n', '\r'], " ")));
        }
        let asked = self.k.question(o, goals, how, Extra::default());
        text.push_str(&asked.text);
        let mut rests = BTreeSet::new();
        for (a, b) in asked.merges {
            let next = self.merged.len() + 1;
            let n = *self.merged.entry((a, b)).or_insert_with(|| {
                let name = format!("cut{cut}-{}{next}.smt2", self.normal);
                let what = "two terms have the same normal form".to_string();
                self.merges.push(Question { name, what, text: self.k.differ(a, b) });
                self.merges.len() - 1
            });
            rests.insert(n);
        }
        (Question { name, what: o.what.clone(), text }, rests)
    }

    /// What a proof can do without is asked in normal form: no search has found out in which way it is easiest.
    fn beside(&mut self, name: String, o: &Obligation) -> (Question, BTreeSet<usize>) {
        self.write(name, o, &o.goals.iter().collect::<Vec<_>>(), How { normal: true, ..How::default() })
    }
}

/// All questions of a proof, also those about what it can do without.
pub fn make(f: [&Function; 2], proof: &Proof, max_terms: usize) -> Result<Made, Refusal> {
    let mut made = questions(f, proof, max_terms, None)?;
    beside(f, proof, max_terms, None, &mut made)?;
    Ok(made)
}

/// The questions of a proof, or with a bound those of a check that is none.
pub fn questions(f: [&Function; 2], proof: &Proof, max_terms: usize, bound: Option<Bound>) -> Result<Made, Refusal> {
    check_shape(f, proof)?;
    let (mut questions, mut merges, mut needs) = (vec![], vec![], Needs::default());
    let mut rests = BTreeSet::new();
    for cut in 0..proof.cuts.len() {
        let mut k = Kernel::new(f, proof, max_terms).bounded(bound);
        let obligations = k.obligations(cut)?;
        let mut w = Writer { k, cut, normal: "normal", merged: BTreeMap::new(), merges: &mut merges };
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
                let (q, on) = w.write(name, o, goals, how);
                questions.push(q);
                rests.extend(on);
            }
        }
        needs.add(&mut w.k);
    }
    let assumptions = needs.named(f, proof);
    Ok(Made { questions, extras: vec![], assumptions, merges, rests, needs })
}

/// Adds the questions about what a proof can do without. Those about [`Cut::same`] come first and belong to the proof, as
/// the others rest on them.
pub fn beside(
    f: [&Function; 2],
    proof: &Proof,
    max_terms: usize,
    bound: Option<Bound>,
    made: &mut Made,
) -> Result<(), Refusal> {
    let aligned = made.needs.aligned;
    for cut in 0..proof.cuts.len() {
        let (mut w, same) = aside(f, proof, max_terms, bound, aligned, cut, &mut made.merges)?;
        for q in same {
            made.questions.push(q.question);
            made.rests.extend(q.rests);
        }
        for (n, o) in w.k.beside().iter().enumerate() {
            if let To::Extra(claim) = o.to {
                let (question, rests) = w.beside(format!("cut{cut}-beside{n}.smt2"), o);
                made.extras.push(Beside { claim, question, rests });
            }
        }
        made.needs.add(&mut w.k);
    }
    made.assumptions = made.needs.named(f, proof);
    Ok(())
}

/// The questions about [`Cut::same`] in the segment from one cut, for a proof whose own questions were made already.
pub fn alike(
    f: [&Function; 2],
    proof: &Proof,
    max_terms: usize,
    bound: Option<Bound>,
    made: &Made,
    cut: usize,
) -> Result<Vec<Same>, Refusal> {
    Ok(aside(f, proof, max_terms, bound, made.needs.aligned, cut, &mut vec![])?.1)
}

fn aside<'a, 'b>(
    f: [&'a Function; 2],
    proof: &'a Proof,
    max_terms: usize,
    bound: Option<Bound>,
    aligned: bool,
    cut: usize,
    merges: &'b mut Vec<Question>,
) -> Result<(Writer<'a, 'b>, Vec<Same>), Refusal> {
    let mut k = Kernel::new(f, proof, max_terms).bounded(bound).aside(aligned);
    k.obligations(cut)?;
    let obligations = k.alike();
    let mut w = Writer { k, cut, normal: "beside-normal", merged: BTreeMap::new(), merges };
    let mut same = vec![];
    for (n, o) in obligations.iter().enumerate() {
        if let To::Same(to, register) = o.to {
            let (question, rests) = w.beside(format!("cut{cut}-same{n}.smt2"), o);
            same.push(Same { cut: to, register, question, rests });
        }
    }
    Ok((w, same))
}

impl Needs {
    fn add(&mut self, k: &mut Kernel) {
        self.frame |= k.private;
        self.args |= k.private || k.own_args;
        self.aligned |= k.t.used_alignment;
        self.dead |= k.dead_stack;
        self.tests |= k.stack_tests;
        self.kept.append(&mut k.kept_args);
        self.constants.append(&mut k.constants);
    }

    fn named(&self, f: [&Function; 2], proof: &Proof) -> Vec<Assumption> {
        let mut out = vec![];
        if self.frame {
            out.push(Assumption::PrivateFrame);
        }
        if self.args && proof.args > 0 {
            out.push(Assumption::OwnArgs(proof.args));
        }
        if self.tests {
            out.push(Assumption::StackTests);
        }
        if self.aligned {
            out.push(Assumption::AlignedStack);
        }
        if !self.constants.is_empty() {
            let of = |k: &usize| proof.constants.get(*k).map(|c| (c.addr, c.bytes.len()));
            out.push(Assumption::Constants(self.constants.iter().filter_map(of).collect()));
        }
        if !proof.calls.is_empty() {
            out.push(Assumption::Callees);
        }
        if self.dead {
            out.push(Assumption::DeadStack);
        }
        let callee = |c: &Call| {
            let block = proof.covers[0].nodes[c.at[0]].block;
            match f[0].blocks[block].term.as_ref() {
                Some(firefly_ir::Term::Call(e, _)) => format!("the callee of bb{block} ({e})"),
                _ => format!("the callee of bb{block}"),
            }
        };
        if !self.kept.is_empty() {
            let named = self.kept.iter().filter_map(|n| proof.calls.get(*n)).map(callee).collect();
            out.push(Assumption::KeptArgs(named));
        }
        let more = |c: &Call| {
            Some(match c.args? {
                0 => callee(c),
                n => format!("{} beyond {n} bytes", callee(c)),
            })
        };
        let named: Vec<String> = proof.calls.iter().filter_map(more).collect();
        if !named.is_empty() {
            out.push(Assumption::NoStackArgs(named));
        }
        // If one of them has no hole, the proof has shown that the other reaches none.
        let holed = |f: &Function| f.blocks.iter().any(|b| b.term == Some(firefly_ir::Term::Trap(crate::HOLE)));
        if holed(f[0]) && holed(f[1]) {
            out.push(Assumption::NoHoles);
        }
        if f.iter().any(|f| touches_memory(f)) {
            out.push(Assumption::Memory);
        }
        out
    }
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
        if self.version != VERSION {
            return Err(Error::Input(format!("a certificate of version {}", self.version)));
        }
        let parse = |t: &str| text::parse(t).map_err(|e| Error::Input(format!("in the certificate: {e}")));
        let (a, b) = (parse(&self.original)?, parse(&self.candidate)?);
        let made = make([&a, &b], &self.proof, self.max_terms).map_err(|e| Error::Input(e.to_string()))?;
        // What the kernel does not ask about is plain, or it is no claim at all.
        if !self.open.iter().all(|c| made.extras.iter().any(|e| e.claim == *c)) {
            return Err(Error::Input("the certificate leaves something open that was not asked".into()));
        }
        let assumptions = with_open(a.abi, made.assumptions.clone(), &self.open);
        let (questions, merges) = made.close(&self.open);
        if questions != self.questions {
            return Err(Error::Input("the questions of the certificate are not those of the proof".into()));
        }
        if merges != self.merges {
            return Err(Error::Input("the normal forms of the certificate are not those of the proof".into()));
        }
        self.recheck(solver)?;
        Ok(assumptions)
    }

    /// SHA-256 of the certificate as JSON.
    pub fn hash(&self) -> Result<String, Error> {
        let json = serde_json::to_vec(self).map_err(|e| Error::Input(e.to_string()))?;
        Ok(Sha256::digest(json).iter().map(|b| format!("{b:02x}")).collect())
    }
}

/// Adds what was not shown.
pub fn with_open(abi: Abi, mut a: Vec<Assumption>, open: &BTreeSet<Claim>) -> Vec<Assumption> {
    let same: Vec<Loc> = extras(abi).into_iter().filter(|l| open.contains(&Claim::Same(*l))).collect();
    if !same.is_empty() {
        a.push(Assumption::NotCompared(same));
    }
    let (mut access, mut traps) = (vec![], vec![]);
    for c in open {
        match c {
            Claim::Args(n) => a.push(Assumption::SpentArgs(*n)),
            Claim::Access(b) => access.push(*b),
            Claim::Trap(c) => traps.push(*c),
            Claim::Same(_) | Claim::Stores => {}
        }
    }
    if !access.is_empty() {
        a.push(Assumption::MoreAccesses(access));
    }
    if open.contains(&Claim::Stores) {
        a.push(Assumption::OtherStores);
    }
    if !traps.is_empty() {
        a.push(Assumption::Traps(traps));
    }
    a
}
