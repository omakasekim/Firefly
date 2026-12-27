//! The one way for a rewrite into the database: what the prover says about it, with the assumptions that were
//! needed, and the certificates.

use std::collections::BTreeMap;
use std::sync::Arc;
use std::sync::atomic::AtomicBool;
use std::time::Instant;

use firefly_ir::{Function, Term, text};
use firefly_lift::Image;
use firefly_prove::{Certificate, Constant, Counterexample, Error, Solver, StackArgs, Verdict};
use firefly_simplify as simple;
use firefly_store::Level;

use crate::oracle::Z3;

#[derive(Clone, Debug)]
pub struct Settings {
    pub solver: Solver,
    /// For one function and one proposer, in milliseconds.
    pub total_ms: u64,
    pub runs: u32,
    /// How many bytes of arguments the functions of the sample take from the stack.
    pub callee_args: BTreeMap<u64, u32>,
    /// Where the bytes of read-only data come from, such as those of jump tables.
    pub image: Option<Arc<Image>>,
    pub cancel: Option<Arc<AtomicBool>>,
}

impl Default for Settings {
    fn default() -> Settings {
        let p = firefly_prove::Options::default();
        Settings {
            solver: p.solver,
            total_ms: p.total_ms,
            runs: p.runs,
            callee_args: BTreeMap::new(),
            image: None,
            cancel: None,
        }
    }
}

/// How much is compared. Each step that leaves something out names it as an assumption.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Strict {
    /// Also rdx and xmm0 at the return, and what lies on the stack at calls.
    Full,
    /// Of the results only rax.
    OneResult,
    /// And callees take no arguments from the stack.
    NoStackArguments,
}

/// What came out for a candidate.
#[derive(Clone, Debug)]
pub struct Judged {
    pub function: Function,
    /// `None`: it is wrong, or nothing at all could be found out.
    pub level: Option<Level>,
    pub assumptions: Vec<String>,
    /// The bound, or why there is no proof.
    pub limit: Option<String>,
    pub runs: u32,
    /// Each one leads from its original to its candidate; the first begins at the lifted function, and the last
    /// ends at this one.
    pub certificates: Vec<Certificate>,
    pub refuted: Option<Box<Counterexample>>,
    pub ms: u64,
}

impl Judged {
    pub fn word(&self) -> &'static str {
        match (&self.refuted, self.level) {
            (Some(_), _) => "refuted",
            (_, Some(l)) => l.word(),
            _ => "unknown",
        }
    }

    pub fn why(&self) -> String {
        match &self.refuted {
            Some(c) => c.difference.clone(),
            None => self.limit.clone().unwrap_or_default(),
        }
    }
}

/// The form of a function that new candidates are compared with first: it is smaller than the lifted one.
#[derive(Clone, Debug)]
pub struct Proven {
    pub function: Function,
    pub assumptions: Vec<String>,
    pub certificates: Vec<Certificate>,
}

fn has_calls(f: &Function) -> bool {
    f.blocks.iter().any(|b| matches!(b.term, Some(Term::Call(..))))
}

/// Whether every callee is known to take nothing from the stack.
fn no_stack_arguments(f: &Function, s: &Settings) -> bool {
    f.blocks.iter().all(|b| match &b.term {
        Some(Term::Call(firefly_ir::Expr::Const(_, a), _)) => s.callee_args.get(&(*a as u64)) == Some(&0),
        Some(Term::Call(..)) => false,
        _ => true,
    })
}

fn known_callees(f: &Function, s: &Settings) -> bool {
    f.blocks.iter().any(|b| match &b.term {
        Some(Term::Call(firefly_ir::Expr::Const(_, a), _)) => s.callee_args.contains_key(&(*a as u64)),
        _ => false,
    })
}

/// Bytes that are looked at from one address on.
const TABLE: usize = 1024;

/// The read-only data that two functions could be looking at.
fn constants(image: &Image, f: [&Function; 2]) -> Vec<Constant> {
    let mut out: Vec<Constant> = Vec::new();
    for addr in firefly_prove::concrete::bases(f).into_iter().filter(|a| !image.is_code(*a)).take(64) {
        // As much as there is up to the end of the memory that cannot change.
        let bytes = [TABLE, 256, 64, 16, 8, 4, 1].into_iter().find_map(|n| image.constant(addr, n));
        if let Some(bytes) = bytes
            && !out.iter().any(|c| c.holds(addr) && c.holds(addr.wrapping_add(bytes.len() as u64 - 1)))
        {
            out.push(Constant { addr, bytes });
        }
    }
    out
}

fn once(a: &Function, b: &Function, strict: Strict, ms: u64, s: &Settings) -> Result<Judged, Error> {
    let mut o = firefly_prove::Options {
        solver: s.solver.clone(),
        total_ms: ms,
        runs: s.runs,
        callee_args: s.callee_args.clone(),
        constants: s.image.as_ref().map(|i| constants(i, [a, b])).unwrap_or_default(),
        cancel: s.cancel.clone(),
        ..Default::default()
    };
    if strict != Strict::Full {
        o.outputs.clear();
    }
    if strict == Strict::NoStackArguments {
        o.stack_args = StackArgs::AssumeNone;
    }
    let r = firefly_prove::check(a, b, &o)?;
    let mut j = Judged {
        function: b.clone(),
        level: None,
        assumptions: vec![],
        limit: None,
        runs: r.tested.same,
        certificates: vec![],
        refuted: None,
        ms: r.ms,
    };
    // Without a proof the prover names no assumptions: these are the ones that the comparison itself made.
    let mut made = Vec::new();
    if strict != Strict::Full {
        made.push("of the results only rax was compared, not rdx and xmm0".to_string());
    }
    if strict == Strict::NoStackArguments {
        made.push("differences in what lies on the stack at calls were not counted".to_string());
    }
    match r.verdict {
        Verdict::Proven { assumptions, certificate } => {
            j.level = Some(Level::Proven);
            j.assumptions = assumptions.iter().map(ToString::to_string).collect();
            if known_callees(a, s) {
                j.assumptions
                    .push("functions of the sample take from the stack what their lifted code reads there".into());
            }
            j.certificates.push(*certificate);
        }
        Verdict::Refuted(c) => {
            j.refuted = Some(c);
        }
        Verdict::Bounded { limit, why, assumptions } => {
            j.level = Some(Level::Bounded);
            j.limit = Some(format!("{limit}; no proof for all: {why}"));
            j.assumptions = assumptions.iter().map(ToString::to_string).chain(made).collect();
        }
        Verdict::Unknown { why } => {
            // Runs that all took too long say nothing.
            j.level = (r.tested.same > 0).then_some(Level::Tested);
            j.limit = Some(why);
            j.assumptions = made;
        }
    }
    Ok(j)
}

/// The better of two results: the surer one, and the stricter one of equals.
fn better(old: Option<Judged>, new: Judged) -> Option<Judged> {
    let rank = |j: &Judged| j.level.map_or(9, |l| l as u8);
    match old {
        // Of two refutations the later one names what matters even when less is compared.
        Some(o) if rank(&o) <= rank(&new) && rank(&o) < 9 => Some(o),
        _ => Some(new),
    }
}

struct Budget(Instant, u64);

impl Budget {
    fn left(&self) -> u64 {
        self.1.saturating_sub(self.0.elapsed().as_millis() as u64)
    }
}

/// Compares a candidate that somebody proposed with the function.
pub fn judge(original: &Function, now: Option<&Proven>, candidate: &Function, s: &Settings) -> Result<Judged, Error> {
    let time = Budget(Instant::now(), s.total_ms);
    // The name and the address are not for a proposer to change.
    let candidate = Function { name: original.name.clone(), addr: original.addr, ..candidate.clone() };
    if let Some(p) = now {
        let mut j = once(&p.function, &candidate, Strict::Full, time.left() / 2, s)?;
        if j.level == Some(Level::Proven) {
            let mut all = p.assumptions.clone();
            all.extend(j.assumptions);
            j.assumptions = distinct(all);
            j.certificates.splice(0..0, p.certificates.iter().cloned());
            return Ok(j);
        }
        // Anything else is about the difference to a form that may itself differ in what nobody uses.
    }
    let mut best = None;
    for strict in [Strict::Full, Strict::OneResult, Strict::NoStackArguments] {
        if strict == Strict::NoStackArguments && !has_calls(original) {
            continue;
        }
        let left = time.left();
        if left < 500 && best.is_some() {
            break;
        }
        let j = once(original, &candidate, strict, left.max(1000), s)?;
        let done = j.level == Some(Level::Proven);
        best = better(best, j);
        if done {
            break;
        }
    }
    best.ok_or_else(|| Error::Input("nothing was compared".into()))
}

fn distinct(all: Vec<String>) -> Vec<String> {
    let mut out: Vec<String> = Vec::new();
    for a in all {
        if !out.contains(&a) {
            out.push(a);
        }
    }
    out
}

/// What the built-in simplifier made of a function.
#[derive(Clone, Debug)]
pub struct Built {
    pub judged: Judged,
    pub patterns: Vec<String>,
}

/// Simplifies a function without any model and checks the result. If the simplest form cannot be proven, forms
/// that differ less from the original are tried. `None`: there is nothing to simplify.
pub fn builtin(original: &Function, s: &Settings) -> Result<Option<Built>, Error> {
    let time = Budget(Instant::now(), s.total_ms);
    let solver = Solver { timeout_ms: s.solver.timeout_ms.min(2000), ..s.solver.clone() };
    let mut oracle = Z3::new(solver, s.total_ms / 4);
    let base = simple::Options { keep_stack_arguments: !no_stack_arguments(original, s), ..Default::default() };
    let one = simple::Options { returns_rdx: false, returns_xmm0: false, ..base.clone() };
    let steps = [
        (base, Strict::Full),
        (one.clone(), Strict::OneResult),
        (simple::Options { keep_stack_arguments: false, ..one.clone() }, Strict::NoStackArguments),
        (simple::Options { mba: false, unflatten: false, ..one.clone() }, Strict::OneResult),
        (simple::Options { mba: false, unflatten: false, promote_frame: false, ..one }, Strict::OneResult),
    ];
    let mut best: Option<Built> = None;
    let mut seen: Vec<(String, Strict)> = Vec::new();
    for (n, (options, strict)) in steps.into_iter().enumerate() {
        if strict == Strict::NoStackArguments && !has_calls(original) {
            continue;
        }
        let left = time.left();
        if left < 1000 && n > 0 {
            break;
        }
        let Some(o) = simple::simplify(original, &options, &mut oracle) else { continue };
        let key = (o.function.to_string(), strict);
        if seen.contains(&key) {
            continue;
        }
        seen.push(key);
        // The first try may not eat what the others need.
        let j = once(original, &o.function, strict, if n == 0 { left / 2 } else { left }, s)?;
        let done = j.level == Some(Level::Proven);
        let new = Built { judged: j, patterns: o.patterns.iter().map(|p| p.name().to_string()).collect() };
        let rank = |b: &Built| b.judged.level.map_or(9, |l| l as u8);
        if best.as_ref().is_none_or(|b| rank(&new) < rank(b)) {
            best = Some(new);
        }
        if done {
            break;
        }
    }
    // What nobody reads can be left out nearly always, and that alone makes a function much shorter.
    if best.as_ref().is_none_or(|b| b.judged.level != Some(Level::Proven))
        && let Some(f) = simple::sweep(original)
    {
        let j = once(original, &f, Strict::Full, time.left().max(5000), s)?;
        if j.level == Some(Level::Proven) {
            // The simpler form that has no proof is not lost sight of: its reason goes along.
            let why = best.and_then(|b| b.judged.limit);
            let limit = why.map(|w| format!("a much simpler form was made too, but has no proof: {w}"));
            let patterns = vec![simple::Pattern::DeadCode.name().to_string()];
            return Ok(Some(Built { judged: Judged { limit, ..j }, patterns }));
        }
    }
    Ok(best)
}

/// Checks again what a list of certificates is worth: that they lead from the one function to the other, that the
/// questions are the right ones, and that the solver still refutes each.
pub fn verify(original: &str, simplified: &str, certificates: &[Certificate], solver: &Solver) -> Result<(), String> {
    let same = |a: &str, b: &str| -> Result<bool, String> {
        let read = |t: &str| text::parse(t).map_err(|e| format!("a function cannot be read: {e}"));
        Ok(read(a)? == read(b)?)
    };
    let (Some(first), Some(last)) = (certificates.first(), certificates.last()) else {
        return Err("there is no certificate".into());
    };
    if !same(original, &first.original)? {
        return Err("the certificate is about another original".into());
    }
    if !same(simplified, &last.candidate)? {
        return Err("the certificate is about another simplified form".into());
    }
    for w in certificates.windows(2) {
        if !same(&w[0].candidate, &w[1].original)? {
            return Err("the certificates do not follow on each other".into());
        }
    }
    for c in certificates {
        c.verify(solver).map_err(|e| e.to_string())?;
    }
    Ok(())
}

/// The certificates as they are stored: one JSON list, and the questions with names that do not collide.
pub fn pack(certificates: &[Certificate]) -> Result<(String, Vec<(String, String)>), String> {
    let json = serde_json::to_string(certificates).map_err(|e| e.to_string())?;
    let mut files = Vec::new();
    for (n, c) in certificates.iter().enumerate() {
        for q in c.questions.iter().chain(&c.merges) {
            let head = if certificates.len() > 1 { format!("step{}-", n + 1) } else { String::new() };
            files.push((format!("{head}{}", q.name), format!("; {}\n{}", crate::text::short(&q.what, 300), q.text)));
        }
    }
    Ok((json, files))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn f(body: &str) -> Function {
        text::parse(&format!("fn f @ 0x1000 sysv {{\n{body}\n}}")).unwrap()
    }

    const RET: &str = "rsp = rsp + 8 ret mem64[rsp - 8]";

    #[test]
    fn levels() {
        let s = Settings::default();
        let a = f(&format!("bb0: rax = (rdi ^ rsi) + ((rdi & rsi) << 1) {RET}"));
        let j = judge(&a, None, &f(&format!("bb0: rax = rdi + rsi {RET}")), &s).unwrap();
        assert_eq!(j.level, Some(Level::Proven));
        let j2 = judge(&a, None, &f(&format!("bb0: rax = rdi - rsi {RET}")), &s).unwrap();
        assert_eq!((j2.level, j2.word()), (None, "refuted"));
        // Another name in the proposal changes nothing.
        let other = text::parse(&format!("fn evil @ 0x1 sysv {{ bb0: rax = rdi + rsi {RET} }}")).unwrap();
        assert_eq!(judge(&a, None, &other, &s).unwrap().function.name, "f");
    }

    #[test]
    fn what_is_not_compared_is_named() {
        let s = Settings::default();
        let a = f(&format!("bb0: rdx = 5 rax = rdi {RET}"));
        let j = judge(&a, None, &f(&format!("bb0: rax = rdi {RET}")), &s).unwrap();
        assert_eq!(j.level, Some(Level::Proven));
        assert!(j.assumptions.iter().any(|a| a.contains("rdx")), "{:?}", j.assumptions);
    }

    #[test]
    fn steps_follow_on_each_other() {
        let s = Settings::default();
        let a = f(&format!("bb0: rax = (rdi ^ rsi) + ((rdi & rsi) << 1) + 0 {RET}"));
        let b = f(&format!("bb0: rax = rsi + rdi {RET}"));
        let c = f(&format!("bb0: rax = rdi + rsi {RET}"));
        let j = judge(&a, None, &b, &s).unwrap();
        let p = Proven { function: b.clone(), assumptions: j.assumptions, certificates: j.certificates };
        let j = judge(&a, Some(&p), &c, &s).unwrap();
        assert_eq!(j.certificates.len(), 2);
        let text = |f: &Function| f.to_string();
        verify(&text(&a), &text(&c), &j.certificates, &s.solver).unwrap();
        // Neither another end, nor another beginning, nor a missing step passes.
        assert!(verify(&text(&a), &text(&b), &j.certificates, &s.solver).is_err());
        assert!(verify(&text(&b), &text(&c), &j.certificates, &s.solver).is_err());
        assert!(verify(&text(&a), &text(&c), &j.certificates[1..], &s.solver).is_err());
        assert!(verify(&text(&a), &text(&c), &[], &s.solver).is_err());
        let names: Vec<String> = pack(&j.certificates).unwrap().1.into_iter().map(|q| q.0).collect();
        assert_eq!(names.iter().collect::<std::collections::BTreeSet<_>>().len(), names.len(), "{names:?}");
    }

    #[test]
    fn the_built_in_simplifier_goes_through_the_same_check() {
        let s = Settings::default();
        let a = f(&format!(
            "bb0: t0:32 = rdi[31:0] if (t0:32 * (t0:32 + 1) & 1) == 0 goto bb1 else bb2
             bb1: rax = zx64((t0:32 | rsi[31:0]) + (t0:32 & rsi[31:0])) {RET}
             bb2: rax = 0 {RET}"
        ));
        let b = builtin(&a, &s).unwrap().unwrap();
        assert_eq!(b.judged.level, Some(Level::Proven));
        assert_eq!(b.judged.function.blocks.len(), 1);
        assert!(builtin(&f(&format!("bb0: rax = rdi {RET}")), &s).unwrap().is_none());
    }
}
