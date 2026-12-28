//! The simplifier that needs no model, together with the check: it looks for the simplest form that can be proven.

use std::time::Instant;

use firefly_ir::Function;
use firefly_prove::{Error, Solver};
use firefly_simplify as simple;
use firefly_store::Level;

use crate::gate::{Budget, Judged, Settings, Strict, distinct, has_calls, no_stack_arguments, once};
use crate::oracle::Z3;
use crate::text::count;

/// What the built-in simplifier made of a function.
#[derive(Clone, Debug)]
pub struct Built {
    pub judged: Judged,
    pub patterns: Vec<String>,
    /// Forms that were shown to be wrong on the way. Each is a mistake of the simplifier that the check caught, and is
    /// not to be passed over in silence.
    pub wrong: Vec<Judged>,
}

/// Milliseconds that each form of the last resort gets, also if the time is over: without one of them a function stays as it
/// was lifted.
const LAST_MS: u64 = 10_000;

fn proven(j: &Judged) -> bool {
    j.level == Some(Level::Proven)
}

fn names(patterns: impl IntoIterator<Item = simple::Pattern>) -> Vec<String> {
    patterns.into_iter().map(|p| p.name().to_string()).collect()
}

/// Simplifies a function and checks the result. If the simplest form cannot be proven, it is reached in small steps, or
/// forms that differ less from the original are tried, in the end one in which every block does what it did. `None`: there
/// is nothing to simplify.
pub fn builtin(original: &Function, s: &Settings) -> Result<Option<Built>, Error> {
    let time = Budget(Instant::now(), s.total_ms);
    let solver = Solver { timeout_ms: s.solver.timeout_ms.min(2000), ..s.solver.clone() };
    let mut oracle = Z3::new(solver, s.total_ms / 4);
    let base = simple::Options { keep_stack_arguments: !no_stack_arguments(original, s), ..Default::default() };
    let one = simple::Options { returns_rdx: false, returns_xmm0: false, ..base.clone() };
    let forms = [
        (base, Strict::Full),
        (one.clone(), Strict::OneResult),
        (simple::Options { keep_stack_arguments: false, ..one.clone() }, Strict::NoStackArguments),
        (simple::Options { mba: false, unflatten: false, ..one.clone() }, Strict::OneResult),
        (simple::Options { mba: false, unflatten: false, promote_frame: false, ..one }, Strict::OneResult),
    ];
    let mut best: Option<Built> = None;
    let mut wrong = Vec::new();
    // Proven, but with some expressions as they were.
    let mut partly: Option<Built> = None;
    let mut stepped = false;
    let mut seen: Vec<(String, Strict)> = Vec::new();
    for (n, (options, strict)) in forms.into_iter().enumerate() {
        if strict == Strict::NoStackArguments && !has_calls(original) {
            continue;
        }
        if n > 0 && (time.left() < 1000 || partly.is_some()) {
            break;
        }
        let Some(o) = simple::simplify(original, &options, &mut oracle) else { continue };
        let key = (o.function.to_string(), strict);
        if seen.contains(&key) {
            continue;
        }
        seen.push(key);
        // Layers of mixed expressions are more than a solver can see through at once.
        if o.patterns.contains(&simple::Pattern::Mba) && !stepped {
            stepped = true;
            match in_steps(original, s, &time, &mut oracle)? {
                Some((b, true)) => return Ok(Some(b)),
                other => partly = other.map(|b| b.0),
            }
        }
        // The first try may not eat what the others need.
        let left = if n == 0 { time.left() / 2 } else { time.left() };
        let j = once(original, &o.function, strict, left, s)?;
        if j.refuted.is_some() {
            wrong.push(j.clone());
        }
        let done = proven(&j);
        let new = Built { judged: j, patterns: names(o.patterns), wrong: vec![] };
        let rank = |b: &Built| b.judged.level.map_or(9, |l| l as u8);
        if best.as_ref().is_none_or(|b| rank(&new) < rank(b)) {
            best = Some(new);
        }
        if done {
            break;
        }
    }
    if best.as_ref().is_none_or(|b| !proven(&b.judged)) {
        if let Some(mut b) = partly {
            b.wrong.extend(wrong);
            return Ok(Some(b));
        }
        // What can be said in fewer words inside of a block, or at least what nobody reads, can be proven nearly always, and
        // makes a function much shorter.
        for f in [simple::local(original), simple::sweep(original)].into_iter().flatten() {
            let j = once(original, &f, Strict::Full, time.left().max(LAST_MS), s)?;
            if proven(&j) {
                // The simpler form that has no proof is not lost sight of: its reason goes along.
                let why = best.and_then(|b| b.judged.limit);
                let limit = why.map(|w| format!("a much simpler form was made too, but has no proof: {w}"));
                let patterns = names([simple::Pattern::DeadCode]);
                return Ok(Some(Built { judged: Judged { limit, ..j }, patterns, wrong }));
            }
            wrong.extend(j.refuted.is_some().then_some(j));
        }
    }
    Ok(best.map(|b| Built { wrong, ..b }))
}

/// Links from one form of a function to the next, each with a certificate.
struct Chain<'a> {
    settings: &'a Settings,
    strict: Strict,
    now: Judged,
    wrong: Vec<Judged>,
}

impl Chain<'_> {
    /// Goes on to this form, if it can be proven to be the same as the last one.
    fn link(&mut self, to: &Function, ms: u64) -> Result<bool, Error> {
        if to.blocks == self.now.function.blocks {
            return Ok(true);
        }
        let j = once(&self.now.function, to, self.strict, ms, self.settings)?;
        if !proven(&j) {
            if j.refuted.is_some() {
                self.wrong.push(j);
            }
            return Ok(false);
        }
        self.now.function = j.function;
        self.now.assumptions = distinct(self.now.assumptions.drain(..).chain(j.assumptions).collect());
        self.now.runs = self.now.runs.min(j.runs);
        self.now.ms += j.ms;
        self.now.certificates.extend(j.certificates);
        Ok(true)
    }
}

/// How many expressions are shortened at once in the beginning.
const STEP: usize = 4;

/// Takes away what hides the expressions first, then shortens these a few at a time. What cannot be proven even alone is
/// left as it is; the second result says whether nothing was. `None`: not even the first step has a proof.
fn in_steps(original: &Function, s: &Settings, time: &Budget, oracle: &mut Z3) -> Result<Option<(Built, bool)>, Error> {
    let base = simple::Options { keep_stack_arguments: !no_stack_arguments(original, s), ..Default::default() };
    let mut wrong = Vec::new();
    let mut start = None;
    for strict in [Strict::Full, Strict::OneResult] {
        let all = strict == Strict::Full;
        let options = simple::Options { returns_rdx: all, returns_xmm0: all, ..base.clone() };
        let plain = simple::Options { mba: false, ..options.clone() };
        let (function, patterns) = match simple::simplify(original, &plain, oracle) {
            Some(o) => (o.function, o.patterns),
            None => (original.clone(), Default::default()),
        };
        let j = once(original, &function, strict, (time.left() / 4).max(500), s)?;
        if proven(&j) {
            start = Some((options, patterns, strict, j));
            break;
        }
        wrong.extend(j.refuted.is_some().then_some(j));
    }
    let Some((options, mut patterns, strict, now)) = start else { return Ok(None) };
    let first = now.function.clone();
    let mut chain = Chain { settings: s, strict, now, wrong };
    let mut some = simple::Portion { below: usize::MAX, ..Default::default() };
    let Some((_, mut all)) = simple::shorten_some(&first, &options, &some) else { return Ok(None) };
    // More at once after a success, fewer after a failure.
    let (mut done, mut step) = (0, STEP);
    while done < all && time.left() > 500 {
        step = step.min(all - done);
        some.below = done + step;
        let Some((f, met)) = simple::shorten_some(&first, &options, &some) else { break };
        // What is left out changes what comes after it.
        all = met;
        if chain.link(&f, (time.left() / 4).clamp(500, if step == 1 { 10_000 } else { 5_000 }))? {
            patterns.insert(simple::Pattern::Mba);
            done += step;
            step *= 2;
        } else if step > 1 {
            step = step.div_ceil(2);
        } else {
            some.skip.insert(done);
            done += 1;
        }
    }
    let left = some.skip.len() + all.saturating_sub(done);
    // Shorter conditions may decide branches, and shorter addresses may be recognised.
    let rest = simple::Options { mba: left == 0, ..options };
    if time.left() > 500
        && let Some(o) = simple::simplify(&chain.now.function, &rest, oracle)
        && chain.link(&o.function, time.left())?
    {
        patterns.extend(o.patterns);
    }
    let mut judged = chain.now;
    if left > 0 {
        judged.limit =
            Some(format!("{} could be shorter, but there was no proof of that in time", count(left, "expression")));
    }
    Ok(Some((Built { judged, patterns: names(patterns), wrong: chain.wrong }, left == 0)))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::gate::verify;
    use firefly_ir::text;

    fn f(body: &str) -> Function {
        text::parse(&format!("fn f @ 0x1000 sysv {{\n{body}\n}}")).unwrap()
    }

    const RET: &str = "rsp = rsp + 8 ret mem64[rsp - 8]";

    #[test]
    fn the_result_goes_through_the_same_check() {
        let s = Settings::default();
        let a = f(&format!(
            "bb0: t0:32 = rdi[31:0] if (t0:32 * (t0:32 + 1) & 1) == 0 goto bb1 else bb2
             bb1: rax = zx64((t0:32 | rsi[31:0]) + (t0:32 & rsi[31:0])) {RET}
             bb2: rax = 0 {RET}"
        ));
        let b = builtin(&a, &s).unwrap().unwrap();
        assert_eq!(b.judged.level, Some(Level::Proven));
        assert_eq!(b.judged.function.blocks.len(), 1);
        assert!(b.wrong.is_empty());
        assert!(builtin(&f(&format!("bb0: rax = rdi {RET}")), &s).unwrap().is_none());
    }

    /// Without time for the simplest form there is still one that reads well.
    #[test]
    fn a_form_for_which_there_is_always_time() {
        let a = f(&format!(
            "bb0: mem64[rsp - 0x10] = 0 goto bb1
             bb1: rax = mem64[rsp - 0x10] rcx = rdi t0:64 = rax - rcx sf = t0:64[63:63]
                  of = ((rax ^ rcx) & (rax ^ t0:64))[63:63] goto bb2
             bb2: if sf == of goto bb4 else bb3
             bb3: rax = mem64[rsp - 0x10] rax = rax + 1 mem64[rsp - 0x10] = rax goto bb1
             bb4: rax = mem64[rsp - 0x10] {RET}"
        ));
        let s = Settings { total_ms: 1, ..Settings::default() };
        let b = builtin(&a, &s).unwrap().unwrap();
        let text = b.judged.function.to_string();
        assert_eq!(b.judged.level, Some(Level::Proven), "{:?}", b.judged);
        assert!(b.judged.limit.is_some_and(|l| l.contains("a much simpler form was made too")) && b.wrong.is_empty());
        assert!(text.contains("if rdi <=s ") && text.contains("mem64[rsp - 0x10] = "), "{text}");
    }

    /// Three layers of `x + y` and `x ^ y` written with other operations, each with a shift between them. As one
    /// question that takes a solver more than a minute.
    #[test]
    fn layers_come_off_in_steps() {
        let s = Settings::default();
        let a = f(&format!(
            "bb0: t0:32 = (rdi[31:0] | rsi[31:0]) - (rdi[31:0] & rsi[31:0])
                  t1:32 = ((t0:32 << 6) | (t0:32 >>u 2)) - ((t0:32 << 6) & (t0:32 >>u 2))
                  t2:32 = (t0:32 ^ t1:32) + ((t0:32 & t1:32) << 1)
                  t3:32 = ((t2:32 >>u 7) | rsi[31:0]) - ((t2:32 >>u 7) & rsi[31:0])
                  t4:32 = (t2:32 ^ t3:32) - ((~t2:32 & t3:32) << 1)
                  rax = zx64(t4:32) {RET}"
        ));
        let b = builtin(&a, &s).unwrap().unwrap();
        assert_eq!((b.judged.level, &b.judged.limit), (Some(Level::Proven), &None));
        assert!(b.patterns.contains(&"mba".to_string()));
        let (before, after) = (simple::size(&a).nodes, simple::size(&b.judged.function).nodes);
        assert!(after * 2 < before, "{before} to {after}: {}", b.judged.function);
        verify(&a.to_string(), &b.judged.function.to_string(), &b.judged.certificates, &s.solver)
            .unwrap()
            .check(&b.judged.assumptions, None)
            .unwrap();
    }
}
