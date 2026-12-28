//! A proof is a claim of the search, and the kernel has to refuse it when it is false, whoever wrote it. Here proofs
//! of right candidates are changed at random and presented for wrong ones, and certificates are altered by hand.
//!
//! `FIREFLY_FORGERIES=3000 cargo test -p firefly-prove --release --test tampered` tries more of them, and
//! `FIREFLY_SEED` other ones.

mod common;

use common::oracle::difference;
use common::random::Rng;
use common::{ARRAY, f, options, proven};
use firefly_ir::{Function, Loc};
use firefly_prove::certificate::{Question, make};
use firefly_prove::kernel::Claim;
use firefly_prove::proof::{Call, Case, Cut, Def, Edge, Item, Op, Proof, Side, Value};
use firefly_prove::solver::Sat;
use firefly_prove::{Assumption, Certificate, Options, Solver, StackArgs, Verdict, check};
use serde_json::Value as Json;

fn number(name: &str, default: u64) -> u64 {
    std::env::var(name).ok().and_then(|v| v.parse().ok()).unwrap_or(default)
}

fn r(s: &str) -> String {
    s.replace("RET", "t9:64 = mem64[rsp]\n rsp = rsp + 8\n ret t9:64")
}

const SUM: &str = "bb0:\n rcx = 0\n rax = 0\n goto bb1\nbb1:\n if rcx <u zx64(rdi[3:0]) goto bb2 else bb3\nbb2:\n rax = rax + mem64[rsi + rcx * 8]\n mem64[rsi + rcx * 8] = rax\n rcx = rcx + 1\n goto bb1\nbb3:\n RET";
const CALLS: &str = "bb0:\n mem64[rsp - 8] = rbx\n rsp = rsp - 0x28\n rbx = rsi\n rdi = rdi + 5\n call 0x4000 then bb1\nbb1:\n rdi = rbx\n call 0x5000 then bb2\nbb2:\n rax = rax ^ rbx\n rsp = rsp + 0x28\n rbx = mem64[rsp - 8]\n RET";
/// What the original reads once is read by the other side each time.
const ONCE: &str = "bb0:\n mem64[rsp - 16] = rdx\n t0:64 = mem64[rsi + 8]\n rcx = 0\n rax = 0\n goto bb1\nbb1:\n if rcx <u zx64(rdi[3:0]) goto bb2 else bb3\nbb2:\n rax = rax * 3 + t0:64\n rcx = rcx + 1\n goto bb1\nbb3:\n rax = rax ^ mem64[rsp - 16]\n RET";
const EACH: &str = "bb0:\n mem64[rsp - 16] = rdx\n rcx = 0\n rax = 0\n goto bb1\nbb1:\n if rcx <u zx64(rdi[3:0]) goto bb2 else bb3\nbb2:\n rax = rax * 3 + mem64[rsi + 8]\n rcx = rcx + 1\n goto bb1\nbb3:\n rax = rax ^ mem64[rsp - 16]\n RET";
/// The callee gets the address of a local.
const LOCAL: &str = "bb0:\n rsp = rsp - 0x18\n mem64[rsp + 0x10] = rbx\n mem64[rsp + 8] = rdi\n rbx = rsi\n rdi = rsp + 8\n call 0x4000 then bb1\nbb1:\n rax = rax + mem64[rsp + 8] * 3 + rbx\n rbx = mem64[rsp + 0x10]\n rsp = rsp + 0x18\n RET";
const BRANCHES: &str = "bb0:\n t0:64 = rdi & 7\n mem64[rsp - 16] = t0:64\n if t0:64 == 5 goto bb1 else bb2\nbb1:\n rax = mem64[rsp - 16] + 3\n goto bb3\nbb2:\n rax = rdi * 3\n goto bb3\nbb3:\n mem32[rsi] = rax[31:0]\n RET";

/// Bytes one by one, and two at once with the last one behind the loop.
const BYTES: &str = "bb0:\n rcx = 0\n rax = 0\n goto bb1\nbb1:\n if rcx <u zx64(rsi[3:0]) goto bb2 else bb3\nbb2:\n rax = rax * 3 + zx64(mem8[rdi + rcx])\n rcx = rcx + 1\n goto bb1\nbb3:\n RET";
const PAIRS: &str = "bb0:\n rcx = 0\n rax = 0\n r8 = zx64(rsi[3:0])\n goto bb1\nbb1:\n if 2 <=u r8 - rcx goto bb2 else bb3\nbb2:\n rax = (rax * 3 + zx64(mem8[rdi + rcx])) * 3 + zx64(mem8[rdi + rcx + 1])\n rcx = rcx + 2\n goto bb1\nbb3:\n if rcx <u r8 goto bb4 else bb5\nbb4:\n rax = rax * 3 + zx64(mem8[rdi + rcx])\n rcx = rcx + 1\n goto bb3\nbb5:\n RET";

/// Words of a function, and what takes their place.
type Change = (&'static str, &'static str);

/// A function, a right candidate for it, and what is written differently in the wrong candidates.
fn cases() -> Vec<(&'static str, &'static str, Vec<Change>)> {
    vec![
        (
            SUM,
            SUM,
            vec![
                ("rcx = rcx + 1", "rcx = rcx + 2"),
                ("rcx = 0\n rax = 0", "rcx = 1\n rax = 0"),
                ("rcx = 0\n rax = 0", "rcx = 0\n rax = 1"),
                ("rdi[3:0]", "rdi[2:0]"),
                ("<u zx64", "<=u zx64"),
                ("mem64[rsi + rcx * 8] = rax", "mem64[rsi + rcx * 8 + 8] = rax"),
            ],
        ),
        (
            CALLS,
            CALLS,
            vec![
                ("rdi = rdi + 5", "rdi = rdi + 4"),
                ("call 0x5000", "call 0x4000"),
                ("rdi = rbx", "rdi = rbx + 1"),
                ("rbx = mem64[rsp - 8]", "rbx = mem64[rsp - 16]"),
                ("rax = rax ^ rbx", "rax = rax | rbx"),
            ],
        ),
        (
            ONCE,
            EACH,
            vec![
                ("mem64[rsi + 8]", "mem64[rsi + 9]"),
                ("mem64[rsi + 8]", "mem64[rsi + rcx]"),
                ("mem64[rsp - 16] = rdx", "mem64[rsp - 24] = rdx"),
                ("rax * 3", "rax * 3 + 1"),
            ],
        ),
        (
            ARRAY,
            ARRAY,
            vec![
                ("(rdi & 1) * 8] = 7", "(rsi & 1) * 8] = 7"),
                ("rsp + 0x18 - (rbx & 1) * 8", "rsp + 0x10 + (rbx & 1) * 8"),
                ("rdi = rsi", "rdi = rdx"),
                ("rax = rax + mem64", "rax = rax ^ mem64"),
            ],
        ),
        (
            LOCAL,
            LOCAL,
            vec![
                ("mem64[rsp + 8] = rdi", "mem64[rsp + 8] = rdi + 1"),
                ("mem64[rsp + 8] * 3", "mem64[rsp + 8] * 5"),
                ("call 0x4000", "call 0x5000"),
                ("mem64[rsp + 8] * 3 + rbx", "mem64[rsp + 8] * 3 + rbx + rdi - rdi + 1"),
            ],
        ),
        (
            BYTES,
            PAIRS,
            vec![
                ("* 3 + zx64(mem8[rdi + rcx + 1])", "* 5 + zx64(mem8[rdi + rcx + 1])"),
                ("rcx = rcx + 2", "rcx = rcx + 1"),
                ("rcx + 1])\n rcx = rcx + 2", "rcx])\n rcx = rcx + 2"),
                ("if rcx <u r8", "if rcx <=u r8"),
                ("rsi[3:0]", "rsi[2:0]"),
            ],
        ),
        (
            BRANCHES,
            BRANCHES,
            vec![
                ("== 5", "== 4"),
                ("rax = rdi * 3", "rax = rdi * 5"),
                ("mem32[rsi] = rax[31:0]", "mem16[rsi] = rax[15:0]"),
                ("mem64[rsp - 16] + 3", "mem64[rsp - 24] + 3"),
                ("rsp = rsp + 8", "rsp = rsp + 16"),
            ],
        ),
    ]
}

fn quick() -> Options {
    Options { outputs: vec![], ..options() }
}

fn certificate(a: &Function, b: &Function) -> Certificate {
    match check(a, b, &quick()).unwrap().verdict {
        Verdict::Proven { certificate, .. } => *certificate,
        v => panic!("{v:?}\n{a}\n{b}"),
    }
}

/// Every place in a document.
fn places(j: &Json, at: String, out: &mut Vec<String>) {
    match j {
        Json::Array(a) => a.iter().enumerate().for_each(|(i, x)| places(x, format!("{at}/{i}"), out)),
        Json::Object(o) => o.iter().for_each(|(k, x)| places(x, format!("{at}/{k}"), out)),
        _ => {}
    }
    out.push(at);
}

/// Changes one place: drops, doubles or swaps an entry, or takes another number, word or subtree of the document.
fn forge(j: &mut Json, r: &mut Rng) {
    let len = |j: &Json| j.as_array().map_or(0, Vec::len);
    let cuts = len(&j["cuts"]);
    if r.below(10) == 0 && cuts > 0 {
        // A cut that goes on somewhere else. Most proofs have none.
        let on = [0, 1].map(|s: usize| r.below(len(&j["covers"][s]["nodes"]).max(1)));
        if let Json::Object(c) = &mut j["cuts"][r.below(cuts)] {
            c.insert("on".into(), on.to_vec().into());
        }
        return;
    }
    let mut all = vec![];
    places(j, String::new(), &mut all);
    let at = &all[r.below(all.len())];
    let other = j.pointer(&all[r.below(all.len())]).cloned();
    let Some(x) = j.pointer_mut(at) else { return };
    match x {
        Json::Array(a) if !a.is_empty() => {
            let (i, k) = (r.below(a.len()), r.below(a.len()));
            match r.below(4) {
                0 | 1 => {
                    a.remove(i);
                }
                2 => a.swap(i, k),
                _ => a.push(a[i].clone()),
            }
        }
        Json::Bool(b) => *b = !*b,
        Json::Number(n) => {
            let n = n.as_i64().unwrap_or(0);
            *x = match r.below(8) {
                k @ 0..=4 => n.wrapping_add([1, -1, 8, -8, n.wrapping_neg()][k]).into(),
                5 => i64::MAX.into(),
                6 => i64::MIN.into(),
                _ => u64::MAX.into(),
            };
        }
        Json::String(s) if s.starts_with("0x") => *x = ["0x0", "0x1", "0x5", "0xffffffffffffffff"][r.below(4)].into(),
        Json::String(_) => {
            let words = ["Split", "Private", "Flat", "Original", "Candidate", "Never", "Eq", "Ne", "Ule", "Slt"];
            *x = words[r.below(words.len())].into();
        }
        _ => {
            if let Some(o) = other {
                *x = if r.below(2) == 0 { o } else { Json::Null };
            }
        }
    }
}

/// The proof without what is only for the claims beside it.
fn alone(mut p: Proof) -> Proof {
    p.cuts.iter_mut().for_each(|c| c.same.clear());
    p
}

/// How many questions have to be answered otherwise before the proof is accepted. `None` if it is refused at once.
fn open(a: &Function, b: &Function, p: &Proof, solver: &Solver) -> Option<usize> {
    let made = make([a, b], p, 100_000).ok()?;
    let other =
        |a: &Assumption| matches!(a, Assumption::NoStackArgs(_) | Assumption::KeptArgs(_) | Assumption::Constants(_));
    if made.assumptions.iter().any(other) {
        // The result would name something that is not so.
        return None;
    }
    Some(made.questions.iter().filter(|q| solver.check(&q.text).unwrap() != Sat::No).take(2).count())
}

#[test]
fn no_proof_of_a_wrong_candidate_is_accepted() {
    let mut r1 = Rng(number("FIREFLY_SEED", 1));
    let solver = Solver { timeout_ms: 1000, ..Solver::default() };
    let mut wrong = vec![];
    for (original, right, changes) in cases() {
        let (original, right) = (r(original), r(right));
        let a = f(&original);
        let proof = serde_json::to_value(alone(certificate(&a, &f(&right)).proof)).unwrap();
        for (from, to) in changes {
            assert!(right.contains(from), "{from}");
            let b = f(&right.replacen(from, to, 1));
            assert!(difference(&a, &b, &[], &[], &mut r1, 2000).is_some(), "{from} -> {to} shows no difference");
            wrong.push((a.clone(), b, proof.clone()));
        }
    }
    let (mut refused, mut near) = (0, 0);
    for k in 0..number("FIREFLY_FORGERIES", 400) as usize {
        let (a, b, proof) = &wrong[k % wrong.len()];
        let mut j = proof.clone();
        let mut p: Proof = serde_json::from_value(j.clone()).unwrap();
        // The first time as it is, then with one change or more. Most changes make no proof at all; those are undone.
        let mut left = if k < wrong.len() { 0 } else { 1 + r1.below(4) };
        while left > 0 {
            let mut next = j.clone();
            forge(&mut next, &mut r1);
            if let Ok(q) = serde_json::from_value::<Proof>(next.clone())
                && q != p
            {
                (j, p) = (next, q);
                left -= 1;
            }
        }
        match open(a, b, &p, &solver) {
            None => refused += 1,
            Some(0) => panic!("accepted:\n{a}\n{b}\n{}", serde_json::to_string_pretty(&p).unwrap()),
            Some(n) => near += usize::from(n == 1),
        }
    }
    println!("{refused} refused at once, {near} failed at a single question");
    // Forgeries that never come close would test nothing.
    assert!(near > 20, "{near}");
}

/// Both sides go through a loop and a call with another value in `r11`, and `xmm9` gets it in the loop. One stores once less.
/// Whatever a proof says of the registers at the cuts, the result has to name all that.
#[test]
fn no_forged_proof_hides_what_differs() {
    let a = "bb0:\n r11 = 1\n mem64[rsi] = 1\n mem64[rsi] = 2\n rcx = 0\n rax = 0\n goto bb1\nbb1:\n if rcx <u zx64(rdi[3:0]) goto bb2 else bb3\nbb2:\n r8 = mem64[rsi + rcx * 8]\n xmm9 = zx128(r11)\n rax = rax + r8\n rcx = rcx + 1\n goto bb1\nbb3:\n if rax == 0 goto bb4 else bb5\nbb4:\n trap 3\nbb5:\n call 0x4000 then bb6\nbb6:\n RET";
    let b = a.replace("r11 = 1\n mem64[rsi] = 1", "r11 = 2");
    let (a, b) = (f(&r(a)), f(&r(&b)));
    let good = certificate(&a, &b);
    let few = [Loc::Reg(8), Loc::Xmm(8), Loc::Xmm(9), Loc::Reg(11)];
    let hidden = [Claim::Same(few[2]), Claim::Same(few[3]), Claim::Trap(3), Claim::Stores];
    assert!(
        hidden.iter().all(|c| good.open.contains(c)) && !good.open.contains(&Claim::Same(few[0])),
        "{:?}",
        good.open
    );
    let solver = Solver { timeout_ms: 1000, ..Solver::default() };
    let shown = |q: &Question| solver.check(&q.text).unwrap() == Sat::No;
    let mut r1 = Rng(number("FIREFLY_SEED", 1));
    let (mut refused, mut accepted) = (0, 0);
    for k in 0..number("FIREFLY_FORGERIES", 400) / 8 {
        let mut p = good.proof.clone();
        for c in &mut p.cuts {
            c.same.retain(|l| few.contains(l));
            for l in few.iter().filter(|_| r1.below(8) == 0) {
                if let Some(n) = c.same.iter().position(|x| x == l) {
                    c.same.remove(n);
                } else {
                    c.same.push(*l);
                }
            }
        }
        if k % 2 == 1 {
            let mut j = serde_json::to_value(&p).unwrap();
            forge(&mut j, &mut r1);
            let Ok(q) = serde_json::from_value(j) else { continue };
            p = q;
        }
        let Ok(made) = make([&a, &b], &p, 100_000) else { continue };
        if !made.questions.iter().rev().all(shown) {
            refused += 1;
            continue;
        }
        accepted += 1;
        for c in &hidden {
            let named = made.extras.iter().any(|e| e.claim == *c && !shown(&e.question));
            assert!(named, "{c:?} is hidden by\n{}", serde_json::to_string_pretty(&p).unwrap());
        }
    }
    println!("{refused} refused by a question, {accepted} accepted");
    assert!(refused > 5 && accepted > 5, "{refused} {accepted}");
}

/// The candidate reads through a pointer that the original never uses, before it writes to its frame and after. A proof
/// that says that the pointer does not lead into the frame has to show it.
#[test]
fn a_pointer_that_nobody_used() {
    let a = f(&r(ONCE));
    let Verdict::Proven { certificate, .. } = proven(&r(ONCE), &r(EACH)).verdict else { unreachable!() };
    let solver = Solver::default();
    assert_eq!(open(&a, &f(&r(EACH)), &certificate.proof, &solver), Some(0));
    let same = r(EACH).replace("rsi + 8]", "rsi + 8] + mem64[r8] - mem64[r8]");
    let wrong = f(&same);
    let mut p = alone(certificate.proof);
    // Nothing is said of the pointer, or something that is not so.
    assert!(open(&a, &wrong, &p, &solver).is_none_or(|n| n > 0));
    let cut = p.cuts.iter().position(|c| !c.relation.far.is_empty()).unwrap();
    let r8 = Value::Item(Side::Candidate, Item::Loc(Loc::Reg(8)));
    let relation = &mut p.cuts[cut].relation;
    if !relation.defs.iter().any(|d| (d.side, d.item) == (Side::Candidate, Item::Loc(Loc::Reg(8)))) {
        relation.defs.push(Def { side: Side::Candidate, item: Item::Loc(Loc::Reg(8)), is: None, tainted: false });
    }
    relation.far.extend([r8.clone(), Value::bin(Op::Add, r8, Value::Const(64, 7))]);
    assert!(open(&a, &wrong, &p, &solver).is_some_and(|n| n > 0));
    // An address of half the width, and one of an item that is not there.
    for v in [Value::Const(32, 5), Value::Item(Side::Original, Item::Slot(-4096, 8))] {
        p.cuts[cut].relation.far = vec![v];
        assert!(make([&a, &wrong], &p, 100_000).is_err());
    }
}

/// Both functions look at what a callee has left, and there they have saved different values. A proof that is right for
/// functions that do not look has to say how far the callee's part of the stack goes.
#[test]
fn a_callee_that_is_said_to_leave_nothing() {
    let other = |s: &str| s.replace("rbx = rdi\n", "rbx = rdi + 2\n");
    let Verdict::Proven { certificate, .. } = proven(&r(ARRAY), &r(&other(ARRAY))).verdict else { unreachable!() };
    let solver = Solver::default();
    let looks = ARRAY.replace("rax = rax + mem64", "rax = rax + mem64[rsp - 0x20] + mem64");
    let (a, b) = (f(&r(&looks)), f(&r(&other(&looks))));
    let mut p = certificate.proof.clone();
    assert_eq!(p.calls[0].dead, Some(-0x38));
    assert!(open(&a, &b, &p, &solver).is_some_and(|n| n > 0));
    p.calls[0].dead = Some(0);
    assert!(open(&a, &b, &p, &solver).is_some_and(|n| n > 0));
    for dead in [None, Some(-0x39), Some(i64::MIN)] {
        p.calls[0].dead = dead;
        assert!(make([&a, &b], &p, 100_000).is_err());
    }
}

/// A proof lists the bytes of the frame that each side writes, as a callee may take them for arguments. None can be left out.
#[test]
fn an_argument_that_is_left_out() {
    let with = |l: &str| {
        f(&r(&format!("bb0:\n rsp = rsp - 8\n mem64[rsp] = {l}\n call 0x4000 then bb1\nbb1:\n rsp = rsp + 8\n RET")))
    };
    let (a, b, solver) = (with("rdi"), with("rsi"), Solver::default());
    let mut p = alone(certificate(&a, &a).proof);
    assert!(open(&a, &b, &p, &solver).is_some_and(|n| n > 0));
    p.written.iter_mut().for_each(|w| w.clear());
    assert_eq!(open(&a, &b, &p, &solver), None);
}

/// Behind the call each side goes on where the number says that it has chosen before. A proof that speaks only of the cases in
/// which both have chosen the same is refused if there are others.
#[test]
fn two_ways_behind_a_call() {
    let with = |n: u32| {
        f(&r(&format!(
            "bb0:\n rsp = rsp - 0x18\n mem64[rsp + 0x10] = rbx\n rbx = 1\n goto bb1\nbb1:\n if rbx == 1 goto bb2 else bb3\nbb2:\n rbx = ite(rdi == {n}, 2, 3)\n call 0x4000 then bb1\nbb3:\n if rbx == 2 goto bb4 else bb5\nbb4:\n rax = 100\n rbx = 4\n goto bb1\nbb5:\n if rbx == 3 goto bb6 else bb7\nbb6:\n rax = 200\n rbx = 4\n goto bb1\nbb7:\n rbx = mem64[rsp + 0x10]\n rsp = rsp + 0x18\n RET"
        )))
    };
    let solver = Solver::default();
    let mut p = alone(certificate(&with(5), &with(5)).proof);
    // The block behind the call gets another copy on each side, for the case that 2 was chosen.
    let call = p.calls[0].at;
    let [(a, one), (b, other)] = [0, 1].map(|s: usize| {
        let nodes = &mut p.covers[s].nodes;
        let Edge::To(old) = nodes[call[s]].next[0] else { panic!("not one way") };
        let new = nodes.len();
        nodes.push(nodes[old].clone());
        let two = Case { value: 2, to: new };
        nodes[call[s]].next = vec![Edge::By(Item::Loc(Loc::Reg(3)), vec![two], Box::new(Edge::To(old)))];
        (old, new)
    });
    let cut = p.cuts.iter().find(|c| c.at == [a, b]).unwrap().clone();
    p.cuts.push(Cut { at: [one, other], ..cut });
    assert_eq!(open(&with(5), &with(5), &p, &solver), Some(0));
    assert!(open(&with(5), &with(6), &p, &solver).is_some_and(|n| n > 0));
}

/// Where the original has what may be an argument, the candidate has its return address, of which it keeps a copy. The
/// callee may have changed the place or not, so a proof must not say that it holds the same on both sides afterwards.
#[test]
fn an_argument_in_the_place_of_the_return_address() {
    let with = |result: &str| {
        let a = format!(
            "bb0:\n rsp = rsp - 0x20\n mem64[rsp] = rbx\n mem64[rsp + 0x10] = rdi\n rbx = 5\n call 0x4000 then bb1\nbb1:\n rax = {result}\n rbx = mem64[rsp]\n rsp = rsp + 0x20\n RET"
        );
        let b = format!(
            "bb0:\n rsp = rsp - 0x10\n mem64[rsp] = rbx\n rbx = mem64[rsp + 0x10]\n call 0x4000 then bb1\nbb1:\n rax = {result}\n t1:64 = rbx\n rbx = mem64[rsp]\n rsp = rsp + 0x18\n ret t1:64"
        );
        [f(&r(&a)), f(&b)]
    };
    let solver = Solver::default();
    // If the callee takes no arguments on the stack, all is well.
    let [a, b] = with("0");
    let none = Options { stack_args: StackArgs::AssumeNone, ..options() };
    let Verdict::Proven { certificate, .. } = check(&a, &b, &none).unwrap().verdict else { panic!("not proven") };
    let mut p = alone(certificate.proof);
    assert_eq!((p.calls.len(), p.calls[0].args), (1, Some(0)));
    p.calls[0].args = None;
    let after = p.cuts.iter().position(|c| c.at != [0, 0]).unwrap();
    let place = Item::Slot(-0x10, 8);
    p.cuts[after].relation.defs.extend([
        Def { side: Side::Original, item: place, is: None, tainted: false },
        Def {
            side: Side::Candidate,
            item: Item::Slot(0, 8),
            is: Some(Value::Item(Side::Original, place)),
            tainted: false,
        },
    ]);
    let [a, b] = with("mem64[rsp + 0x10]");
    assert!(open(&a, &b, &p, &solver).is_some_and(|n| n > 0));
}

/// The way from the call to the place where both sides look leads over a cut that goes on in another copy. The copy where
/// they came to that cut leads nowhere, and nobody asks about that, as nobody goes on there.
#[test]
fn what_a_callee_leaves_behind_another_copy() {
    let looks = |x: &str| {
        let look = "goto bb2\nbb2:\n rax = rax + mem64[rsp - 0x20] + mem64";
        r(&ARRAY.replace("rax = rax + mem64", look).replace("rbx = rdi\n", x))
    };
    let blind = |s: &str| s.replace(" + mem64[rsp - 0x20]", "");
    let (a, b) = (looks("rbx = rdi\n"), looks("rbx = rdi + 2\n"));
    let Verdict::Proven { certificate, .. } = proven(&blind(&a), &blind(&b)).verdict else { unreachable!() };
    let solver = Solver::default();
    let mut p = certificate.proof.clone();
    assert_eq!(p.cuts.len(), 2, "one cut behind the call");
    let relation = p.cuts[1].relation.clone();
    for s in [0, 1] {
        let nodes = &mut p.covers[s].nodes;
        assert_eq!(nodes.iter().map(|n| n.block).collect::<Vec<_>>(), [0, 1, 2]);
        nodes.push(nodes[1].clone());
        nodes[1].next = vec![Edge::Never];
    }
    p.cuts[1].on = Some([3, 3]);
    p.cuts.push(Cut { at: [2, 2], on: None, relation, same: vec![] });
    // This is a proof, as long as nobody looks at what the callee has left.
    let of = |s: &str| f(s);
    assert_eq!(open(&of(&blind(&a)), &of(&blind(&b)), &p, &solver), Some(0));
    assert!(open(&of(&a), &of(&b), &p, &solver).is_none_or(|n| n > 0));
}

/// A changed certificate is refused, even if each question that it holds is answered as it should be.
#[test]
fn altered_certificates() {
    let (a, b) = (f(&r(SUM)), f(&r(&SUM.replace("rcx * 8", "(rcx << 3)"))));
    let good = certificate(&a, &b);
    let solver = Solver::default();
    good.verify(&solver).unwrap();
    let refused = |what: &str, change: &dyn Fn(&mut Certificate)| {
        let mut c = good.clone();
        change(&mut c);
        assert_ne!(c, good, "{what}");
        assert!(c.verify(&solver).is_err(), "{what}");
        assert_ne!(c.hash().unwrap(), good.hash().unwrap(), "{what}");
    };
    refused("a question is missing", &|c| {
        c.questions.pop();
    });
    refused("a question that says nothing", &|c| c.questions[0].text = "(assert false)\n(check-sat)\n".into());
    refused("another explanation", &|c| c.questions[0].what = "all is well".into());
    refused("no questions", &|c| c.questions.clear());
    refused("another candidate", &|c| c.candidate = c.candidate.replace("rcx + 1", "rcx + 2"));
    refused("another original", &|c| c.original = c.original.replace("rcx + 1", "rcx + 2"));
    refused("no function", &|c| c.original = "fn".into());
    refused("a register that was not compared", &|c| {
        c.open.insert(Claim::Same(Loc::Reg(9)));
    });
    refused("another version", &|c| c.version = 1);
    refused("no covers", &|c| c.proof.covers[0].nodes.clear());
    refused("no cuts", &|c| c.proof.cuts.clear());
    refused("an edge into nothing", &|c| {
        c.proof.covers[1].nodes[0].next[0] = Edge::To(usize::MAX);
    });
    refused("a call that is none", &|c| {
        c.proof.calls.push(Call { at: [usize::MAX, 0], args: None, kept: false, dead: None })
    });
    refused("no room", &|c| c.max_terms = 3);
}

/// Two undefined values of one side must not be answered with one of the other.
#[test]
fn undefined_values_are_paired_once() {
    let one = r("bb0:\n havoc rcx\n havoc rax\n rax = rax ^ rcx\n RET");
    let report = proven(&one, &one);
    let Verdict::Proven { certificate, .. } = report.verdict else { unreachable!() };
    let mut p = certificate.proof.clone();
    assert!(p.havoc.len() == 2, "{:?}", p.havoc);
    let (a, b) = (f(&one), f(&r("bb0:\n havoc rcx\n rax = 0\n RET")));
    for pairs in [vec![((0, 0), (0, 0)), ((0, 1), (0, 0))], vec![((0, 0), (0, 0)), ((0, 0), (0, 0))]] {
        p.havoc = pairs;
        assert!(make([&a, &b], &p, 100_000).is_err());
    }
}
