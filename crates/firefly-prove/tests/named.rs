//! What a proof does not compare is named in the result, and only where the two functions may really differ in it: the
//! other registers at the return, the stores that somebody else could see, and the registers at a trap.

mod common;

use std::collections::BTreeSet;

use common::oracle::unnamed;
use common::random::Rng;
use common::{ARRAY, options};
use firefly_ir::{Function, Loc, text};
use firefly_prove::kernel::{Claim, volatile};
use firefly_prove::{Assumption, Certificate, Options, Solver, Verdict, check};

fn function(abi: &str, body: &str) -> Function {
    let body = body.replace("RET", "t9:64 = mem64[rsp]\n rsp = rsp + 8\n ret t9:64");
    text::parse(&format!("fn f @ 0x1000 {abi} {{\n{body}\n}}")).unwrap_or_else(|e| panic!("{e}\n{body}"))
}

/// What the result names of the things that this file is about: registers, traps, and whether stores are another. The
/// independent interpreter must not see more.
#[derive(Debug, Default, PartialEq, Eq)]
struct Named {
    regs: Vec<String>,
    traps: Vec<u8>,
    stores: bool,
}

fn named(assumptions: &[Assumption]) -> Named {
    let mut n = Named::default();
    for a in assumptions {
        match a {
            Assumption::NotCompared(l) => n.regs = l.iter().map(ToString::to_string).collect(),
            Assumption::Traps(c) => n.traps.clone_from(c),
            Assumption::OtherStores => n.stores = true,
            _ => {}
        }
    }
    n
}

fn proof(a: &Function, b: &Function, o: &Options) -> (Certificate, Vec<Assumption>) {
    match check(a, b, o).unwrap().verdict {
        Verdict::Proven { certificate, assumptions } => {
            assert_eq!(certificate.verify(&o.solver).unwrap(), assumptions);
            (*certificate, assumptions)
        }
        v => panic!("{v:?}\n{a}\n{b}"),
    }
}

fn with(abi: &str, a: &str, b: &str) -> Named {
    let (a, b) = (function(abi, a), function(abi, b));
    let assumptions = proof(&a, &b, &options()).1;
    assert_eq!(unnamed(&a, &b, &[], &mut Rng(3), 300, &assumptions), None, "{assumptions:?}\n{a}\n{b}");
    // Without the runs there is nothing but the solver to find it out.
    let blind = proof(&a, &b, &Options { runs: 0, ..options() }).1;
    assert_eq!(named(&blind), named(&assumptions), "{a}\n{b}");
    named(&assumptions)
}

fn both(a: &str, b: &str) -> Named {
    with("sysv", a, b)
}

fn nothing() -> Named {
    Named::default()
}

fn regs(l: &[&str]) -> Named {
    Named { regs: l.iter().map(ToString::to_string).collect(), ..nothing() }
}

fn stores() -> Named {
    Named { stores: true, ..nothing() }
}

fn traps(c: &[u8]) -> Named {
    Named { traps: c.into(), ..nothing() }
}

const SUM: &str = "bb0:\n rcx = 0\n rax = 0\n goto bb1\nbb1:\n if rcx <u zx64(rdi[3:0]) goto bb2 else bb3\nbb2:\n r8 = mem64[rsi + rcx * 8]\n rax = rax + r8\n rcx = rcx + 1\n goto bb1\nbb3:\n RET";
const CALLS: &str = "bb0:\n mem64[rsp - 8] = rbx\n rsp = rsp - 0x28\n rbx = rsi\n rdi = rdi + 5\n call 0x4000 then bb1\nbb1:\n rdi = rbx\n call 0x5000 then bb2\nbb2:\n rax = rax ^ rbx\n rsp = rsp + 0x28\n rbx = mem64[rsp - 8]\n RET";

#[test]
fn each_register_that_may_differ() {
    for abi in ["sysv", "windows"] {
        let a = function(abi, "bb0:\n rax = 7\n RET");
        // On Windows a function gives rsi, rdi and xmm6 to xmm15 back.
        let all: Vec<String> = volatile(a.abi).iter().map(ToString::to_string).collect();
        assert_eq!(all.len(), if abi == "sysv" { 7 + 14 } else { 5 + 4 }, "{all:?}");
        for l in &all {
            let one = if l.starts_with('x') { "zx128(rax)" } else { "rax" };
            assert_eq!(with(abi, "bb0:\n rax = 7\n RET", &format!("bb0:\n rax = 7\n {l} = {one}\n RET")), regs(&[l]));
        }
        assert_eq!(all[0], "rcx");
    }
    assert_eq!(both("bb0:\n rcx = 1\n rax = 0\n RET", "bb0:\n rcx = 2\n rax = 0\n RET"), regs(&["rcx"]));
    // Those that can be a result come first, and the flags last.
    let many = "bb0:\n xmm1 = 1\n cf = 1\n r10 = 5\n rax = 0\n RET";
    assert_eq!(both("bb0:\n rax = 0\n RET", many), regs(&["xmm1", "r10", "cf"]));
}

#[test]
fn a_register_that_is_the_same_in_other_words() {
    let a = "bb0:\n rcx = rdi + rsi\n rax = 0\n RET";
    assert_eq!(both(a, a), nothing());
    assert_eq!(both(a, "bb0:\n rcx = (rdi ^ rsi) + ((rdi & rsi) << 1)\n rax = 0\n RET"), nothing());
    assert_eq!(both(a, "bb0:\n rcx = (rdi ^ rsi) + (rdi & rsi)\n rax = 0\n RET"), regs(&["rcx"]));
    // It differs for one input only, which no run tries.
    let rare = "bb0:\n rcx = ite(rdi == 0x123456789abc, 0, rdi + rsi)\n rax = 0\n RET";
    assert_eq!(both(a, rare), regs(&["rcx"]));
}

#[test]
fn registers_behind_a_loop() {
    // The proof needs neither r8, whose last value stays there, nor what the loop does not touch.
    assert_eq!(both(SUM, SUM), nothing());
    assert_eq!(both(SUM, &SUM.replace("rcx * 8", "(rcx << 3)")), nothing());
    assert_eq!(both(SUM, &SUM.replace("r8", "r9")), regs(&["r8", "r9"]));
    // Before the loop it is another value, and after a round it is not.
    let before = |r: &str| SUM.replace("bb0:\n", &format!("bb0:\n {r}\n"));
    assert_eq!(both(SUM, &before("r8 = 1")), regs(&["r8"]));
    assert_eq!(both(SUM, &before("r11 = 1")), regs(&["r11"]));
    assert_eq!(both(&before("r11 = 1"), &before("r11 = 1")), nothing());
    // Two that hang together: r10 gets what was in r11 before.
    let chain = |r: &str| before(r).replace("rcx = rcx + 1", "r10 = r11\n rcx = rcx + 1");
    assert_eq!(both(&chain("r11 = 1"), &chain("r11 = 1")), nothing());
    assert_eq!(both(&chain("r11 = 1"), &chain("r11 = 2")), regs(&["r10", "r11"]));
}

#[test]
fn registers_behind_a_call() {
    assert_eq!(both(CALLS, CALLS), nothing());
    // A callee may leave it as it was.
    assert_eq!(both(CALLS, &CALLS.replace("bb0:\n", "bb0:\n r11 = 1\n")), regs(&["r11"]));
    assert_eq!(both(CALLS, &CALLS.replace("bb1:\n", "bb1:\n xmm9 = 1\n")), regs(&["xmm9"]));
    // The second value takes the place of the first.
    let twice = |n: u8| CALLS.replace("bb0:\n", &format!("bb0:\n r11 = {n}\n")).replace("bb2:\n", "bb2:\n r11 = 3\n");
    assert_eq!(both(&twice(1), &twice(2)), nothing());
}

#[test]
fn a_store_that_is_left_out_added_or_moved() {
    let r = |s: &str| format!("bb0:\n {s}\n rax = 0\n RET");
    let two = r("mem64[rdi] = 1\n mem64[rdi] = 2");
    let one = r("mem64[rdi] = 2");
    assert_eq!(both(&two, &two), nothing());
    assert_eq!(both(&two, &one), stores());
    assert_eq!(both(&one, &two), stores());
    assert_eq!(both(&two, &r("mem64[rdi] = 3\n mem64[rdi] = 2")), stores());
    let order = r("mem64[rdi] = 1\n mem64[rdi + 8] = 2");
    assert_eq!(both(&order, &r("mem64[rdi + 8] = 2\n mem64[rdi] = 1")), stores());
    // Somebody could see one half without the other one.
    let whole = r("mem64[rdi] = rsi");
    let halves = r("mem32[rdi] = rsi[31:0]\n mem32[rdi + 4] = rsi[63:32]");
    assert_eq!(both(&whole, &halves), stores());
    assert_eq!(both(&halves, &whole), stores());
    // Two stores each, cut at another place.
    let late = r("mem64[rdi] = rsi\n mem32[rdi + 8] = rdx[31:0]");
    let early = r("mem32[rdi] = rsi[31:0]\n mem64[rdi + 4] = (rsi >>u 32) | (rdx << 32)");
    assert_eq!(both(&late, &early), stores());
    // A store of what is there already is one more store.
    assert_eq!(both(&whole, &r("mem64[rdi] = rsi\n mem64[rdi] = mem64[rdi]")), stores());
}

#[test]
fn the_same_stores_in_other_words() {
    let r = |s: &str| format!("bb0:\n {s}\n rax = 0\n RET");
    let a = r("mem64[rdi + rsi * 8] = rdx + rcx\n mem8[rdi] = 1:8");
    let b = r("mem64[(rsi << 3) + rdi] = (rdx ^ rcx) + ((rdx & rcx) << 1)\n mem8[rdi] = 1:8");
    assert_eq!(both(&a, &b), nothing());
    // One store in each of two ways, or one store of a choice, or two that are never both done.
    let ways = "bb0:\n if rsi == 0 goto bb1 else bb2\nbb1:\n mem64[rdi] = 1\n goto bb3\nbb2:\n mem64[rdi] = 2\n goto bb3\nbb3:\n mem64[rdi + 8] = 3\n rax = 0\n RET";
    let choice = r("mem64[rdi] = ite(rsi == 0, 1, 2)\n mem64[rdi + 8] = 3");
    assert_eq!(both(ways, &choice), nothing());
    assert_eq!(both(&choice, ways), nothing());
    let other = "bb0:\n if rsi != 0 goto bb1 else bb2\nbb1:\n mem64[rdi] = 2\n goto bb3\nbb2:\n mem64[rdi] = 1\n goto bb3\nbb3:\n mem64[rdi + 8] = 3\n rax = 0\n RET";
    assert_eq!(both(ways, other), nothing());
    // The same number of stores, and one way has them in another order.
    let moved = "bb0:\n if rsi == 0 goto bb1 else bb2\nbb1:\n mem64[rdi] = 1\n mem64[rdi + 8] = 3\n goto bb3\nbb2:\n mem64[rdi + 8] = 3\n mem64[rdi] = 2\n goto bb3\nbb3:\n rax = 0\n RET";
    assert_eq!(both(ways, moved), stores());
    // In one way there is a store more.
    let more = "bb0:\n if rsi == 0x123456789abc goto bb1 else bb2\nbb1:\n mem64[rdi] = 7\n goto bb2\nbb2:\n mem64[rdi] = 1\n rax = 0\n RET";
    assert_eq!(both(&r("mem64[rdi] = 1"), more), stores());
}

#[test]
fn stores_in_a_loop() {
    let fill = "bb0:\n rcx = 0\n rax = 0\n goto bb1\nbb1:\n if rcx <u zx64(rdi[3:0]) goto bb2 else bb3\nbb2:\n mem64[rsi + rcx * 8] = rcx\n rcx = rcx + 1\n goto bb1\nbb3:\n RET";
    assert_eq!(both(fill, &fill.replace("rcx * 8", "(rcx << 3)")), nothing());
    let twice = fill.replace("bb2:\n", "bb2:\n mem64[rsi + rcx * 8] = 0\n");
    assert_eq!(both(fill, &twice), stores());
    assert_eq!(both(&twice, fill), stores());
    // It never ends, and only the stores can be seen of it.
    let forever = |s: &str| format!("bb0:\n mem64[rdi] = 1\n goto bb1\nbb1:\n {s}\n goto bb1");
    assert_eq!(both(&forever("mem64[rdi] = 1"), &forever("mem64[rdi] = 1")), nothing());
    assert_eq!(both(&forever("mem64[rdi] = 1"), &forever("mem64[rdi] = 0\n mem64[rdi] = 1")), stores());
}

#[test]
fn stores_into_the_frame_do_not_count() {
    let a = "bb0:\n mem64[rsp - 16] = rdi\n mem64[rsp - 24] = 5\n rax = mem64[rsp - 16]\n RET";
    assert_eq!(both(a, "bb0:\n rax = rdi\n RET"), nothing());
    assert_eq!(both("bb0:\n rax = rdi\n RET", a), nothing());
    // Somewhere in an array of the frame.
    let array = "bb0:\n mem64[rsp - 24] = rdx\n mem64[rsp - 16] = rdx\n mem64[rsp - 24 + (rdi & 1) * 8] = rdx\n rax = rdx\n RET";
    assert_eq!(both(array, "bb0:\n rax = rdx\n RET"), nothing());
    assert_eq!(both(ARRAY, ARRAY), nothing());
    let beside = "bb0:\n mem64[rsi] = rdx\n mem64[rsp - 24 + (rdi & 1) * 8] = rdx\n rax = rdx\n RET";
    assert_eq!(both(beside, "bb0:\n mem64[rsi] = rdx\n rax = rdx\n RET"), nothing());
    assert_eq!(both(beside, "bb0:\n mem64[rsi] = 0\n mem64[rsi] = rdx\n rax = rdx\n RET"), stores());
    // If nothing is assumed of the frame, a pointer may lead there or not.
    let flat = |a: &str, b: &str| {
        let o = Options { private_frame: false, ..options() };
        named(&proof(&function("sysv", a), &function("sysv", b), &o).1)
    };
    let twice = "bb0:\n mem64[rdi] = 1\n mem64[rdi] = 2\n rax = 0\n RET";
    assert_eq!(flat(twice, twice), nothing());
    assert_eq!(flat(twice, "bb0:\n mem64[rdi] = 2\n rax = 0\n RET"), stores());
    assert_eq!(flat(a, "bb0:\n rax = rdi\n RET"), nothing());
}

/// Such a question has a square of parts, so it is not asked at all.
#[test]
fn many_stores() {
    let all = |it: &mut dyn Iterator<Item = u32>| {
        let s: Vec<String> = it.map(|k| format!("mem64[rdi + {}] = rsi", 8 * k)).collect();
        format!("bb0:\n {}\n rax = 0\n RET", s.join("\n "))
    };
    assert_eq!(both(&all(&mut (0..90)), &all(&mut (0..90))), nothing());
    assert_eq!(both(&all(&mut (0..90)), &all(&mut (0..90).rev())), stores());
    // All but one store in the middle is the same on both sides.
    let one = all(&mut (0..90)).replace("mem64[rdi + 320] = rsi", "mem64[rdi + 320] = 0\n mem64[rdi + 320] = rsi");
    assert_eq!(both(&all(&mut (0..90)), &one), stores());
}

#[test]
fn registers_at_a_trap() {
    let stop = |n: u8, c: u8| format!("bb0:\n rax = {n}\n if rsi == 0 goto bb1 else bb2\nbb1:\n trap {c}\nbb2:\n RET");
    assert_eq!(both(&stop(1, 3), &stop(1, 3)), traps(&[3]));
    let end = |n: u8| format!("bb0:\n rax = {n}\n trap 3");
    assert_eq!(both(&end(1), &end(2)), traps(&[3]));
    // No input leads there, and the solver finds that out.
    let never = "bb0:\n rax = 1\n if rsi * rsi == 3 goto bb1 else bb2\nbb1:\n trap 6\nbb2:\n RET";
    assert_eq!(both(never, never), nothing());
    let two = "bb0:\n rax = 0\n if rsi == 0 goto bb1 else bb2\nbb1:\n trap 0\nbb2:\n if rsi == 1 goto bb3 else bb4\nbb3:\n trap 6\nbb4:\n RET";
    assert_eq!(both(two, two), traps(&[0, 6]));
    // Behind a call that does not come back is no trap at all.
    let gone = "bb0:\n call 0x4000 then bb1\nbb1:\n trap 254";
    assert_eq!(both(gone, &gone.replace("bb1:\n", "bb1:\n r11 = 1\n")), nothing());
    // Of a place that could not be lifted another assumption speaks.
    let (a, b) = (function("sysv", &stop(1, 255)), function("sysv", &stop(1, 255)));
    let assumptions = proof(&a, &b, &options()).1;
    assert_eq!(named(&assumptions), nothing());
    assert!(assumptions.contains(&Assumption::NoHoles));
}

/// What is asked beside a proof may rest on what the proof needs, but adds no assumption of its own.
#[test]
fn no_assumption_for_this_alone() {
    let of = |a: &str, b: &str| {
        let r = |s: &str| function("sysv", &format!("bb0:\n {s}\n RET"));
        proof(&r(a), &r(b), &options()).1
    };
    // These two are the same only because `rsp + 8` is a multiple of 16.
    let one = of("rcx = (rsp + 8) ^ 8\n rax = 0", "rcx = rsp + 16\n rax = 0");
    assert_eq!(named(&one), regs(&["rcx"]));
    assert!(!one.contains(&Assumption::AlignedStack), "{one:?}");
    // Here the proof needs that itself.
    let two = of("rcx = rsp & 15\n rax = rsp & 15", "rcx = 8\n rax = 8");
    assert_eq!(named(&two), nothing());
    assert!(two.contains(&Assumption::AlignedStack), "{two:?}");
}

#[test]
fn how_it_is_said() {
    let a = function(
        "sysv",
        "bb0:\n rcx = 1\n mem64[rdi] = 1\n mem64[rdi] = 2\n if rsi == 0 goto bb1 else bb2\nbb1:\n trap 3\nbb2:\n rax = 0\n RET",
    );
    let b =
        function("sysv", "bb0:\n mem64[rdi] = 2\n if rsi == 0 goto bb1 else bb2\nbb1:\n trap 3\nbb2:\n rax = 0\n RET");
    let assumptions = proof(&a, &b, &options()).1;
    let text = assumptions.iter().map(ToString::to_string).collect::<Vec<_>>().join("\n");
    for line in [
        "the caller does not use rcx after the return",
        "nobody looks at memory while the function runs: outside of the frame the candidate may leave out, add or move a \
         store",
        "nobody looks at the registers where the original stops with trap 3: they are not compared there",
    ] {
        assert!(text.lines().any(|l| l == line), "{line}\n{text}");
    }
}

/// The number is the product of two primes between 2^31 and 2^32, so no answer comes in time. This costs a few seconds and
/// not the proof.
#[test]
fn what_takes_too_long_is_named() {
    let hard = "ite((zx64(rdi[31:0]) * zx64(rsi[31:0])) == 0x60274b12abd7a179, 7, 8)";
    let a = function("sysv", "bb0:\n rcx = 8\n mem64[rdx] = 8\n mem64[rdx] = 0\n rax = 0\n RET");
    let b = function("sysv", &format!("bb0:\n rcx = {hard}\n mem64[rdx] = {hard}\n mem64[rdx] = 0\n rax = 0\n RET"));
    let assumptions = proof(&a, &b, &options()).1;
    assert_eq!(named(&assumptions), Named { regs: vec!["rcx".into()], stores: true, traps: vec![] });
}

/// If the formulas are just small enough for the proof, what comes on top is not shown.
#[test]
fn what_is_too_large_is_named() {
    let a = function("sysv", "bb0:\n mem64[rdi] = 1\n mem64[rdi] = 2\n rax = 0\n RET");
    let b = function("sysv", "bb0:\n r8 = mem64[rsi + rdx]\n mem64[rdi] = 2\n rax = 0\n RET");
    let with = |max_terms: usize| Options { private_frame: false, runs: 0, unroll: 0, max_terms, ..options() };
    let proven = |n: usize| check(&a, &b, &with(n)).unwrap().verdict.proven();
    let (mut few, mut enough) = (0, 4096);
    assert!(proven(enough) && !proven(few));
    while enough - few > 1 {
        let n = few.midpoint(enough);
        if proven(n) { enough = n } else { few = n }
    }
    for more in [0, 1, 2, 4, 8, 16, 32, 64, 128, 256] {
        let assumptions = proof(&a, &b, &with(enough + more)).1;
        assert_eq!(named(&assumptions), Named { stores: true, ..regs(&["r8"]) }, "{more}");
        assert!(assumptions.contains(&Assumption::MoreAccesses(vec![0])), "{more}: {assumptions:?}");
    }
}

/// A certificate cannot keep silent about it.
#[test]
fn a_forged_certificate() {
    let solver = Solver::default();
    let a = "bb0:\n r11 = 1\n mem64[rsi] = 1\n mem64[rsi] = 2\n if rdx == 0 goto bb1 else bb2\nbb1:\n trap 3\nbb2:\n rcx = 0\n rax = 0\n goto bb3\nbb3:\n if rcx <u zx64(rdi[3:0]) goto bb4 else bb5\nbb4:\n r8 = mem64[rsi + rcx * 8]\n rax = rax + r8\n rcx = rcx + 1\n goto bb3\nbb5:\n RET";
    let b = a.replace("r11 = 1\n mem64[rsi] = 1", "r11 = 2");
    let (a, b) = (function("sysv", a), function("sysv", &b));
    let (good, _) = proof(&a, &b, &options());
    let r11 = Loc::Reg(11);
    let hidden = [Claim::Same(r11), Claim::Stores, Claim::Trap(3)];
    assert_eq!(good.open, BTreeSet::from(hidden));
    let made = |c: &Certificate| firefly_prove::certificate::make([&a, &b], &c.proof, c.max_terms);
    for claim in hidden {
        let mut c = good.clone();
        c.open.remove(&claim);
        assert!(c.verify(&solver).is_err(), "{claim:?}");
        // Not even with the question that belongs to it, as its answer is another one.
        (c.questions, c.merges) = made(&c).unwrap().close(&c.open);
        let e = c.verify(&solver).unwrap_err().to_string();
        assert!(e.contains("is refuted"), "{claim:?}: {e}");
    }
    // What was not asked cannot be open.
    for claim in [Claim::Same(Loc::Reg(9)), Claim::Trap(4)] {
        let mut c = good.clone();
        c.open.insert(claim);
        assert!(c.verify(&solver).is_err(), "{claim:?}");
    }
    // That a register is the same at a cut has to be shown.
    let cut = good.proof.cuts.iter().position(|c| !c.same.is_empty()).unwrap();
    assert!(!good.proof.cuts[cut].same.contains(&r11));
    let mut c = good.clone();
    c.proof.cuts.iter_mut().skip(1).for_each(|x| x.same.push(r11));
    c.questions = made(&c).unwrap().questions;
    assert!(c.recheck(&solver).unwrap_err().to_string().contains("r11"));
    // And it is said of registers that nobody promises, and of which the relation says nothing.
    let with = |same: Vec<Loc>| {
        let mut c = good.clone();
        c.proof.cuts[cut].same = same;
        made(&c)
    };
    for l in [Loc::Reg(0), Loc::Reg(1), Loc::Reg(3), Loc::Reg(4), Loc::Tmp(0, 64), Loc::Flag(firefly_ir::Flag::Cf)] {
        assert!(with(vec![l]).is_err(), "{l}");
    }
    // A long list would only cost time and memory.
    assert!(with(vec![Loc::Reg(9); 3]).is_ok());
    assert!(with(vec![Loc::Reg(9); 1000]).is_err());
}

/// A part that is checked only up to a bound says the same, and nothing about the runs that go beyond it.
#[test]
fn a_bounded_check_names_it_too() {
    let sum = |s: &str| {
        function(
            "sysv",
            &format!(
                "bb0:\n {s}\n rax = 0\n rcx = 0\n goto bb1\nbb1:\n if rcx == rdi goto bb3 else bb2\nbb2:\n rcx = rcx + 1\n rax = rax + rcx\n goto bb1\nbb3:\n rcx = 0\n RET"
            ),
        )
    };
    let formula = |s: &str| {
        function(
            "sysv",
            &format!(
                "bb0:\n {s}\n rcx = 0\n rax = ite(rdi[0:0] == 0:1, (rdi >>u 1) * (rdi + 1), rdi * ((rdi + 1) >>u 1))\n RET"
            ),
        )
    };
    let o = Options { runs: 60, total_ms: 30_000, ..options() };
    let of = |a: &str, b: &str| match check(&sum(a), &formula(b), &o).unwrap().verdict {
        Verdict::Bounded { assumptions, .. } => named(&assumptions),
        v => panic!("{v:?}"),
    };
    assert_eq!(of("r8 = 1", "r8 = 1"), nothing());
    let both = Named { stores: true, ..regs(&["r8"]) };
    assert_eq!(of("r8 = 1\n mem64[rsi] = 1\n mem64[rsi] = 2", "r8 = 2\n mem64[rsi] = 2"), both);
}
