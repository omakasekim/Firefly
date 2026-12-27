//! Memory that the candidate reads or writes where the original does not could be missing. Such a candidate is refused, or
//! the proof says in which blocks that is so.

mod common;

use common::random::Rng;
use common::{f, options, oracle, run};
use firefly_prove::{Assumption, Certificate, Options, Solver, Verdict, kernel::Claim};

fn r(s: &str) -> String {
    s.replace("RET", "t9:64 = mem64[rsp]\n rsp = rsp + 8\n ret t9:64")
}

/// The blocks of the candidate that are said to use more than the original.
fn blocks(assumptions: &[Assumption]) -> Vec<usize> {
    let blocks = |a: &Assumption| if let Assumption::MoreAccesses(b) = a { Some(b.clone()) } else { None };
    assumptions.iter().find_map(blocks).unwrap_or_default()
}

/// The proof where nothing is assumed of the frame, and what it names.
fn flat(a: &str, b: &str) -> (Certificate, Vec<usize>) {
    let o = Options { private_frame: false, ..options() };
    let Verdict::Proven { assumptions, certificate } = run(a, b, &o).verdict else { panic!("not proven:\n{a}\n{b}") };
    (*certificate, blocks(&assumptions))
}

/// The same with what another interpreter sees. With a private frame there is no proof, because a pointer that the
/// original does not use could lead there, or it names the same blocks.
fn more(a: &str, b: &str) -> Vec<usize> {
    let (a, b) = (r(a), r(b));
    let more = flat(&a, &b).1;
    let seen = oracle::more(&f(&a), &f(&b), &mut Rng(7), 300);
    assert!(more.is_empty() || seen.is_some(), "named, but never seen:\n{a}\n{b}");
    assert!(!more.is_empty() || seen.is_none(), "not named: {seen:?}\n{a}\n{b}");
    match run(&a, &b, &options()).verdict {
        Verdict::Proven { assumptions, .. } => assert_eq!(blocks(&assumptions), more, "{a}\n{b}"),
        v => assert!(!more.is_empty() && v.word() == "unknown", "{v:?}\n{a}\n{b}"),
    }
    more
}

const NONE: [usize; 0] = [];
const NULL: &str = "bb0:\n rax = 0\n if rdi == 0 goto bb2 else bb1\nbb1:\n rax = mem64[rdi]\n goto bb2\nbb2:\n RET";

#[test]
fn a_load_before_the_test_for_null() {
    let early = "bb0:\n t0:64 = mem64[rdi]\n rax = ite(rdi == 0, 0, t0:64)\n RET";
    assert_eq!(more(NULL, early), [0]);
    // One access less is no fault more, and only one arm of a choice is executed.
    assert_eq!(more(early, NULL), NONE);
    assert_eq!(more(NULL, "bb0:\n rax = ite(rdi == 0, 0, mem64[rdi])\n RET"), NONE);
    assert_eq!(more(NULL, NULL), NONE);
    assert_eq!(more("bb0:\n rax = 0\n RET", "bb0:\n rax = mem64[rdi] & 0\n RET"), [0]);
}

/// A certificate cannot keep silent about it.
#[test]
fn a_certificate_says_what_is_open() {
    let early = r("bb0:\n t0:64 = mem64[rdi]\n rax = ite(rdi == 0, 0, t0:64)\n RET");
    let (good, _) = flat(&r(NULL), &early);
    let solver = Solver::default();
    assert!(good.open.contains(&Claim::Access(0)));
    let mut c = good.clone();
    c.open.clear();
    assert!(c.verify(&solver).is_err());
    // Nor speak of something that was not asked.
    for claim in [Claim::Access(1), Claim::Access(usize::MAX), Claim::Same(firefly_ir::Loc::Reg(9))] {
        let mut c = good.clone();
        c.open.insert(claim);
        assert!(c.verify(&solver).is_err(), "{claim:?}");
    }
}

#[test]
fn each_byte_counts() {
    let (whole, halves) = ("bb0:\n rax = mem64[rdi]\n RET", "bb0:\n rax = cat(mem32[rdi + 4], mem32[rdi])\n RET");
    assert_eq!(more(whole, halves), NONE);
    assert_eq!(more(halves, whole), NONE);
    let low = "bb0:\n rax = zx64(mem32[rdi])\n RET";
    assert_eq!(more(low, "bb0:\n rax = mem64[rdi] & 0xffffffff\n RET"), [0]);
    assert_eq!(more(low, "bb0:\n rax = mem64[rdi - 4] >>u 32\n RET"), [0]);
    assert_eq!(more(whole, "bb0:\n rax = mem64[rdi] + zx64(mem8[rdi + 7]) - zx64(mem8[rdi + 7])\n RET"), NONE);
    assert_eq!(more(whole, "bb0:\n rax = mem64[rdi] + zx64(mem8[rdi + 8]) - zx64(mem8[rdi + 8])\n RET"), [0]);
    // At the end of all addresses.
    assert_eq!(
        more(
            "bb0:\n rax = mem64[0xfffffffffffffffc]\n RET",
            "bb0:\n rax = cat(mem32[0], mem32[0xfffffffffffffffc])\n RET"
        ),
        NONE
    );
}

#[test]
fn a_store_needs_a_store() {
    let load = "bb0:\n rax = mem64[rdi]\n RET";
    assert_eq!(more(load, "bb0:\n rax = mem64[rdi]\n mem64[rdi] = rax\n RET"), [0]);
    let store = "bb0:\n mem64[rdi] = rsi\n rax = rsi\n RET";
    assert_eq!(more(store, "bb0:\n mem64[rdi] = rsi\n rax = mem64[rdi]\n RET"), NONE);
    assert_eq!(more(store, "bb0:\n mem64[rdi] = 0\n mem64[rdi] = rsi\n rax = rsi\n RET"), NONE);
}

#[test]
fn the_same_address_in_other_words() {
    let a = "bb0:\n rax = mem64[rdi + rsi * 8]\n RET";
    assert_eq!(more(a, "bb0:\n rax = mem64[(rsi << 3) + rdi]\n RET"), NONE);
    // Here a solver has to say it.
    assert_eq!(more(a, "bb0:\n rcx = rsi * 8\n rax = mem64[(rdi ^ rcx) + ((rdi & rcx) << 1)]\n RET"), NONE);
    let b = "bb0:\n if rdx == rdi goto bb1 else bb2\nbb1:\n rax = mem64[rdx]\n goto bb3\nbb2:\n rax = 0\n goto bb3\nbb3:\n RET";
    assert_eq!(more(b, &b.replace("mem64[rdx]", "mem64[rdi]")), NONE);
    assert_eq!(more(b, &b.replace("rax = 0", "rax = mem64[rdi] * 0")), [2]);
}

#[test]
fn loops() {
    let once = "bb0:\n t0:64 = mem64[rsi]\n rcx = zx64(rdi[2:0])\n rax = 0\n goto bb1\nbb1:\n if rcx == 0 goto bb3 else bb2\nbb2:\n rax = rax * 3 + t0:64\n rcx = rcx - 1\n goto bb1\nbb3:\n RET";
    let each = "bb0:\n rcx = zx64(rdi[2:0])\n rax = 0\n goto bb1\nbb1:\n if rcx == 0 goto bb3 else bb2\nbb2:\n rax = rax * 3 + mem64[rsi]\n rcx = rcx - 1\n goto bb1\nbb3:\n RET";
    assert_eq!(more(each, each), NONE);
    // If there are no rounds, the original reads nothing.
    assert_eq!(more(each, once), [0]);
}

/// The original has read it, but in another part of the run. This is not looked for, and so it is named.
#[test]
fn an_access_in_another_segment_is_named() {
    let once = r(
        "bb0:\n t0:64 = mem64[rsi]\n rcx = zx64(rdi[2:0])\n rax = 0\n goto bb1\nbb1:\n if rcx == 0 goto bb3 else bb2\nbb2:\n rax = rax * 3 + t0:64\n rcx = rcx - 1\n goto bb1\nbb3:\n RET",
    );
    let each = r(
        "bb0:\n rcx = zx64(rdi[2:0])\n rax = 0\n goto bb1\nbb1:\n if rcx == 0 goto bb3 else bb2\nbb2:\n rax = rax * 3 + mem64[rsi]\n rcx = rcx - 1\n goto bb1\nbb3:\n RET",
    );
    let Verdict::Proven { assumptions, .. } = run(&once, &each, &options()).verdict else { panic!() };
    assert!(assumptions.contains(&Assumption::MoreAccesses(vec![2])), "{assumptions:?}");
}

#[test]
fn the_stack() {
    // The frame and the return address are there for everybody, and arguments only if the original uses them.
    let plain = "bb0:\n rax = rdi\n RET";
    assert_eq!(more(plain, "bb0:\n mem64[rsp - 0x100] = rdi\n rax = mem64[rsp - 0x100] + mem64[rsp] * 0\n RET"), NONE);
    let array = "bb0:\n mem64[rsp - 0x10] = rdi\n mem64[rsp - 8] = rdi\n rax = mem64[rsp - 0x10 + (rsi & 1) * 8]\n RET";
    assert_eq!(more(plain, array), NONE);
    assert_eq!(more(array, array), NONE);
    assert_eq!(more(plain, "bb0:\n rax = rdi + mem64[rsp + 8] * 0\n RET"), [0]);
    let argument = "bb0:\n rax = mem64[rsp + 8]\n RET";
    assert_eq!(more(argument, "bb0:\n rax = mem64[rsp + 8] + mem64[rsp + 4] * 0\n RET"), NONE);
}

/// The 32 bytes above the return address belong to a function on Windows.
#[test]
fn the_home_space() {
    let windows = |s: &str| firefly_ir::text::parse(&format!("fn f @ 0x1000 windows {{\n{}\n}}", r(s))).unwrap();
    let plain = windows("bb0:\n rax = rcx\n RET");
    let named = |b: &str| {
        let b = windows(b);
        let v = firefly_prove::check(&plain, &b, &options()).unwrap().verdict;
        let Verdict::Proven { assumptions, .. } = v else { panic!("{v:?}\n{b}") };
        assumptions.contains(&Assumption::MoreAccesses(vec![0]))
    };
    assert!(!named("bb0:\n mem64[rsp + 0x20] = rcx\n rax = mem64[rsp + 0x20]\n RET"));
    assert!(named("bb0:\n rax = rcx + mem64[rsp + 0x28] * 0\n RET"));
}

/// The callee could end the run, so an access before the call is not one after it.
#[test]
fn before_a_call_and_after() {
    let with = |before: &str, after: &str| {
        format!(
            "bb0:\n rsp = rsp - 0x18\n mem64[rsp + 0x10] = rbx\n rbx = rsi\n {before}\n call 0x4000 then bb1\nbb1:\n {after}\n rbx = mem64[rsp + 0x10]\n rsp = rsp + 0x18\n RET"
        )
    };
    let (after, both) = (with("r8 = 0", "rax = mem64[rbx]"), with("r8 = mem64[rsi] * 0", "rax = mem64[rbx]"));
    assert_eq!(more(&after, &after), NONE);
    assert_eq!(more(&both, &after), NONE);
    assert_eq!(flat(&r(&after), &r(&both)).1, [0]);
}
