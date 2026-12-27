//! What is shown for a part of the inputs only is never called proven.

mod common;

use common::{options, refused_with};
use firefly_prove::{Options, Verdict};

fn r(s: &str) -> String {
    s.replace("RET", "t9:64 = mem64[rsp]\n rsp = rsp + 8\n ret t9:64")
}

const SUM: &str = "bb0:\n rax = 0\n rcx = 0\n goto bb1\nbb1:\n if rcx == rdi goto bb3 else bb2\nbb2:\n rcx = rcx + 1\n rax = rax + rcx\n goto bb1\nbb3:\n rcx = 0\n RET";
/// The same without a loop.
const FORMULA: &str =
    "bb0:\n rcx = 0\n rax = ite(rdi[0:0] == 0:1, (rdi >>u 1) * (rdi + 1), rdi * ((rdi + 1) >>u 1))\n RET";

fn quick() -> Options {
    Options { runs: 60, total_ms: 30_000, unroll: 4, ..options() }
}

#[test]
fn a_loop_against_a_formula() {
    let v = refused_with(&r(SUM), &r(FORMULA), &quick()).verdict;
    let Verdict::Bounded { limit, why, .. } = &v else { panic!("{v:?}") };
    assert_eq!(limit, "neither function goes back in a loop more than 4 times");
    assert!(why.starts_with("the original has a loop that the other side has not"), "{why}");
    let v = refused_with(&r(SUM), &r(FORMULA), &Options { unroll: 0, ..quick() }).verdict;
    assert_eq!(v.word(), "unknown");
}

#[test]
fn a_difference_inside_the_bound_is_found() {
    // Wrong only in the round after the third, and only for one value that no run tries.
    let bad = FORMULA.replace(" RET", " rax = ite((rdi == 3) & (rsi * 7 == 0x123456789abcdf1), 5, rax)\n RET");
    let v = refused_with(&r(SUM), &r(&bad), &quick()).verdict;
    let Verdict::Refuted(c) = &v else { panic!("{v:?}") };
    assert!(c.difference.contains("rax"), "{}", c.difference);
}

#[test]
fn a_difference_beyond_the_bound_is_not_hidden() {
    let bad = FORMULA.replace(" RET", " rax = ite((rdi == 7) & (rsi * 7 == 0x123456789abcdf1), 5, rax)\n RET");
    let v = refused_with(&r(SUM), &r(&bad), &quick()).verdict;
    assert_eq!(v.word(), "bounded", "{v:?}");
    let v = refused_with(&r(SUM), &r(&bad), &Options { unroll: 8, ..quick() }).verdict;
    assert_eq!(v.word(), "refuted", "{v:?}");
}

#[test]
fn a_loop_that_never_ends_inside_the_bound_says_nothing_about_the_rest() {
    let bad = "bb0:\n rax = 0\n rcx = 0\n if rdi <=u 4 goto bb1 else bb4\nbb1:\n if rcx == rdi goto bb3 else bb2\nbb2:\n rcx = rcx + 1\n rax = rax + rcx\n goto bb1\nbb3:\n rcx = 0\n RET\nbb4:\n goto bb4";
    let v = refused_with(&r(SUM), &r(bad), &Options { runs: 0, ..quick() }).verdict;
    assert_eq!(v.word(), "bounded", "{v:?}");
}

#[test]
fn a_product_that_is_too_hard() {
    // The number is the product of two primes between 2^31 and 2^32, so the two differ for two inputs only.
    let a = "bb0:\n t0:1 = (zx64(rdi[31:0]) * zx64(rsi[31:0])) == 0x60274b12abd7a179\n rax = ite(t0:1, 7, 8)\n RET";
    let b = "bb0:\n rax = 8\n RET";
    let o = Options { total_ms: 8_000, ..quick() };
    let v = refused_with(&r(a), &r(b), &o).verdict;
    match &v {
        Verdict::Bounded { limit, .. } => {
            assert_eq!(limit, "the registers at the entry, but for rsp, are below 2^8");
        }
        // The solver may factor it in time.
        v => assert_eq!(v.word(), "refuted", "{v:?}"),
    }
}
