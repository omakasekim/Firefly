//! What the caller sets as a limit holds, however large the functions are.

mod common;

use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};
use std::time::{Duration, Instant};

use common::{f, options};
use firefly_prove::{Error, Options, Verdict, check};

/// Loops around loops as a compiler writes them without optimizing: everything is in the frame, and each counter has a
/// bound that is a number. Beside them stand `more` other values.
fn nest(depth: usize, more: usize) -> String {
    let slot = |k: usize| format!("mem64[rsp - {}]", 8 * k + 8);
    let (rax, rdi) = (slot(depth), slot(depth + 1));
    let mut s = format!("bb0:\n {rax} = 0\n {rdi} = rdi\n");
    for k in 0..more {
        s += &format!(" {} = {}\n", slot(depth + 2 + k), k * k + 3);
    }
    s += &format!(" {} = 0\n goto bb1\n", slot(0));
    // For each loop the test, what comes before the next one, and the step.
    let (test, inner, step) = (|k: usize| 3 * k + 1, |k: usize| 3 * k + 2, |k: usize| 3 * k + 3);
    let out = 3 * depth + 1;
    for k in 0..depth {
        let after = if k == 0 { out } else { step(k - 1) };
        s += &format!("bb{}:\n if {} <u {} goto bb{} else bb{after}\n", test(k), slot(k), 40 + k, inner(k));
        s += &format!("bb{}:\n", inner(k));
        if k + 1 < depth {
            s += &format!(" {} = 0\n goto bb{}\n", slot(k + 1), test(k + 1));
        } else {
            s += &format!(" rcx = {rdi}\n {rax} = {rax} * 5 + mem64[rcx + {} * 8]\n goto bb{}\n", slot(k), step(k));
        }
        s += &format!("bb{}:\n {} = {} + 1\n goto bb{}\n", step(k), slot(k), slot(k), test(k));
    }
    s + &format!("bb{out}:\n rax = {rax}\n t9:64 = mem64[rsp]\n rsp = rsp + 8\n ret t9:64")
}

#[test]
fn the_time_is_kept() {
    // The more values may be told apart, the longer it takes to find out which of them matter.
    let (a, b) = (f(&nest(5, 120)), f(&nest(5, 120).replace("* 5 +", "* 7 +")));
    let start = Instant::now();
    let r = check(&a, &b, &Options { total_ms: 2000, runs: 0, unroll: 0, ..options() }).unwrap();
    let took = start.elapsed();
    assert!(!r.verdict.proven());
    // Much more than it should be, as other programs may keep the machine busy.
    assert!(took < Duration::from_secs(12), "{took:?}");
}

#[test]
fn a_loop_nest_without_optimizing() {
    let a = f(&nest(2, 6));
    let r = check(&a, &a, &options()).unwrap();
    assert!(matches!(r.verdict, Verdict::Proven { .. }), "{:?}", r.verdict);
}

#[test]
fn somebody_who_does_not_want_to_wait() {
    let cancel = Arc::new(AtomicBool::new(true));
    let a = f(&nest(2, 2));
    let o = Options { cancel: Some(cancel.clone()), ..options() };
    assert!(matches!(check(&a, &a, &o), Err(Error::Cancelled)));
    cancel.store(false, Ordering::Relaxed);
    assert!(check(&a, &a, &o).is_ok());
}
