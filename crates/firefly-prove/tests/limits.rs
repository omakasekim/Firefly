//! What the caller sets as a limit holds, however large the functions are.

mod common;

use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};
use std::time::{Duration, Instant};

use common::mutate::copies;
use common::{f, options};
use firefly_ir::Function;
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

/// Loops one after the other, each with so many decisions in a round.
fn row(loops: usize, ways: usize) -> String {
    let size = 3 * ways + 2;
    let mut s = String::from("bb0:\n rax = 0\n rcx = 0\n goto bb1\n");
    for k in 0..loops {
        let (test, step) = (1 + k * size, k * size + size);
        s += &format!(
            "bb{test}:\n if rcx <u zx64(rdi[{}:{}]) goto bb{} else bb{}\n",
            4 * k + 2,
            4 * k,
            test + 1,
            step + 1
        );
        for w in 0..ways {
            let at = test + 1 + 3 * w;
            s += &format!("bb{at}:\n if rsi[{w}:{w}] == 1 goto bb{} else bb{}\n", at + 1, at + 2);
            s += &format!("bb{}:\n rax = rax * 3 + {w}\n goto bb{}\n", at + 1, at + 3);
            s += &format!("bb{}:\n rax = rax ^ mem64[rdx + rcx * 8]\n goto bb{}\n", at + 2, at + 3);
        }
        s += &format!("bb{step}:\n rsi = rsi * 5 + rcx\n rcx = rcx + 1\n goto bb{test}\n");
    }
    s + &format!("bb{}:\n t9:64 = mem64[rsp]\n rsp = rsp + 8\n ret t9:64", loops * size + 1)
}

fn in_time(a: &Function, b: &Function) {
    let start = Instant::now();
    let r = check(a, b, &Options { total_ms: 2000, runs: 0, unroll: 0, ..options() }).unwrap();
    let took = start.elapsed();
    assert!(!r.verdict.proven());
    // Much more than it should be, as other programs may keep the machine busy.
    assert!(took < Duration::from_secs(12), "{took:?}");
}

#[test]
fn the_time_is_kept() {
    // The more values may be told apart, the longer it takes to find out which of them matter.
    in_time(&f(&nest(5, 120)), &f(&nest(5, 120).replace("* 5 +", "* 7 +")));
}

/// There are many ways in which the loops of the two sides might go together, and none of them is right.
#[test]
fn the_time_is_kept_with_rounds_that_do_not_fit() {
    let (a, b) = (f(&row(6, 8)), f(&row(6, 8).replace("rsi * 5 + rcx", "rsi * 5 - rcx")));
    in_time(&a, &copies(&b, 3, false));
    in_time(&copies(&a, 2, true), &copies(&b, 5, false));
    in_time(&f(&row(1, 60)), &copies(&f(&row(3, 20)), 4, false));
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
