//! Loops and calls: the relation between the two sides has to be found.

mod common;

use common::{options, proven, refused, refused_with, refuted, run};
use firefly_prove::{Assumption, Options, StackArgs, Verdict};

fn r(s: &str) -> String {
    s.replace("RET", "t9:64 = mem64[rsp]\n rsp = rsp + 8\n ret t9:64")
}

const SUM: &str = "bb0:\n rax = 0\n rcx = 0\n goto bb1\nbb1:\n if rcx == rdi goto bb3 else bb2\nbb2:\n rax = rax + rcx * 3\n rcx = rcx + 1\n goto bb1\nbb3:\n RET";

#[test]
fn a_sum_and_its_obfuscation() {
    let a = r(SUM);
    proven(&a, &a);
    // The counter lies in the frame, xored with a constant; the sum is an MBA.
    let b = r(
        "bb0:\n mem64[rsp - 8] = 0x55\n mem64[rsp - 16] = 0\n goto bb1\nbb1:\n t0:64 = mem64[rsp - 8] ^ 0x55\n if t0:64 == rdi goto bb3 else bb2\nbb2:\n t1:64 = t0:64 * 3\n t2:64 = mem64[rsp - 16]\n mem64[rsp - 16] = (t2:64 ^ t1:64) + 2 * (t2:64 & t1:64)\n mem64[rsp - 8] = (t0:64 + 1) ^ 0x55\n goto bb1\nbb3:\n rax = mem64[rsp - 16]\n rcx = rdi\n RET",
    );
    proven(&a, &b);
    proven(&b, &a);
    refuted(&a, &b.replace("* 3", "* 5"));
    refuted(&a, &b.replace("+ 1) ^", "+ 2) ^"));
    refused(&a, &b.replace("mem64[rsp - 16] = 0\n", "mem64[rsp - 16] = 1\n"));
}

#[test]
fn a_rotated_loop() {
    let a = r(SUM);
    let b = r(
        "bb0:\n rax = 0\n rcx = 0\n if rdi == 0 goto bb2 else bb1\nbb1:\n rax = rax + rcx * 3\n rcx = rcx + 1\n if rcx == rdi goto bb2 else bb1\nbb2:\n RET",
    );
    proven(&a, &b);
    proven(&b, &a);
    // Runs once even for 0.
    refused(&a, &b.replace("if rdi == 0 goto bb2 else bb1", "goto bb1"));
}

#[test]
fn a_pointer_instead_of_an_index() {
    let a = r(
        "bb0:\n rax = 0\n rcx = 0\n goto bb1\nbb1:\n if rcx <u rsi goto bb2 else bb3\nbb2:\n rax = rax + zx64(mem32[rdi + rcx * 4])\n rcx = rcx + 1\n goto bb1\nbb3:\n RET",
    );
    let b = r(
        "bb0:\n rax = 0\n rcx = rsi\n r8 = rdi\n goto bb1\nbb1:\n if rcx == 0 goto bb3 else bb2\nbb2:\n rax = rax + zx64(mem32[r8])\n r8 = r8 + 4\n rcx = rcx - 1\n goto bb1\nbb3:\n RET",
    );
    proven(&a, &b);
    refused(&a, &b.replace("r8 + 4", "r8 + 8"));
}

/// The original reads a key once, the other side in every round. That this address is not in the frame is known only from
/// what the original did before the loop.
#[test]
fn a_load_that_moved_into_the_loop() {
    let a = r(
        "bb0:\n mem64[rsp - 16] = rdx\n t0:64 = mem64[rsi + 8]\n rcx = 0\n rax = 0\n goto bb1\nbb1:\n if rcx <u zx64(rdi[7:0]) goto bb2 else bb3\nbb2:\n rax = rax * 3 + t0:64\n rcx = rcx + 1\n goto bb1\nbb3:\n rax = rax ^ mem64[rsp - 16]\n RET",
    );
    let moved = |s: &str| s.replace(" t0:64 = mem64[rsi + 8]\n", "").replace("+ t0:64", "+ mem64[rsi + 8]");
    let b = moved(&a);
    let far = |a: &str, b: &str| {
        let Verdict::Proven { certificate, .. } = proven(a, b).verdict else { unreachable!() };
        assert!(certificate.proof.cuts.iter().any(|c| !c.relation.far.is_empty()));
    };
    far(&a, &b);
    refuted(&a, &b.replace("rsi + 8", "rsi + 9"));
    // The same from an inner loop, through the relation of the outer one.
    let a = r(
        "bb0:\n mem64[rsp - 16] = rdx\n t0:64 = mem64[rsi + 8]\n rcx = 0\n rax = 0\n goto bb1\nbb1:\n if rcx <u zx64(rdi[3:0]) goto bb2 else bb6\nbb2:\n r8 = 0\n goto bb3\nbb3:\n if r8 <u rcx goto bb4 else bb5\nbb4:\n rax = rax * 3 + t0:64\n r8 = r8 + 1\n goto bb3\nbb5:\n rcx = rcx + 1\n goto bb1\nbb6:\n rax = rax ^ mem64[rsp - 16]\n RET",
    );
    far(&a, &moved(&a));
}

/// One side fills a register with copies of a byte before the loop, the other makes them anew in every round.
#[test]
fn copies_of_a_byte() {
    let four = |x: &str| format!("cat({x}[7:0], cat({x}[7:0], cat({x}[7:0], {x}[7:0])))");
    let body = |before: &str, value: &str| {
        r(&format!(
            "bb0:\n rcx = 0\n{before} goto bb1\nbb1:\n if rcx <u zx64(rdx[7:0]) goto bb2 else bb3\nbb2:\n mem64[rdi + rcx * 8] = {value}\n rcx = rcx + 1\n goto bb1\nbb3:\n rax = rdi\n RET"
        ))
    };
    let (rsi, half) = (four("rsi"), four("t0:32"));
    let a = body(&format!(" t0:32 = {rsi}\n xmm3 = zx128(cat(t0:32, t0:32))\n"), "xmm3[63:0]");
    let b = body(&format!(" t0:32 = {rsi}\n"), "cat(t0:32, t0:32)");
    let c = body("", &format!("cat({rsi}, {rsi})"));
    for (a, b) in [(&a, &b), (&b, &a), (&a, &c), (&c, &a)] {
        proven(a, b);
    }
    refuted(&a, &body(&format!(" t0:32 = {rsi}\n"), "cat(t0:32, t0:32 + 1)"));
    refuted(&a, &body(" t0:32 = 0\n", &format!("cat({rsi}, {half})")));
}

/// The candidate reads through a pointer that the original never uses. It may point into the frame, where the candidate
/// itself has changed what stands there.
#[test]
fn a_pointer_that_the_original_does_not_use() {
    let a = r(
        "bb0:\n mem64[rsp - 16] = rdx\n rcx = 0\n rax = 0\n goto bb1\nbb1:\n if rcx <u zx64(rdi[7:0]) goto bb2 else bb3\nbb2:\n rax = rax * 3 + rcx\n rcx = rcx + 1\n goto bb1\nbb3:\n rax = rax ^ mem64[rsp - 16]\n RET",
    );
    let b = a
        .replace(" mem64[rsp - 16] = rdx\n", " t0:64 = mem64[r8]\n mem64[rsp - 16] = rdx\n")
        .replace("* 3 + rcx", "* 3 + rcx + mem64[r8] - t0:64");
    refused(&a, &b);
    refused_with(&a, &b, &Options { runs: 0, ..options() });
    // The original reads there too, but only after the loop and not on every way: when the candidate needs it, nothing is
    // known yet.
    let late = |s: &str| {
        s.replace(
            "rax = rax ^ mem64[rsp - 16]",
            "rax = rax ^ mem64[rsp - 16]\n if rdi[7:0] == 9 goto bb4 else bb5\nbb4:\n trap 3\nbb5:\n t1:64 = mem64[r8]",
        )
    };
    proven(&late(&a), &late(&a));
    refused(&late(&a), &late(&b));
}

const FLAT: &str = "bb0:\n t0:32 = 7\n goto bb1\nbb1:\n switch zx64(t0:32) { 7: bb2, 13: bb3, 21: bb4, 99: bb5, else: bb6 }\nbb2:\n rax = 0\n rcx = 0\n t0:32 = 13\n goto bb1\nbb3:\n t0:32 = ite(rcx <u rdi, 21:32, 99:32)\n goto bb1\nbb4:\n rax = rax + mem64[rsi + rcx * 8]\n rcx = rcx + 1\n t0:32 = t0:32 ^ 24\n goto bb1\nbb5:\n RET\nbb6:\n trap 3";
const PLAIN: &str = "bb0:\n rax = 0\n rcx = 0\n goto bb1\nbb1:\n if rcx <u rdi goto bb2 else bb3\nbb2:\n rax = rax + mem64[rsi + rcx * 8]\n rcx = rcx + 1\n goto bb1\nbb3:\n RET";

#[test]
fn a_flattened_loop() {
    let (a, b) = (r(FLAT), r(PLAIN));
    proven(&a, &b);
    proven(&b, &a);
    refuted(&a, &b.replace("rcx + 1", "rcx + 2"));
    refused(&a, &b.replace("rcx <u rdi", "rcx <=u rdi"));
    refused(&a, &b.replace("rcx <u rdi", "rcx <s rdi"));
}

#[test]
fn a_flattened_function_without_loops() {
    let a = r(
        "bb0:\n mem32[rsp - 4] = 1\n goto bb1\nbb1:\n t0:32 = mem32[rsp - 4]\n if t0:32 == 1 goto bb2 else bb3\nbb2:\n mem32[rsp - 4] = ite(rdi == 5, 2:32, 3:32)\n goto bb1\nbb3:\n if t0:32 == 2 goto bb4 else bb5\nbb4:\n rax = 100\n mem32[rsp - 4] = 4\n goto bb1\nbb5:\n if t0:32 == 3 goto bb6 else bb7\nbb6:\n rax = 200\n mem32[rsp - 4] = 4\n goto bb1\nbb7:\n RET",
    );
    proven(&a, &r("bb0:\n rax = ite(rdi == 5, 100, 200)\n RET"));
    refuted(&a, &r("bb0:\n rax = ite(rdi == 6, 100, 200)\n RET"));
}

#[test]
fn termination_counts() {
    let a = r("bb0:\n rax = 0\n RET");
    let b = r("bb0:\n rax = 0\n if rdi == 77 goto bb1 else bb2\nbb1:\n goto bb1\nbb2:\n RET");
    refuted(&a, &b);
    refuted(&b, &a);
    // Both wait for ever in the same case.
    proven(&b, &b);
    proven(&b, &r("bb0:\n if rdi == 77 goto bb1 else bb2\nbb1:\n rcx = 1\n goto bb1\nbb2:\n rax = 0\n RET"));
    // One ends after a very long time, the other never.
    let slow =
        r("bb0:\n rcx = 1\n goto bb1\nbb1:\n rcx = rcx + 1\n if rcx == 0 goto bb2 else bb1\nbb2:\n rax = 0\n RET");
    let never =
        r("bb0:\n rcx = 1\n goto bb1\nbb1:\n rcx = rcx + 2\n if rcx == 0 goto bb2 else bb1\nbb2:\n rax = 0\n RET");
    refused(&slow, &never);
}

#[test]
fn a_store_that_is_missing_in_one_round() {
    let a = r(
        "bb0:\n rcx = 0\n goto bb1\nbb1:\n if rcx == rsi goto bb3 else bb2\nbb2:\n mem8[rdi + rcx] = 0\n rcx = rcx + 1\n goto bb1\nbb3:\n rax = 0\n RET",
    );
    let b = r(
        "bb0:\n rcx = 0\n goto bb1\nbb1:\n if rcx == rsi goto bb3 else bb2\nbb2:\n if rcx == 0x100000000 goto bb4 else bb5\nbb3:\n rax = 0\n RET\nbb4:\n rcx = rcx + 1\n goto bb1\nbb5:\n mem8[rdi + rcx] = 0\n goto bb4",
    );
    proven(&a, &a);
    refused(&a, &b);
}

const CALLS: &str = "bb0:\n rsp = rsp - 8\n mem64[rsp] = rbx\n rbx = rdi\n rdi = rsi\n call 0x4000 then bb1\nbb1:\n rax = rax + rbx\n rbx = mem64[rsp]\n rsp = rsp + 8\n RET";

#[test]
fn calls() {
    let a = r(CALLS);
    proven(&a, &a);
    // The saved value is in another register.
    let b = r(
        "bb0:\n rsp = rsp - 8\n mem64[rsp] = r12\n r12 = rdi\n rdi = rsi\n call 0x4000 then bb1\nbb1:\n rax = r12 + rax\n r12 = mem64[rsp]\n rsp = rsp + 8\n RET",
    );
    let o = Options { stack_args: StackArgs::AssumeNone, ..options() };
    let v = run(&a, &b, &o).verdict;
    assert!(v.proven(), "{v:?}");
    refuted(&a, &a.replace("0x4000", "0x4001"));
    refuted(&a, &a.replace("rdi = rsi", "rdi = rsi + 1"));
    refuted(&a, &a.replace("rdi = rsi", "rdi = rsi\n mem64[rsi] = 1"));
    refused(&a, &r("bb0:\n t0:64 = rdi\n rdi = rsi\n goto bb1\nbb1:\n rax = t0:64\n RET"));
    // What a volatile register held is gone.
    refused(&a, &a.replace("rbx = rdi", "rbx = rdi\n r8 = rdi").replace("rax = rax + rbx", "rax = rax + r8"));
    // Memory may have changed.
    let load = |s: &str| {
        r(&format!(
            "bb0:\n t0:64 = mem64[rsi]\n rsp = rsp - 8\n call 0x4000 then bb1\nbb1:\n rsp = rsp + 8\n rax = {s}\n RET"
        ))
    };
    proven(&load("mem64[0x9000]"), &load("mem64[0x9000]"));
    refused(&load("mem64[0x9000]"), &load("mem64[0x9001]"));
    refused(&load("t0:64"), &load("t0:64 + 1"));
}

#[test]
fn stack_arguments() {
    let a = r(
        "bb0:\n rsp = rsp - 24\n mem64[rsp] = rsi\n mem64[rsp + 8] = rdi\n call 0x4000 then bb1\nbb1:\n rax = mem64[rsp + 8]\n rsp = rsp + 24\n RET",
    );
    let b = r(
        "bb0:\n rsp = rsp - 24\n mem64[rsp + 8] = rdi\n call 0x4000 then bb1\nbb1:\n rax = mem64[rsp + 8]\n rsp = rsp + 24\n RET",
    );
    proven(&a, &a);
    // By itself, dropping the store is not accepted.
    assert_eq!(refused(&a, &b).verdict.word(), "unknown");
    // With the assumption it is, and the result names it.
    let o = Options { stack_args: StackArgs::AssumeNone, ..options() };
    let Verdict::Proven { assumptions, .. } = run(&a, &b, &o).verdict else { panic!() };
    assert!(assumptions.iter().any(|a| matches!(a, Assumption::NoStackArgs(c) if c.len() == 1)), "{assumptions:?}");
    // The assumption is not named where it is not needed.
    let Verdict::Proven { assumptions, .. } = run(&a, &a, &o).verdict else { panic!() };
    assert!(!assumptions.iter().any(|a| matches!(a, Assumption::NoStackArgs(_))));
    // A callee that is known to take 8 bytes refutes it, one that takes none allows it.
    let takes = |n| Options { callee_args: [(0x4000, n)].into(), ..options() };
    assert_eq!(refused_with(&a, &b, &takes(8)).verdict.word(), "refuted");
    assert!(run(&a, &b, &takes(0)).verdict.proven());
}

#[test]
fn garbage_below_the_stack_pointer() {
    // After the call the slot has been overwritten by the callee.
    let a = r(
        "bb0:\n mem64[rsp - 24] = rdi\n rsp = rsp - 8\n call 0x4000 then bb1\nbb1:\n rsp = rsp + 8\n rax = mem64[rsp - 24]\n RET",
    );
    let b = r("bb0:\n t0:64 = rdi\n rsp = rsp - 8\n call 0x4000 then bb1\nbb1:\n rsp = rsp + 8\n rax = t0:64\n RET");
    refused(&a, &b);
}

#[test]
fn a_callee_with_the_address_of_a_local() {
    let a = r(
        "bb0:\n rsp = rsp - 24\n mem64[rsp + 8] = 5\n rdi = rsp + 8\n call 0x4000 then bb1\nbb1:\n rax = mem64[rsp + 8]\n rsp = rsp + 24\n RET",
    );
    proven(&a, &a);
    refused(&a, &a.replace("rax = mem64[rsp + 8]", "rax = 5"));
}

#[test]
fn a_loop_around_a_call() {
    let a = r(
        "bb0:\n rsp = rsp - 24\n mem64[rsp + 16] = rbx\n mem64[rsp + 8] = r12\n rbx = rdi\n r12 = 0\n goto bb1\nbb1:\n if rbx == 0 goto bb4 else bb2\nbb2:\n rdi = rbx\n call 0x4000 then bb3\nbb3:\n r12 = r12 + rax\n rbx = rbx - 1\n goto bb1\nbb4:\n rax = r12\n rbx = mem64[rsp + 16]\n r12 = mem64[rsp + 8]\n rsp = rsp + 24\n RET",
    );
    proven(&a, &a);
    let b = a.replace("r12 = r12 + rax", "r12 = (r12 | rax) + (r12 & rax)");
    proven(&a, &b);
    refused(&a, &a.replace("rbx = rbx - 1", "rbx = rbx - 2"));
}
