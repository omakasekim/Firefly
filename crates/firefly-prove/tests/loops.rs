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
    // It may also be left as it was. No call says that it is the same on both sides if it was not.
    let before = |s: &str| {
        r(&format!("bb0:\n rsp = rsp - 8\n {s}\n call 0x4000 then bb1\nbb1:\n rsp = rsp + 8\n rax = r11\n RET"))
    };
    refused(&before("r11 = 1"), &before("r11 = 2"));
    refused(&before("r11 = 1"), &before("r11 = r11"));
    // The callee finds the memory as it is at the call, also if there is an array in the frame.
    for array in ["rcx = 0", "mem64[rsp + 0x10 + (rdi & 1) * 8] = 7"] {
        let stores = |n: u32| {
            r(&format!(
                "bb0:\n rsp = rsp - 0x28\n {array}\n mem64[rsi] = {n}\n call 0x4000 then bb1\nbb1:\n rsp = rsp + 0x28\n RET"
            ))
        };
        proven(&stores(1), &stores(1));
        refuted(&stores(1), &stores(2));
    }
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

/// Whether a proof takes for granted that a callee leaves its arguments on the stack as they were.
fn keeps(a: &str, b: &str, o: &Options) -> bool {
    let Verdict::Proven { assumptions, .. } = run(a, b, o).verdict else { panic!("{a}\n{b}") };
    assumptions.iter().any(|a| matches!(a, Assumption::KeptArgs(c) if c.len() == 1))
}

/// The arguments on the stack belong to the callee, which may change them. So nothing can be kept there while it runs,
/// unless the original does the same.
#[test]
fn arguments_belong_to_the_callee() {
    let with = |last: &str| {
        r(&format!(
            "bb0:\n rsp = rsp - 0x28\n mem64[rsp + 0x20] = rbx\n mem64[rsp] = rsi\n mem64[rsp + 8] = rdx\n rbx = rsi\n call 0x4000 then bb1\nbb1:\n {last}\n rbx = mem64[rsp + 0x20]\n rsp = rsp + 0x28\n RET"
        ))
    };
    let (a, wrong) = (with("rax = rax + rbx"), with("rax = rax + mem64[rsp]"));
    for runs in [0, 300] {
        assert!(!run(&a, &wrong, &Options { runs, ..options() }).verdict.proven());
    }
    // What the original reads after the call is no argument, and what lies above it neither.
    let (reads, above) = (with("rax = rax + rbx + mem64[rsp]"), with("rax = rax + mem64[rsp] * 2"));
    assert!(keeps(&reads, &above, &options()));
    // Both read what the callee has left there, or only one of them does.
    assert!(!keeps(&reads, &reads, &options()));
    assert!(keeps(&with("rax = mem64[rsp]"), &with("rax = rbx"), &options()));
    let (reads, below) = (with("rax = rax + rbx + mem64[rsp + 8]"), with("rax = rax + mem64[rsp] + rdx"));
    refused(&reads, &below);
    // It does not count that the original reads the place after it has written there again.
    let again = with("rax = rax + rbx\n mem64[rsp] = rax\n rax = mem64[rsp]");
    refused(&again, &wrong);
    // A callee that is known takes 8 bytes or none.
    let takes = |n| Options { callee_args: [(0x4000, n)].into(), ..options() };
    assert_eq!(refused_with(&a, &wrong, &takes(8)).verdict.word(), "refuted");
    assert!(run(&a, &wrong, &takes(0)).verdict.proven());
    let o = Options { stack_args: StackArgs::AssumeNone, ..options() };
    let Verdict::Proven { assumptions, .. } = run(&a, &wrong, &o).verdict else { panic!() };
    assert!(assumptions.iter().any(|a| matches!(a, Assumption::NoStackArgs(_))), "{assumptions:?}");
}

/// What nobody has written is the same on both sides. A callee may take it for its arguments all the same and write there,
/// so it is not known to be there after the call.
#[test]
fn garbage_that_a_callee_may_write_to() {
    let looping = "rcx = rdx\n goto bb1\nbb1:\n rcx = rcx - 1\n if rcx == 0 goto bb2 else bb1\nbb2:\n r8 = 0";
    for (middle, last) in [("r8 = 0", "bb1"), (looping, "bb3")] {
        let with = |result: &str| {
            r(&format!(
                "bb0:\n rsp = rsp - 0x18\n mem64[rsp + 0x10] = rbx\n rbx = mem64[rsp]\n {middle}\n rcx = 0\n call 0x4000 then {last}\n{last}:\n rax = {result}\n rbx = mem64[rsp + 0x10]\n rsp = rsp + 0x18\n RET"
            ))
        };
        let (early, late) = (with("rbx"), with("mem64[rsp]"));
        for runs in [0, 300] {
            assert!(!run(&early, &late, &Options { runs, ..options() }).verdict.proven());
        }
        // The original does it itself, so it may be assumed, and the result says so.
        assert!(keeps(&late, &early, &options()));
        assert!(!keeps(&late, &late, &options()));
        assert!(!keeps(&early, &early, &options()));
        let takes = |n| Options { callee_args: [(0x4000, n)].into(), ..options() };
        assert!(!run(&early, &late, &takes(8)).verdict.proven());
        assert!(run(&early, &late, &takes(0)).verdict.proven());
    }
}

/// The original gives its return address to the callee as an argument on the stack. The candidate has no frame of its own
/// there, so the byte at the same distance is where its return address is, and the callee may change it.
#[test]
fn an_argument_that_is_the_return_address() {
    let a = r(
        "bb0:\n t0:64 = mem64[rsp]\n rsp = rsp - 0x18\n mem64[rsp + 8] = t0:64\n mem64[rsp] = rsi\n call 0x4000 then bb1\nbb1:\n rax = 0\n rsp = rsp + 0x18\n RET",
    );
    let b = r("bb0:\n rsp = rsp - 8\n mem64[rsp] = rsi\n call 0x4000 then bb1\nbb1:\n rax = 0\n rsp = rsp + 8\n RET");
    for runs in [0, 300] {
        assert!(!run(&a, &b, &Options { runs, ..options() }).verdict.proven());
        let known = Options { runs, callee_args: [(0x4000, 16)].into(), ..options() };
        assert!(!run(&a, &b, &known).verdict.proven());
    }
    let o = Options { callee_args: [(0x4000, 8)].into(), ..options() };
    assert!(run(&a, &b, &o).verdict.proven());
    // The callee has so many arguments that it may change the address to which the original returns. The candidate has
    // kept another copy.
    let with = |kept: &str, end: &str| {
        format!(
            "bb0:\n rsp = rsp - 0x18\n mem64[rsp] = rdi\n mem64[rsp + 8] = rsi\n mem64[rsp + 0x10] = rbx\n rbx = {kept}\n call 0x4000 then bb1\nbb1:\n rax = 0\n t0:64 = rbx\n rbx = mem64[rsp + 0x10]\n {end}"
        )
    };
    let a = r(&with("5", "rsp = rsp + 0x18\n RET"));
    let b = with("mem64[rsp + 0x18]", "rsp = rsp + 0x20\n ret t0:64");
    let known = |n| Options { callee_args: [(0x4000, n)].into(), ..options() };
    assert!(run(&a, &b, &known(0x18)).verdict.proven());
    refused_with(&a, &b, &known(0x20));
}

/// With an array in the frame it is not known which bytes are read after the call.
#[test]
fn arguments_next_to_an_array() {
    let with = |last: &str| {
        r(&format!(
            "bb0:\n rsp = rsp - 0x38\n mem64[rsp + 0x30] = rbx\n mem64[rsp] = rsi\n mem64[rsp + 0x10] = rsi\n mem64[rsp + 0x18] = rdx\n rbx = rdi\n call 0x4000 then bb1\nbb1:\n rax = mem64[rsp + 0x10 + (rbx & 1) * 8]{last}\n rbx = mem64[rsp + 0x30]\n rsp = rsp + 0x38\n RET"
        ))
    };
    let a = with("");
    // Whatever the callee does with the array, both do the same with it.
    assert!(!keeps(&a, &a, &options()));
    let known = Options { callee_args: [(0x4000, 8)].into(), ..options() };
    assert!(!keeps(&a, &a, &known));
    assert!(!run(&with(" - rsi"), &with(" - mem64[rsp]"), &known).verdict.proven());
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

/// A callee saves registers that nobody compares, so what it leaves need not be the same on both sides. This has to be
/// seen in all three models of memory, and behind a loop too.
#[test]
fn garbage_of_a_callee_that_is_read() {
    // The first keeps the frame simple, the second has an array there, the third gives its address away.
    let frames = ["r9 = 0", "mem64[rsp + 0x10 + (rdx & 1) * 8] = 7", "mem64[rsp + 0x10] = rdx\n rsi = rsp + 0x10"];
    for frame in frames {
        let with = |saved: &str, middle: &str, result: &str| {
            r(&format!(
                "bb0:\n rsp = rsp - 0x38\n mem64[rsp + 0x30] = rbx\n {frame}\n rbx = {saved}\n call 0x4000 then bb1\nbb1:\n {middle}\n rax = {result}\n rbx = mem64[rsp + 0x30]\n rsp = rsp + 0x38\n RET"
            ))
        };
        let simple = "goto bb2\nbb2:\n r8 = 0";
        let looping = "rcx = rax\n goto bb2\nbb2:\n rcx = rcx - 1\n if rcx == 0 goto bb3 else bb2\nbb3:\n r8 = 0";
        for middle in [simple, looping] {
            let garbage = "mem64[rsp - 0x20]";
            refused(&with("rdi", middle, garbage), &with("rdi + 1", middle, garbage));
            refused(&with("rdi", middle, garbage), &with("rdi + 1", middle, "mem64[rsp - 0x18]"));
            // What the function does not look at does not matter.
            proven(&with("rdi", middle, "rax"), &with("rdi + 1", middle, "rax"));
        }
        // Whether a computed address leads there is not known, so it has to be assumed, and the result says so.
        let any = "mem64[rsp - 0x20 + (r12 & 7) * 8]";
        let named = |a: &str, b: &str| match run(a, b, &options()).verdict {
            Verdict::Proven { assumptions, .. } => assumptions.contains(&Assumption::DeadStack),
            _ => true,
        };
        assert!(named(&with("rdi", simple, any), &with("rdi + 1", simple, any)));
        assert!(named(&with("rdi", looping, any), &with("rdi + 1", looping, any)));
    }
}

#[test]
fn garbage_of_a_callee_that_the_next_one_may_take() {
    let with = |saved: &str, store: &str| {
        r(&format!(
            "bb0:\n rsp = rsp - 0x18\n mem64[rsp + 0x10] = rbx\n rbx = {saved}\n call 0x4000 then bb1\nbb1:\n rsp = rsp - 0x10\n {store}\n call 0x5000 then bb2\nbb2:\n rbx = mem64[rsp + 0x20]\n rsp = rsp + 0x28\n RET"
        ))
    };
    let named = |a: &str, b: &str, o: &Options| {
        let Verdict::Proven { assumptions, .. } = run(a, b, o).verdict else { panic!("{a}\n{b}") };
        assumptions.contains(&Assumption::DeadStack)
    };
    // At the second call [rsp, rsp + 0x10) has what the first callee left.
    let (a, b) = (with("rdi", "r8 = 0"), with("rdi + 1", "r8 = 0"));
    assert!(named(&a, &b, &options()));
    // Half of it is written, and then all of it.
    let half = "mem64[rsp] = 1";
    assert!(named(&with("rdi", half), &with("rdi + 1", half), &options()));
    let all = "mem64[rsp] = 1\n mem64[rsp + 8] = 2";
    assert!(!named(&with("rdi", all), &with("rdi + 1", all), &options()));
    // A callee that is known to take nothing does not look at it.
    let o = Options { callee_args: [(0x5000, 0)].into(), ..options() };
    assert!(!named(&a, &b, &o));
}

#[test]
fn garbage_that_two_callees_may_have_written() {
    // The first callee leaves something else on each side. Whatever the second one does with it, it need not be the same
    // afterwards.
    let a = r(
        "bb0:\n rsp = rsp - 0x18\n mem64[rsp + 0x10] = rbx\n call 0x4000 then bb1\nbb1:\n rsp = rsp - 0x10\n call 0x5000 then bb2\nbb2:\n rax = mem64[rsp]\n rbx = mem64[rsp + 0x20]\n rsp = rsp + 0x28\n RET",
    );
    for runs in [0, 300] {
        assert!(!run(&a, &a, &Options { runs, ..options() }).verdict.proven());
    }
}

#[test]
fn a_callee_with_the_address_of_a_local() {
    let with = |give: &str, result: &str| {
        r(&format!(
            "bb0:\n rsp = rsp - 0x28\n mem64[rsp + 8] = 5\n {give}\n call 0x4000 then bb1\nbb1:\n rax = {result}\n rsp = rsp + 0x28\n RET"
        ))
    };
    let local = "mem64[rsp + 8]";
    for give in [
        "rdi = rsp + 8",
        "mem64[rsp] = rsp + 8",
        // The index may lead out of the frame, to where the callee finds it.
        "mem64[rsp + 0x10 + (rdi & 0xffff) * 8] = rsp + 8",
    ] {
        let a = with(give, local);
        proven(&a, &a);
        refused(&a, &with(give, "5"));
    }
    // A callee that does not get it leaves the local alone.
    proven(&with("rdi = 1", local), &with("rdi = 1", "5"));
}

/// An address in the frame is still one behind a loop, in a register or in the frame itself.
#[test]
fn a_callee_with_the_address_of_a_local_behind_a_loop() {
    let with = |take: &str, give: &str, result: &str| {
        r(&format!(
            "bb0:\n rsp = rsp - 0x38\n mem64[rsp + 0x30] = rbx\n mem64[rsp + 8] = 5\n {take}\n rcx = rdx\n goto bb1\nbb1:\n rcx = rcx - 1\n if rcx == 0 goto bb2 else bb1\nbb2:\n {give}\n call 0x4000 then bb3\nbb3:\n rax = {result}\n rbx = mem64[rsp + 0x30]\n rsp = rsp + 0x38\n RET"
        ))
    };
    let local = "mem64[rsp + 8]";
    for (take, give) in [
        ("rbx = rsp + 8 + (rsi & 8)", "rdi = rbx"),
        // With an array next to it.
        ("mem64[rsp + 0x18 + (rdi & 1) * 8] = 0\n mem64[rsp + 0x10] = rsp + 8", "rdi = mem64[rsp + 0x10]"),
    ] {
        let a = with(take, give, local);
        proven(&a, &a);
        refused(&a, &with(take, give, "5"));
    }
    proven(&with("rbx = 1", "rdi = rbx", local), &with("rbx = 1", "rdi = rbx", "5"));
}

/// The frame holds the address of a local when a loop begins. Behind the loop it is stored where others may find it.
#[test]
fn an_address_that_the_frame_holds_through_a_loop() {
    let with = |result: &str| {
        // The array makes the frame one memory.
        r(&format!(
            "bb0:\n mem64[rsp - 0x40 + (rdi & 1) * 8] = rsi\n mem64[rsp - 0x10] = rsp - 0x20 - (r9 & 8)\n rcx = rdx\n goto bb1\nbb1:\n rcx = rcx - 1\n if rcx == 0 goto bb2 else bb1\nbb2:\n mem64[rsp - 0x20] = 5\n mem64[rsi] = mem64[rsp - 0x10]\n t0:64 = mem64[r8]\n mem64[t0:64] = 9\n rax = {result}\n RET"
        ))
    };
    let a = with("mem64[rsp - 0x20]");
    let Verdict::Proven { assumptions, .. } = proven(&a, &a).verdict else { unreachable!() };
    // The function itself makes the frame accessible, so nothing may rest on its being private.
    assert!(!assumptions.contains(&Assumption::PrivateFrame), "{assumptions:?}");
    refused(&a, &with("5"));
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

/// A remainder as what is left after the quotient, in twice as many bits. That the divisor is not zero, follows from the
/// way through the loop.
#[test]
fn a_remainder_by_hand() {
    let gcd = |step: &str| {
        r(&format!(
            "bb0:\n t0:64 = zx64(rdi[31:0])\n t1:64 = zx64(rsi[31:0])\n if rsi[31:0] == 0 goto bb2 else bb1\nbb1:\n {step}\n t0:64 = t1:64\n t1:64 = t2:64\n if t2:64 == 0 goto bb2 else bb1\nbb2:\n rax = t0:64\n RET"
        ))
    };
    let a = gcd("t2:64 = zx64(t0:64[31:0] %u t1:64[31:0])");
    proven(&a, &gcd("t2:64 = t0:64 - (t0:64 /u t1:64) * t1:64"));
    refuted(&a, &gcd("t2:64 = (t0:64 - (t0:64 /u t1:64) * t1:64) & 0xff"));
}
