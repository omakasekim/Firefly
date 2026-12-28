//! Functions without loops and calls.

mod common;

use common::{f, options, proven, refused, refused_with, refuted, refuted_by_solver, run};
use firefly_prove::{Assumption, Constant, Options, Verdict, check};

const RET: &str = "t9:64 = mem64[rsp]\n rsp = rsp + 8\n ret t9:64";

fn with_ret(s: &str) -> String {
    s.replace("RET", RET)
}

#[test]
fn an_expression_and_its_obfuscation() {
    let a = with_ret("bb0:\n rax = (rdi ^ rsi) + 2 * (rdi & rsi)\n RET");
    let b = with_ret("bb0:\n rax = rdi + rsi\n RET");
    let r = proven(&a, &b);
    assert!(r.questions > 0);
    refuted(&a, &with_ret("bb0:\n rax = rdi + rsi + 1\n RET"));
    refuted(&a, &with_ret("bb0:\n rax = rdi | rsi\n RET"));
}

#[test]
fn an_opaque_predicate() {
    let a = with_ret(
        "bb0:\n t0:64 = rdi * (rdi + 1)\n zf = t0:64[0:0] == 0\n if zf goto bb1 else bb2\nbb1:\n rax = rsi\n RET\nbb2:\n rax = 0x1234\n mem64[rdi] = 7\n RET",
    );
    proven(&a, &with_ret("bb0:\n rax = rsi\n RET"));
    refuted(&a, &with_ret("bb0:\n rax = 0x1234\n mem64[rdi] = 7\n RET"));
}

#[test]
fn one_input_of_all() {
    let a = with_ret("bb0:\n rax = rdi\n RET");
    let b = with_ret(
        "bb0:\n t0:64 = rdi * 0x9e3779b97f4a7c15 + rsi\n if t0:64 == 0x1badb002deadbeef goto bb1 else bb2\nbb1:\n rax = rdi + 1\n RET\nbb2:\n rax = rdi\n RET",
    );
    refuted_by_solver(&a, &b);
    refuted(&a, &b);
}

#[test]
fn memory_counts() {
    let a = with_ret("bb0:\n mem32[rdi] = 1\n mem32[rsi] = 2\n RET");
    // The two pointers may be the same, or overlap.
    let b = with_ret("bb0:\n mem32[rsi] = 2\n mem32[rdi] = 1\n RET");
    refuted_by_solver(&a, &b);
    refuted(&a, &with_ret("bb0:\n mem32[rdi] = 1\n RET"));
    refuted(&a, &with_ret("bb0:\n mem32[rdi] = 1\n mem32[rsi] = 2\n mem8[rdi + 100] = 0\n RET"));
    // A load after a store that may alias.
    let a = with_ret("bb0:\n t0:64 = mem64[rsi]\n mem8[rdi] = 0\n rax = mem64[rsi]\n RET");
    refuted_by_solver(&a, &with_ret("bb0:\n t0:64 = mem64[rsi]\n mem8[rdi] = 0\n rax = t0:64\n RET"));
    proven(&a, &with_ret("bb0:\n mem8[rdi] = 0\n rax = mem64[rsi]\n RET"));
}

#[test]
fn the_frame_is_private_by_assumption() {
    let a = with_ret("bb0:\n mem64[rsp - 8] = rdi\n mem64[rsi] = 5\n rax = mem64[rsp - 8]\n RET");
    let b = with_ret("bb0:\n mem64[rsi] = 5\n rax = rdi\n RET");
    let r = proven(&a, &b);
    let Verdict::Proven { assumptions, .. } = r.verdict else { panic!() };
    assert!(assumptions.contains(&Assumption::PrivateFrame));
    // Without the assumption there is an input.
    let o = Options { private_frame: false, runs: 0, ..options() };
    assert_eq!(refused_with(&a, &b, &o).verdict.word(), "refuted");
    // Without foreign pointers the assumption is not needed and not named.
    let r = proven(
        &with_ret("bb0:\n mem64[rsp - 8] = rdi\n rax = mem64[rsp - 8]\n RET"),
        &with_ret("bb0:\n rax = rdi\n RET"),
    );
    let Verdict::Proven { assumptions, .. } = r.verdict else { panic!() };
    assert!(!assumptions.contains(&Assumption::PrivateFrame));
}

#[test]
fn a_candidate_cannot_use_the_assumption_for_itself() {
    // If rdi is the entry stack pointer, the candidate's own load would point into the frame. That must not make
    // the path impossible.
    let a = with_ret("bb0:\n rax = 1\n RET");
    let b = with_ret(
        "bb0:\n if rdi == rsp goto bb1 else bb2\nbb1:\n t0:64 = mem64[rdi - 16]\n rax = 2\n RET\nbb2:\n rax = 1\n RET",
    );
    refuted_by_solver(&a, &b);
}

/// The original puts its own stack pointer together bit by bit, from tests of it. No value on the way is computed from the
/// stack pointer by arithmetic, and yet the result leads into the frame.
#[test]
fn a_stack_pointer_from_tests() {
    let mut chosen = String::from("bb0:\n mem64[rsp - 8] = 1\n rcx = 0\n");
    let mut jumps = chosen.clone() + " goto bb1\n";
    for k in 0..64 {
        let bit = 1u64 << k;
        chosen += &format!(" rcx = rcx | ite(rsp & {bit:#x} != 0, {bit:#x}:64, 0:64)\n");
        let n = 2 * k + 1;
        jumps += &format!("bb{n}:\n if rsp & {bit:#x} != 0 goto bb{} else bb{}\n", n + 1, n + 2);
        jumps += &format!("bb{}:\n rcx = rcx | {bit:#x}\n goto bb{}\n", n + 1, n + 2);
    }
    jumps += "bb129:\n";
    let ends = |start: &str| with_ret(&format!("{start} mem64[rcx - 8] = 2\n rax = mem64[rsp - 8]\n RET"));
    for way in [chosen, jumps] {
        let a = ends(&way);
        let wrong = with_ret("bb0:\n mem64[rsp - 8] = 1\n rax = 1\n RET");
        // The encoding cannot know this, so the result has to say what it takes for granted.
        for runs in [0, 300] {
            let o = Options { runs, unroll: 0, ..options() };
            if let Verdict::Proven { assumptions, .. } = run(&a, &wrong, &o).verdict {
                assert!(assumptions.contains(&Assumption::StackTests), "{assumptions:?}");
            }
        }
    }
    // Nothing is named where the stack pointer is only moved and compared for nothing.
    let plain = with_ret(
        "bb0:\n rsp = rsp - 0x28\n zf = rsp == 0\n mem64[rsp + 8] = rdi\n rax = mem64[rsp + 8]\n rsp = rsp + 0x28\n RET",
    );
    let Verdict::Proven { assumptions, .. } = proven(&plain, &with_ret("bb0:\n rax = rdi\n RET")).verdict else {
        panic!()
    };
    assert!(!assumptions.contains(&Assumption::StackTests), "{assumptions:?}");
}

#[test]
fn an_escaping_frame() {
    // The address of the frame is stored where the second pointer may find it.
    let a = with_ret(
        "bb0:\n mem64[rsp - 16] = rdi\n mem64[rsi] = rsp - 16\n t0:64 = mem64[rdx]\n mem64[t0:64] = 9\n rax = mem64[rsp - 16]\n RET",
    );
    let b = with_ret("bb0:\n mem64[rsi] = rsp - 16\n t0:64 = mem64[rdx]\n mem64[t0:64] = 9\n rax = rdi\n RET");
    refuted_by_solver(&a, &b);
    proven(&a, &a.replace("rdx", "rdx + 0"));
    // It is stored with an index that may lead out of the frame.
    let a = with_ret(
        "bb0:\n mem64[rsp - 0x20] = rdx\n mem64[rsp + 8 + (rdi & 0xffff) * 8] = rsp - 0x20\n t0:64 = mem64[rsi]\n mem64[t0:64] = 9\n rax = mem64[rsp - 0x20]\n RET",
    );
    proven(&a, &a);
    refused(&a, &a.replace("rax = mem64[rsp - 0x20]", "rax = rdx"));
}

#[test]
fn what_a_return_shows() {
    let a = with_ret("bb0:\n rax = 0\n RET");
    refuted(&a, &with_ret("bb0:\n rax = 0\n rbx = 1\n RET"));
    refuted(&a, &with_ret("bb0:\n rax = 0\n r12 = r12 ^ 1\n RET"));
    refuted(&a, &with_ret("bb0:\n rax = 0\n rdx = 1\n RET"));
    refuted(&a, "bb0:\n rax = 0\n t9:64 = mem64[rsp]\n ret t9:64");
    refuted(&a, "bb0:\n rax = 0\n t9:64 = mem64[rsp] + 1\n rsp = rsp + 8\n ret t9:64");
    // What lies above the stack pointer afterwards is no longer private.
    let kept =
        |n: u32| format!("bb0:\n rax = 0\n t9:64 = mem64[rsp]\n mem64[rsp - 8] = {n}\n rsp = rsp - 8\n ret t9:64");
    refused(&kept(1), &kept(2));
    // The return address may also be changed in memory.
    refuted_by_solver(&a, &with_ret("bb0:\n rax = 0\n mem8[rsp] = 0x40\n RET"));
    // Other registers may change, and the result says so.
    let r = proven(&a, &with_ret("bb0:\n rax = 0\n xmm1 = 1\n cf = 1\n r10 = 5\n RET"));
    let Verdict::Proven { assumptions, .. } = r.verdict else { panic!() };
    let text = assumptions.iter().map(ToString::to_string).collect::<Vec<_>>().join("\n");
    assert!(text.contains("does not use xmm1, r10, cf after the return"), "{text}");
}

#[test]
fn a_flag_at_the_exit() {
    let a = with_ret("bb0:\n zf = rdi == 0\n rax = 0\n RET");
    let b = with_ret("bb0:\n zf = rdi <=u 1\n rax = 0\n RET");
    proven(&a, &b);
    let zf = firefly_ir::Loc::Flag(firefly_ir::Flag::Zf);
    let o = Options { outputs: vec![zf], runs: 0, ..options() };
    assert_eq!(refused_with(&a, &b, &o).verdict.word(), "refuted");
}

#[test]
fn traps() {
    let a = with_ret("bb0:\n if rsi == 0 goto bb1 else bb2\nbb1:\n trap 0\nbb2:\n rax = rdi /u rsi\n RET");
    proven(&a, &a);
    refuted(&a, &a.replace("trap 0", "trap 3"));
    refuted(&a, &with_ret("bb0:\n rax = rdi /u rsi\n RET"));
    // Whoever looks after the trap finds the memory as it is then.
    let with = |s: &str| {
        with_ret(&format!(
            "bb0:\n r8 = mem64[rdi]\n if rsi == 0 goto bb1 else bb2\nbb1:\n {s}\n trap 0\nbb2:\n rax = rdi /u rsi\n RET"
        ))
    };
    let a = with("mem64[rdi] = rdx + rdx");
    proven(&a, &with("mem64[rdi] = rdx << 1"));
    refuted(&a, &with("mem64[rdi] = rdx"));
    refuted(&a, &with("rcx = 0"));
}

#[test]
fn undefined_values() {
    let a = with_ret("bb0:\n havoc cf\n rax = zx64(cf)\n RET");
    proven(&a, &a);
    // Zero is only one of the two things that the original may return.
    refuted(&a, &with_ret("bb0:\n rax = 0\n RET"));
    refuted(&with_ret("bb0:\n rax = 0\n RET"), &a);
    // Two undefined values are not one.
    let two = with_ret("bb0:\n havoc cf\n havoc zf\n rax = zx64(cf ^ zf)\n RET");
    let same = with_ret("bb0:\n havoc cf\n havoc zf\n rax = zx64(cf ^ cf)\n RET");
    refuted(&two, &same);
    // What does not matter is not compared.
    proven(&with_ret("bb0:\n havoc cf\n rax = zx64(cf) * 0\n RET"), &with_ret("bb0:\n rax = 0\n RET"));
    // Too wide to try all values: not refuted, and certainly not proven.
    refused(&with_ret("bb0:\n havoc rax\n RET"), &with_ret("bb0:\n rax = 0\n RET"));
}

#[test]
fn jumps_through_a_table() {
    let a = with_ret(
        "bb0:\n switch rdi { 0: bb1, 1: bb2, 2: bb1, else: bb3 }\nbb1:\n rax = 10\n goto bb4\nbb2:\n rax = 20\n goto bb4\nbb3:\n rax = 30\n goto bb4\nbb4:\n RET",
    );
    let b = with_ret("bb0:\n rax = ite(rdi == 1, 20, ite((rdi == 0) | (rdi == 2), 10, 30))\n RET");
    proven(&a, &b);
    refuted_by_solver(&a, &with_ret("bb0:\n rax = ite(rdi == 1, 20, ite(rdi <=u 3, 10, 30))\n RET"));
}

#[test]
fn an_aligned_stack() {
    let a = with_ret(
        "bb0:\n r11 = rsp\n rsp = (rsp - 40) & 0xfffffffffffffff0\n mem64[rsp + 8] = rdi\n mem64[rsi] = 1\n rax = mem64[rsp + 8]\n rsp = r11\n RET",
    );
    let r = proven(&a, &with_ret("bb0:\n mem64[rsi] = 1\n rax = rdi\n RET"));
    let Verdict::Proven { assumptions, .. } = r.verdict else { panic!() };
    assert!(assumptions.contains(&Assumption::AlignedStack));
}

#[test]
fn an_array_in_the_frame() {
    let a =
        with_ret("bb0:\n mem64[rsp - 16] = rsi\n mem64[rsp - 8] = rdx\n rax = mem64[rsp - 16 + (rdi & 1) * 8]\n RET");
    let b = with_ret("bb0:\n rax = ite(rdi[0:0], rdx, rsi)\n RET");
    proven(&a, &b);
    refuted(&a, &with_ret("bb0:\n rax = ite(rdi[0:0], rsi, rdx)\n RET"));
}

#[test]
fn no_solver_no_verdict() {
    let o = Options { solver: firefly_prove::Solver::z3("/no/such/z3"), ..options() };
    let g = f(&with_ret("bb0:\n rax = rdi + 1\n RET"));
    let h = f(&with_ret("bb0:\n rax = 1 + rdi + rsi - rsi\n RET"));
    assert!(check(&g, &h, &o).unwrap_err().to_string().contains("needs z3"));
}

#[test]
fn an_early_end_of_time_is_no_proof() {
    let o = Options { total_ms: 0, ..options() };
    let a = with_ret("bb0:\n rax = rdi + 1\n RET");
    assert_eq!(run(&a, &with_ret("bb0:\n rax = 1 + rdi + rsi - rsi\n RET"), &o).verdict.word(), "unknown");
}

#[test]
fn mixed_arithmetic_with_products() {
    let a = with_ret("bb0:\n rax = (rdi & rsi) * (rdi | rsi) + (rdi & ~rsi) * (~rdi & rsi)\n RET");
    let r = proven(&a, &with_ret("bb0:\n rax = rdi * rsi\n RET"));
    let Verdict::Proven { certificate, .. } = r.verdict else { panic!() };
    // The solver alone cannot do this, and the certificate says which step was not its own.
    assert!(!certificate.merges.is_empty());
    refuted(&a, &with_ret("bb0:\n rax = rdi * rsi + (rdi & 1)\n RET"));
}

const TABLE: &str = "bb0:\n t0:64 = zx64(mem8[0x8000 + (rdi & 3)])\n switch t0:64 { 1: bb1, 5: bb2, 9: bb3, else: bb4 }\nbb1:\n rax = 10\n RET\nbb2:\n rax = 20\n RET\nbb3:\n rax = 30\n RET\nbb4:\n trap 255";

#[test]
fn a_table_in_constant_memory() {
    let a = with_ret(TABLE);
    let b = with_ret("bb0:\n rax = ite(rdi[1:0] == 0:2, 10, ite(rdi[1:0] == 3:2, 30, 20))\n RET");
    let table = |bytes: &[u8]| Options { constants: vec![Constant { addr: 0x8000, bytes: bytes.into() }], ..options() };
    let r = run(&a, &b, &table(&[1, 5, 5, 9]));
    let Verdict::Proven { assumptions, .. } = &r.verdict else { panic!("{:?}", r.verdict) };
    assert!(assumptions.contains(&Assumption::Constants(vec![(0x8000, 4)])), "{assumptions:?}");
    // The original comes to no trap 255, which had to be shown.
    assert!(!assumptions.contains(&Assumption::NoHoles));
    // The other way round only the candidate has the table, and what never changes is not on the stack.
    let r = run(&b, &a, &table(&[1, 5, 5, 9]));
    assert!(r.verdict.proven(), "{:?}", r.verdict);
    for o in [table(&[1, 5, 9, 9]), table(&[1, 5, 5]), table(&[1, 5, 5, 7]), options()] {
        refused_with(&a, &b, &o);
    }
}

#[test]
fn constant_memory_is_not_written_for_a_moment() {
    // The candidate changes a byte, reads it, and puts the old one back. A processor would stop at the first store,
    // or read the new byte.
    let o = Options { constants: vec![Constant { addr: 0x8000, bytes: vec![1, 2, 3, 4] }], ..options() };
    let a = with_ret("bb0:\n rax = zx64(mem8[0x8001])\n RET");
    let bad = with_ret("bb0:\n mem8[0x8001] = 7:8\n rax = zx64(mem8[0x8001])\n mem8[0x8001] = 2:8\n RET");
    refused_with(&a, &bad, &o);
    // Nor by a store that overlaps its end, or by a pointer that may lead there.
    let end = with_ret("bb0:\n mem64[0x7ffc] = mem64[0x7ffc]\n rax = 2\n RET");
    refused_with(&a, &end, &o);
    let any = with_ret("bb0:\n mem8[rdi] = mem8[rdi]\n rax = 2\n RET");
    refused_with(&a, &any, &o);
    // This one finds the old byte with a pointer, so memory is as it was in the end. With the switch no attempt is made
    // without the table, which would come upon the difference by itself.
    let a = with_ret(
        "bb0:\n r8 = zx64(mem8[rdi])\n switch rsi { 0: bb1, 1: bb2, else: bb2 }\nbb1:\n rax = zx64(mem8[0x8001])\n RET\nbb2:\n rax = 0\n RET",
    );
    let moment = |at: &str| {
        with_ret(&format!(
            "bb0:\n switch rsi {{ 0: bb1, 1: bb4, else: bb4 }}\nbb1:\n if rdi == {at} goto bb2 else bb3\nbb2:\n t1:8 = mem8[rdi]\n mem8[rdi] = 7:8\n rax = zx64(mem8[0x8001])\n mem8[rdi] = t1:8\n RET\nbb3:\n rax = 2\n RET\nbb4:\n rax = 0\n RET"
        ))
    };
    refused_with(&a, &moment("0x8001"), &o);
    assert!(run(&a, &moment("0x9001"), &o).verdict.proven());
    // What the original stores itself is assumed to be somewhere else.
    let a = with_ret("bb0:\n mem8[rdi] = 1:8\n rax = zx64(mem8[0x8001])\n RET");
    let b = with_ret("bb0:\n mem8[rdi] = 1:8\n rax = 2\n RET");
    assert!(run(&a, &b, &o).verdict.proven());
}
