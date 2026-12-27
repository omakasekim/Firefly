//! A proof in words says where the two functions meet and what is the same there.

mod common;

use common::proven;
use firefly_prove::Verdict;
use firefly_prove::proof::Proof;

fn proof(a: &str, b: &str) -> Proof {
    let r = |s: &str| s.replace("RET", "t9:64 = mem64[rsp]\n rsp = rsp + 8\n ret t9:64");
    let Verdict::Proven { certificate, .. } = proven(&r(a), &r(b)).verdict else { unreachable!() };
    certificate.proof
}

#[test]
fn a_loop_and_a_call() {
    let a = "bb0:\n rsp = rsp - 24\n mem64[rsp + 8] = rbx\n rbx = 0\n goto bb1\nbb1:\n if rbx == 9 goto bb3 else bb2\nbb2:\n rdi = rbx\n rbx = rbx + 1\n call 0x4000 then bb1\nbb3:\n rbx = mem64[rsp + 8]\n rsp = rsp + 24\n RET";
    let b = a.replace("rbx = 0", "rbx = 5").replace("rbx == 9", "rbx == 14").replace("rdi = rbx", "rdi = rbx - 5");
    let text = proof(a, &b).to_string();
    for says in [
        "Both are at the same time at bb1",
        "the same on both sides: ",
        "rbx' = (rbx + 0x5)",
        "One call is made by bb2 of the original and bb2 of the candidate",
    ] {
        assert!(text.contains(says), "{says}\n{text}");
    }
}

#[test]
fn without_a_loop() {
    let p = proof("bb0:\n rax = rdi * 2\n RET", "bb0:\n rax = rdi + rdi\n RET");
    assert!(p.to_string().contains("one comparison is enough"), "{p}");
}

/// A proof from a file may be anything.
#[test]
fn numbers_that_lead_nowhere() {
    let a = "bb0:\n rax = 0\n goto bb1\nbb1:\n rax = rax + 1\n if rax == rdi goto bb2 else bb1\nbb2:\n RET";
    let mut p = proof(a, a);
    p.cuts[1].at = [usize::MAX, 0];
    p.cuts[1].on = Some([1, 77]);
    let text = p.to_string();
    assert!(text.contains("(there is none) of the original and bb0 of the candidate"), "{text}");
    assert!(text.contains("node 77 (there is none) of the candidate"), "{text}");
}
