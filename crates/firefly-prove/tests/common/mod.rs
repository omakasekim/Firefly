#![allow(dead_code)]

pub mod mutate;
pub mod oracle;
pub mod random;

use firefly_ir::{Function, text};
use firefly_prove::{Options, Report, Solver, Verdict, check};

/// A function with an array in its frame, which is one memory with all others then, and a call.
pub const ARRAY: &str = "bb0:\n rsp = rsp - 0x38\n mem64[rsp + 0x30] = rbx\n mem64[rsp + 0x10] = rsi\n mem64[rsp + 0x18] = rdx\n mem64[rsp + 0x10 + (rdi & 1) * 8] = 7\n rbx = rdi\n rdi = rsi\n call 0x4000 then bb1\nbb1:\n rax = rax + mem64[rsp + 0x18 - (rbx & 1) * 8]\n rbx = mem64[rsp + 0x30]\n rsp = rsp + 0x38\n RET";

/// A function from the lines between `{` and `}`.
pub fn f(body: &str) -> Function {
    text::parse(&format!("fn f @ 0x1000 sysv {{\n{body}\n}}")).unwrap_or_else(|e| panic!("{e}\n{body}"))
}

/// With more time for the solver than usual, as the machine may have other things to do.
pub fn options() -> Options {
    let solver = Solver { timeout_ms: 20_000, ..Solver::default() };
    Options { solver, runs: 300, total_ms: 120_000, ..Options::default() }
}

pub fn run(a: &str, b: &str, o: &Options) -> Report {
    let r = check(&f(a), &f(b), o).unwrap();
    if let Verdict::Proven { certificate, .. } = &r.verdict {
        certificate.verify(&o.solver).unwrap();
    }
    r
}

pub fn proven(a: &str, b: &str) -> Report {
    let r = run(a, b, &options());
    assert!(r.verdict.proven(), "{:?}\n{a}\n{b}", r.verdict);
    r
}

/// Not proven, and if it is refuted, then by an input that shows it.
pub fn refused(a: &str, b: &str) -> Report {
    refused_with(a, b, &options())
}

pub fn refused_with(a: &str, b: &str, o: &Options) -> Report {
    let refused = |o: &Options| {
        let r = run(a, b, o);
        assert!(!r.verdict.proven(), "this must not be proven ({} runs):\n{a}\n{b}", o.runs);
        if let Verdict::Refuted(c) = &r.verdict {
            assert_eq!(c.replay(&f(a), &f(b), o).as_ref(), Some(&c.difference));
        }
        r
    };
    // The runs see most mistakes before the kernel is asked. It has to object to them alone as well.
    if o.runs > 0 {
        refused(&Options { runs: 0, total_ms: o.total_ms.min(20_000), ..o.clone() });
    }
    refused(o)
}

pub fn refuted(a: &str, b: &str) -> Report {
    let r = refused(a, b);
    assert_eq!(r.verdict.word(), "refuted", "{:?}\n{a}\n{b}", r.verdict);
    r
}

/// Refuted although no run of tier 1 shows it.
pub fn refuted_by_solver(a: &str, b: &str) -> Report {
    let o = Options { runs: 0, ..options() };
    let r = refused_with(a, b, &o);
    assert_eq!(r.verdict.word(), "refuted", "{:?}\n{a}\n{b}", r.verdict);
    r
}
