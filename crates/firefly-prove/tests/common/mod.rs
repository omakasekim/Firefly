#![allow(dead_code)]

pub mod mutate;
pub mod oracle;
pub mod random;

use firefly_ir::{Function, text};
use firefly_prove::{Options, Report, Verdict, check};

/// A function from the lines between `{` and `}`.
pub fn f(body: &str) -> Function {
    text::parse(&format!("fn f @ 0x1000 sysv {{\n{body}\n}}")).unwrap_or_else(|e| panic!("{e}\n{body}"))
}

pub fn options() -> Options {
    Options { runs: 300, total_ms: 120_000, ..Options::default() }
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
    let r = run(a, b, o);
    assert!(!r.verdict.proven(), "this must not be proven:\n{a}\n{b}");
    if let Verdict::Refuted(c) = &r.verdict {
        assert_eq!(c.replay(&f(a), &f(b), o).as_ref(), Some(&c.difference));
    }
    r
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
