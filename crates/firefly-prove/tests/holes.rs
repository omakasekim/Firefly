//! What the gate says where something is not known: places that could not be lifted, undefined values, and a solver that
//! is wrong.

mod common;

use std::path::PathBuf;

use common::{f, options, refuted, run};
use firefly_prove::{Assumption, Error, HOLE, Options, Report, Solver, Verdict, check, test};

fn r(s: &str) -> String {
    s.replace("RET", "t9:64 = mem64[rsp]\n rsp = rsp + 8\n ret t9:64")
}

const HOLED: &str = "bb0:\n if rdi == 5 goto bb1 else bb2\nbb1:\n trap 255\nbb2:\n rax = rdi + 1\n RET";

/// `None` if it is not proven, otherwise whether the result says that a hole must not be reached.
fn named(v: &Verdict) -> Option<bool> {
    if let Verdict::Proven { assumptions, .. } = v { Some(assumptions.contains(&Assumption::NoHoles)) } else { None }
}

/// Neither yes nor no.
fn unknown(a: &str, b: &str) -> Report {
    let report = run(a, b, &options());
    assert_eq!(report.verdict.word(), "unknown", "{:?}\n{a}\n{b}", report.verdict);
    report
}

#[test]
fn places_that_were_not_lifted() {
    let a = r(HOLED);
    // The same hole on both sides: the result says that nothing is known of a run that comes there.
    assert_eq!(named(&run(&a, &a, &options()).verdict), Some(true));
    // Nobody knows what the original does there, so nothing else can be right, and nothing wrong either.
    let hole = format!("trap {HOLE}");
    for other in ["rax = 6\n RET", "trap 3"] {
        let report = unknown(&a, &a.replace(&hole, &r(other)));
        let Verdict::Unknown { why } = report.verdict else { unreachable!() };
        assert!(why.contains("could not be lifted"), "{why}");
    }
    // A candidate that hangs there is the same as long as no loop is taken, and no more than that is said.
    let report = run(&a, &a.replace(&hole, "goto bb1"), &options());
    let Verdict::Bounded { limit, why, .. } = report.verdict else { panic!("{:?}", report.verdict) };
    assert!(limit.contains("goes back in a loop") && why.contains("could not be lifted"), "{limit}; {why}");
    unknown(&a, &r("bb0:\n rax = rdi + 1\n RET"));
    // Nor does a candidate with a hole of its own show anything.
    unknown(&r("bb0:\n rax = rdi + 1\n RET"), &a);
    // What comes before a hole counts.
    refuted(&a, &a.replace("rdi + 1", "rdi + 2"));
    refuted(&a, &a.replace("rdi == 5", "rdi == 6").replace(&hole, "trap 3"));
}

#[test]
fn a_hole_that_no_run_reaches() {
    let a = r(&HOLED.replace("rdi == 5", "rdi * rdi == 3"));
    let plain = r("bb0:\n rax = rdi + 1\n RET");
    // It was shown that nobody gets there, so nothing has to be assumed.
    assert_eq!(named(&run(&a, &plain, &options()).verdict), Some(false));
    assert_eq!(named(&run(&plain, &a, &options()).verdict), Some(false));
}

/// Calls before the hole are compared, and the hole is not taken for an end.
#[test]
fn a_hole_after_a_call() {
    let with = |n: &str, end: &str| {
        r(&format!("bb0:\n rsp = rsp - 8\n rdi = {n}\n call 0x4000 then bb1\nbb1:\n rsp = rsp + 8\n {end}"))
    };
    let a = with("rdi", "trap 255");
    assert_eq!(named(&run(&a, &a, &options()).verdict), Some(true));
    refuted(&a, &with("rdi + 1", "trap 255"));
    unknown(&a, &with("rdi", "RET"));
    unknown(&with("rdi", "RET"), &a);
    // One call more after the hole of the other side is no difference that is certain.
    let twice = r(
        "bb0:\n rsp = rsp - 8\n call 0x4000 then bb1\nbb1:\n rdi = rax\n call 0x5000 then bb2\nbb2:\n rsp = rsp + 8\n RET",
    );
    unknown(&a, &twice);
}

/// Runs that end in a hole, or whose end depends on an undefined value, are not counted as equal.
#[test]
fn only_equal_runs_are_counted() {
    let o = options();
    let always = f("bb0:\n trap 255");
    let (tested, found) = test(&always, &always, &o).unwrap();
    assert!(found.is_none());
    assert_eq!((tested.same, tested.unclear), (0, o.runs));
    let often = f(&r(HOLED).replace("rdi == 5", "rdi[2:0] == 5:3"));
    let (tested, _) = test(&often, &often, &o).unwrap();
    assert!(tested.same > 0 && tested.unclear > 0, "{tested:?}");
    // 32 bits are too many to try them all.
    let any = f(&r("bb0:\n havoc t0:32\n rax = zx64(t0:32)\n RET"));
    let (tested, found) = test(&any, &f(&r("bb0:\n rax = 1\n RET")), &o).unwrap();
    assert!(found.is_none());
    assert_eq!((tested.same, tested.unclear), (0, o.runs));
}

/// A program that takes the place of the solver.
fn script(name: &str, answer: &str) -> Solver {
    use std::os::unix::fs::PermissionsExt;
    let path = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(name);
    let text =
        format!("#!/bin/sh\nif [ \"$1\" = --version ]; then echo a script; exit; fi\ncat >/dev/null\n{answer}\n");
    std::fs::write(&path, text).unwrap();
    std::fs::set_permissions(&path, std::fs::Permissions::from_mode(0o755)).unwrap();
    Solver { timeout_ms: 2000, ..Solver::z3(path.to_str().unwrap()) }
}

/// A solver that says `unsat` to everything makes everything proven. Whoever asks another one finds out.
#[test]
fn a_solver_that_lies() {
    let liar = script("always_unsat.sh", "echo unsat");
    let (a, b) = (f(&r("bb0:\n rax = rdi + 1\n RET")), f(&r("bb0:\n rax = rdi + 2\n RET")));
    let o = Options { solver: liar.clone(), runs: 0, ..options() };
    let Verdict::Proven { certificate, .. } = check(&a, &b, &o).unwrap().verdict else { panic!("it is believed") };
    assert!(certificate.recheck(&liar).is_ok());
    let good = Solver::default();
    assert!(certificate.recheck(&good).is_err());
    assert!(certificate.verify(&good).is_err());
    // The runs of the first tier need no solver.
    let o = Options { solver: liar, ..options() };
    assert_eq!(check(&a, &b, &o).unwrap().verdict.word(), "refuted");
}

/// Nothing is refuted on the word of a solver, and nothing but a clear answer is a yes.
#[test]
fn a_solver_that_says_something_else() {
    let (a, b) = (f(&r("bb0:\n rax = rdi + 1\n RET")), f(&r("bb0:\n rcx = rdi ^ 7\n rax = (rcx ^ 7) + 1\n RET")));
    let hard = f(&r("bb0:\n rax = (rdi ^ rsi) + 2 * (rdi & rsi)\n RET"));
    let sum = f(&r("bb0:\n rax = rdi + rsi\n RET"));
    let never = ["echo sat", "echo unknown", "echo timeout", "true", "echo unsat-core", "echo ' unsat ('", "exit 1"];
    for (n, answer) in never.iter().enumerate() {
        let o = Options { solver: script(&format!("other{n}.sh"), answer), total_ms: 20_000, ..options() };
        for (a, b) in [(&a, &b), (&hard, &sum)] {
            match check(a, b, &o) {
                // Where both sides have the same term there is nothing to ask.
                Ok(report) => match report.verdict {
                    Verdict::Proven { certificate, .. } => certificate.verify(&Solver::default()).unwrap(),
                    Verdict::Refuted(c) => panic!("{answer}: {c:?}"),
                    _ => vec![],
                },
                Err(Error::Solver(_)) => vec![],
                Err(e) => panic!("{answer}: {e}"),
            };
        }
    }
}
