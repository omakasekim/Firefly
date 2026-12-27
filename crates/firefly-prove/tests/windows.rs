//! The calling convention of Windows. A function preserves rdi, rsi and xmm6 to xmm15 as well, a caller leaves the 32
//! bytes above the return address to the callee, and arguments on the stack come after these.

mod common;

use common::{f, options};
use firefly_ir::{Function, text};
use firefly_prove::{Assumption, Options, Report, StackArgs, Verdict, check};

fn r(s: &str) -> String {
    s.replace("RET", "t9:64 = mem64[rsp]\n rsp = rsp + 8\n ret t9:64")
}

fn windows(body: &str) -> Function {
    text::parse(&format!("fn f @ 0x1000 windows {{\n{}\n}}", r(body))).unwrap_or_else(|e| panic!("{e}\n{body}"))
}

fn report(a: &str, b: &str, o: &Options) -> Report {
    let (a, b) = (windows(a), windows(b));
    let r = check(&a, &b, o).unwrap();
    match &r.verdict {
        Verdict::Proven { certificate, .. } => {
            certificate.verify(&o.solver).unwrap();
        }
        Verdict::Refuted(c) => assert_eq!(c.replay(&a, &b, o).as_ref(), Some(&c.difference)),
        _ => {}
    }
    r
}

fn proven(a: &str, b: &str) {
    let v = report(a, b, &options()).verdict;
    assert!(v.proven(), "{v:?}\n{a}\n{b}");
}

/// Neither the tests nor the solver alone call it proven, and the tests find an input that shows why.
fn refuted(a: &str, b: &str) {
    let v = report(a, b, &options()).verdict;
    assert_eq!(v.word(), "refuted", "{v:?}\n{a}\n{b}");
    let v = report(a, b, &Options { runs: 0, total_ms: 30_000, ..options() }).verdict;
    assert!(!v.proven(), "without test runs this is called proven:\n{a}\n{b}");
}

/// The same bodies with the other convention.
fn sysv(a: &str, b: &str) -> Verdict {
    check(&f(&r(a)), &f(&r(b)), &options()).unwrap().verdict
}

#[test]
fn preserved_registers() {
    let a = "bb0:\n rax = r8 + 1\n RET";
    let with = |s: &str| format!("bb0:\n {s}\n rax = r8 + 1\n RET");
    for s in ["rdi = rdi + 1", "rsi = 0", "xmm6 = zx128(r8)", "xmm15 = xmm15 ^ zx128(r8)"] {
        refuted(a, &with(s));
        assert!(sysv(a, &with(s)).proven(), "{s}");
    }
    for s in ["rbx = 0", "r15 = r8"] {
        refuted(a, &with(s));
        assert_eq!(sysv(a, &with(s)).word(), "refuted", "{s}");
    }
    for s in ["r9 = 0", "r10 = 0", "r11 = r8", "xmm4 = zx128(r8)", "xmm5 = xmm6"] {
        proven(a, &with(s));
        assert!(sysv(a, &with(s)).proven(), "{s}");
    }
}

#[test]
fn the_space_of_the_callee() {
    let a = "bb0:\n mem64[rsp + 8] = rcx\n mem32[rsp + 0x24] = 7:32\n rax = mem64[rsp + 8] + 1\n RET";
    let b = "bb0:\n rax = rcx + 1\n RET";
    proven(a, b);
    proven(b, a);
    // Elsewhere these would be arguments on the stack, and that the caller does not look at them again is not taken for
    // granted without a word. A candidate that writes there although the original does not use them is wrong.
    let spent = |v: Verdict, n: u32| match v {
        Verdict::Proven { assumptions, .. } => assert!(assumptions.contains(&Assumption::SpentArgs(n))),
        v => panic!("{v:?}"),
    };
    spent(sysv(a, b), 32);
    assert_eq!(sysv(b, a).word(), "refuted");
    // The byte behind it is the first argument on the stack.
    let c = "bb0:\n mem8[rsp + 0x28] = rcx[7:0]\n rax = rcx + 1\n RET";
    refuted(b, c);
    spent(report(c, b, &options()).verdict, 1);
}

/// The callee may write into its 32 bytes, so nothing can be kept there while it runs.
#[test]
fn nothing_is_kept_in_the_space_of_a_callee() {
    let keep = |at: u32| {
        format!(
            "bb0:\n rsp = rsp - 0x48\n mem64[rsp + {at:#x}] = rcx\n rdx = 0\n call 0x4000 then bb1\nbb1:\n rax = rax + mem64[rsp + {at:#x}]\n rsp = rsp + 0x48\n RET"
        )
    };
    let o = Options { stack_args: StackArgs::AssumeNone, ..options() };
    for good in [0x20, 0x28, 0x40] {
        let v = report(&keep(0x30), &keep(good), &o).verdict;
        assert!(v.proven(), "{good:#x} {v:?}");
    }
    for bad in [0, 8, 0x18] {
        for runs in [0, 300] {
            let v = report(&keep(0x30), &keep(bad), &Options { runs, ..o.clone() }).verdict;
            assert!(!v.proven(), "a value at rsp + {bad:#x} does not survive a call");
            assert!(runs == 0 || v.word() == "refuted", "{v:?}");
        }
    }
    // Half of it is enough to lose it.
    let half = keep(0x30).replace("mem64[rsp + 0x30]", "mem64[rsp + 0x1c]");
    assert!(!report(&keep(0x30), &half, &o).verdict.proven());
}

#[test]
fn arguments_on_the_stack() {
    let call = |store: &str| {
        format!("bb0:\n rsp = rsp - 0x38\n {store}\n r9 = 0\n call 0x4000 then bb1\nbb1:\n rsp = rsp + 0x38\n RET")
    };
    let none = call("r8 = 0");
    // What stands in the space of the callee before the call is no argument.
    for at in ["rsp", "rsp + 0x18"] {
        proven(&call(&format!("mem64[{at}] = 5\n r8 = 0")), &none);
        proven(&none, &call(&format!("mem64[{at}] = 5\n r8 = 0")));
    }
    let fifth = call("mem64[rsp + 0x20] = 5\n r8 = 0");
    for (a, b) in [(&fifth, &none), (&none, &fifth)] {
        let v = report(a, b, &options()).verdict;
        assert!(!v.proven(), "{v:?}");
    }
    // If it is known how many bytes the callee takes, the result can be told.
    let o = |n: u32| Options { callee_args: [(0x4000, n)].into(), ..options() };
    assert_eq!(report(&fifth, &none, &o(8)).verdict.word(), "refuted");
    assert!(report(&fifth, &none, &o(0)).verdict.proven());
}

/// A callee gives back rdi, rsi and xmm6 to xmm15 as they were, and changes the other registers.
#[test]
fn registers_across_a_call() {
    let in_frame = "bb0:\n rsp = rsp - 0x48\n mem64[rsp + 0x28] = r8\n mem64[rsp + 0x30] = 0\n call 0x4000 then bb1\nbb1:\n rax = rax + mem64[rsp + 0x28]\n rsp = rsp + 0x48\n RET";
    let o = Options { stack_args: StackArgs::AssumeNone, ..options() };
    let saved = |l: &str, new: &str, back: &str| {
        let n = if l.starts_with('x') { 128 } else { 64 };
        format!(
            "bb0:\n rsp = rsp - 0x58\n mem{n}[rsp + 0x30] = {l}\n {l} = {new}\n call 0x4000 then bb1\nbb1:\n rax = rax + {back}\n {l} = mem{n}[rsp + 0x30]\n rsp = rsp + 0x58\n RET"
        )
    };
    for (l, new, back) in [("rdi", "r8", "rdi"), ("rsi", "r8", "rsi"), ("xmm6", "zx128(r8)", "xmm6[63:0]")] {
        let v = report(in_frame, &saved(l, new, back), &o).verdict;
        assert!(v.proven(), "{l}: {v:?}");
    }
    let lost = in_frame.replace("mem64[rsp + 0x28] = r8", "r11 = r8").replace("mem64[rsp + 0x28]", "r11");
    for runs in [0, 300] {
        assert!(!report(in_frame, &lost, &Options { runs, ..o.clone() }).verdict.proven());
    }
}

/// Without 32 bytes of its own the callee may write over the return address of its caller.
#[test]
fn a_call_without_space_for_the_callee() {
    let with = |n: u32, saved: &str| {
        format!(
            "bb0:\n rsp = rsp - {n:#x}\n mem64[rsp + {:#x}] = rbx\n rbx = {saved}\n call 0x4000 then bb1\nbb1:\n rbx = mem64[rsp + {:#x}]\n rsp = rsp + {n:#x}\n RET",
            n - 8,
            n - 8
        )
    };
    let named = |n: u32| match report(&with(n, "rdi"), &with(n, "rdi + 1"), &options()).verdict {
        Verdict::Proven { assumptions, .. } => Some(assumptions.contains(&Assumption::DeadStack)),
        _ => None,
    };
    assert_eq!(named(0x28), Some(false));
    // The register that was saved in the space of the callee is lost.
    assert_eq!(named(0x20), None);
    let short = |saved: &str| {
        format!("bb0:\n rsp = rsp - 8\n r12 = {saved}\n call 0x4000 then bb1\nbb1:\n r12 = 0\n rsp = rsp + 8\n RET")
    };
    let v = report(&short("rdi"), &short("rdi"), &options()).verdict;
    if let Verdict::Proven { assumptions, .. } = &v {
        assert!(assumptions.contains(&Assumption::DeadStack), "{assumptions:?}");
    }
}

/// Compilers save registers in the 32 bytes above the return address. Nobody else has an address that leads there, and
/// nobody looks at them afterwards.
#[test]
fn registers_saved_above_the_return_address() {
    let a = "bb0:\n mem64[rsp + 8] = rbx\n mem64[rsp + 0x10] = rsi\n rsp = rsp - 8\n mem64[rsp] = rdi\n rsp = rsp - 0x20\n rbx = rcx\n rsi = 0\n rdi = rdx\n goto bb1\nbb1:\n if rsi <u zx64(rdi[3:0]) goto bb2 else bb3\nbb2:\n mem8[rbx + rsi] = mem8[rbx + rsi] ^ 0x5a:8\n rsi = rsi + 1\n goto bb1\nbb3:\n rax = rsi\n rbx = mem64[rsp + 0x30]\n rsi = mem64[rsp + 0x38]\n rsp = rsp + 0x20\n rdi = mem64[rsp]\n rsp = rsp + 8\n RET";
    let b = "bb0:\n rax = 0\n goto bb1\nbb1:\n if rax <u zx64(rdx[3:0]) goto bb2 else bb3\nbb2:\n mem8[rcx + rax] = mem8[rcx + rax] ^ 0x5a:8\n rax = rax + 1\n goto bb1\nbb3:\n RET";
    for (a, b) in [(a, b), (b, a)] {
        let Verdict::Proven { assumptions, .. } = report(a, b, &options()).verdict else { panic!("{a}\n{b}") };
        assert!(assumptions.contains(&Assumption::PrivateFrame), "{assumptions:?}");
        let flat = report(a, b, &Options { private_frame: false, ..options() }).verdict;
        assert!(!flat.proven(), "{flat:?}");
    }
    for wrong in [
        a.replace("rsi = mem64[rsp + 0x38]", "rsi = mem64[rsp + 0x30]"),
        a.replace("rbx = mem64[rsp + 0x30]\n", ""),
        a.replace("mem64[rsp + 0x10] = rsi", "mem64[rsp + 0xf] = rsi"),
        a.replace("mem64[rsp + 0x10] = rsi", "mem64[rsp + 0x10] = rsi\n mem64[rsp + 0x28] = rsi"),
    ] {
        refuted(b, &wrong);
        refuted(a, &wrong);
    }
}

/// They stay there while a callee runs, and are not taken for its arguments.
#[test]
fn registers_saved_above_the_return_address_of_a_caller() {
    let above = "bb0:\n mem64[rsp + 8] = rbx\n rsp = rsp - 0x28\n rbx = rcx\n rcx = rdx\n call 0x4000 then bb1\nbb1:\n rax = rax + rbx\n rbx = mem64[rsp + 0x30]\n rsp = rsp + 0x28\n RET";
    let below = "bb0:\n rsp = rsp - 0x38\n mem64[rsp + 0x30] = rbx\n rbx = rcx\n rcx = rdx\n call 0x4000 then bb1\nbb1:\n rax = rax + rbx\n rbx = mem64[rsp + 0x30]\n rsp = rsp + 0x38\n RET";
    proven(above, above);
    proven(above, &above.replace("rax + rbx", "rbx + rax"));
    // Of two callers that may give a fifth argument, only the second has written something where that would be.
    let Verdict::Proven { assumptions, .. } = report(above, below, &options()).verdict else { panic!("{below}") };
    assert!(assumptions.contains(&Assumption::DeadStack), "{assumptions:?}");
    assert!(!report(below, above, &options()).verdict.proven());
    let o = Options { stack_args: StackArgs::AssumeNone, ..options() };
    for (a, b) in [(above, below), (below, above)] {
        assert!(report(a, b, &o).verdict.proven());
        assert_eq!(report(a, &b.replace("rcx = rdx", "rcx = rdx + 1"), &o).verdict.word(), "refuted");
        assert!(!report(a, &b.replace("mem64[rsp + 0x30]\n", "mem64[rsp + 0x18]\n"), &o).verdict.proven());
    }
}

/// Before a jump to another function the 32 bytes are its own.
#[test]
fn a_jump_to_another_function() {
    let above = "bb0:\n mem64[rsp + 8] = rbx\n rsp = rsp - 0x28\n rbx = rcx\n call 0x4000 then bb1\nbb1:\n rcx = rbx\n rdx = rax\n rbx = mem64[rsp + 0x30]\n rsp = rsp + 0x28\n t0:64 = mem64[rsp]\n rsp = rsp + 8\n call 0x5000 then bb2\nbb2:\n ret t0:64";
    let below = "bb0:\n rsp = rsp - 0x38\n mem64[rsp + 0x30] = rbx\n rbx = rcx\n call 0x4000 then bb1\nbb1:\n rcx = rbx\n rdx = rax\n rbx = mem64[rsp + 0x30]\n rsp = rsp + 0x38\n t0:64 = mem64[rsp]\n rsp = rsp + 8\n call 0x5000 then bb2\nbb2:\n ret t0:64";
    let o = Options { stack_args: StackArgs::AssumeNone, ..options() };
    for (a, b) in [(above, below), (below, above), (above, above)] {
        assert!(report(a, b, &o).verdict.proven());
        assert_eq!(report(a, &b.replace("rcx = rbx", "rcx = rbx + 1"), &o).verdict.word(), "refuted");
    }
    // A fifth argument for it.
    let fifth = |s: &str| above.replace(" rcx = rbx\n", &format!(" rcx = rbx\n mem64[rsp + 0x50] = {s}\n"));
    proven(&fifth("rbx"), &fifth("rcx"));
    let known = Options { callee_args: [(0x5000, 8)].into(), ..options() };
    assert_eq!(report(&fifth("rbx"), &fifth("rbx + 1"), &known).verdict.word(), "refuted");
    assert!(!report(&fifth("rbx"), &fifth("rbx + 1"), &options()).verdict.proven());
}
