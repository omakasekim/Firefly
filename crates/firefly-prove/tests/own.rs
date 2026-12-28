//! What a function has above its frame: the return address, and the arguments that it has got on the stack. They belong
//! to it, but a result has to say so where it matters.

mod common;

use common::oracle::{Granted, differ};
use common::random::Rng;
use common::{f, options, refuted, run};
use firefly_prove::{Assumption, Options, StackArgs, Verdict};

fn r(s: &str) -> String {
    s.replace("RET", "t9:64 = mem64[rsp]\n rsp = rsp + 8\n ret t9:64")
}

/// What a proof takes for granted. It has to be one.
fn proven(a: &str, b: &str, o: &Options) -> Vec<Assumption> {
    let (a, b) = (r(a), r(b));
    match run(&a, &b, o).verdict {
        Verdict::Proven { assumptions, certificate } => {
            assert_eq!(certificate.verify(&o.solver).unwrap(), assumptions);
            // Whoever sees no more than the result says cannot tell them apart.
            let seen = differ(&f(&a), &f(&b), &[], &[], &mut Rng(3), 300, Granted::by(&assumptions));
            assert_eq!(seen, None, "{a}\n{b}");
            assumptions
        }
        v => panic!("{v:?}\n{a}\n{b}"),
    }
}

/// Not proven, with test runs and without.
fn refused(a: &str, b: &str, o: &Options) {
    for runs in [0, o.runs] {
        let v = run(&r(a), &r(b), &Options { runs, total_ms: 30_000, ..o.clone() }).verdict;
        assert!(!v.proven(), "{v:?}\n{a}\n{b}");
    }
}

/// The functions differ, and it takes more than what the result says not to see it.
fn told_apart(a: &str, b: &str, granted: Granted) {
    assert!(differ(&f(&r(a)), &f(&r(b)), &[], &[], &mut Rng(3), 300, granted).is_some(), "{a}\n{b}");
}

#[test]
fn a_return_address_that_is_read_early() {
    let late = "bb0:\n mem64[rdi] = rsi\n RET";
    let early = "bb0:\n t1:64 = mem64[rsp]\n mem64[rdi] = rsi\n rsp = rsp + 8\n ret t1:64";
    for (a, b) in [(late, early), (early, late)] {
        assert!(proven(a, b, &options()).contains(&Assumption::PrivateFrame));
        // Without the assumption there is an input that shows the difference.
        let v = run(&r(a), &r(b), &Options { private_frame: false, ..options() }).verdict;
        assert_eq!(v.word(), "refuted", "{v:?}");
    }
    // The function writes there itself.
    let own = "bb0:\n mem64[rsp] = rsi\n mem64[rdi] = rsi\n RET";
    refuted(&r(own), &r(early));
    proven(own, "bb0:\n mem64[rdi] = rsi\n rsp = rsp + 8\n ret rsi", &options());
}

/// A callee does not touch the return address of its caller, wherever that has it.
#[test]
fn a_return_address_across_a_call() {
    let with = |before: &str, after: &str| {
        format!(
            "bb0:\n {before}\n rsp = rsp - 8\n rdi = 5\n call 0x4000 then bb1\nbb1:\n rsp = rsp + 8\n {after}\n RET"
        )
    };
    let plain = with("rcx = 0", "rcx = 0");
    // This one goes back to somewhere else.
    let new = with("mem64[rsp] = rsi", "rcx = 0");
    proven(&new, &with("mem64[rsp] = rsi + 1\n mem64[rsp] = mem64[rsp] - 1", "rcx = 0"), &options());
    refuted(&r(&plain), &r(&new));
    refuted(&r(&new), &r(&plain));
    // rsi does not survive the call.
    refuted(&r(&new), &r(&with("rcx = 0", "mem64[rsp] = rsi")));
}

#[test]
fn an_argument_that_is_read_again_and_again() {
    let each = "bb0:\n rcx = 0\n goto bb1\nbb1:\n if rcx <u zx64(rsi[3:0]) goto bb2 else bb3\nbb2:\n mem64[rdi + rcx * 8] = mem64[rsp + 8]\n rcx = rcx + 1\n goto bb1\nbb3:\n rax = mem64[rsp + 8]\n RET";
    let once = "bb0:\n rcx = 0\n t0:64 = mem64[rsp + 8]\n goto bb1\nbb1:\n if rcx <u zx64(rsi[3:0]) goto bb2 else bb3\nbb2:\n mem64[rdi + rcx * 8] = t0:64\n rcx = rcx + 1\n goto bb1\nbb3:\n rax = t0:64\n RET";
    for (a, b) in [(each, once), (once, each)] {
        let named = proven(a, b, &options());
        assert!(named.contains(&Assumption::OwnArgs(8)), "{named:?}");
        assert!(!named.iter().any(|a| matches!(a, Assumption::SpentArgs(_))), "{named:?}");
        refused(a, b, &Options { private_frame: false, ..options() });
    }
    // Where nothing depends on it, nothing is said.
    let named = proven(each, each, &options());
    assert!(!named.iter().any(|a| matches!(a, Assumption::OwnArgs(_))), "{named:?}");
    // The next argument is another one, and not one of this function.
    refuted(&r(each), &r(&once.replace("rsp + 8]", "rsp + 0x10]")));
    refuted(&r(each), &r(&each.replace("bb3:\n rax", "bb3:\n mem64[rsp + 0x10] = 0\n rax")));
}

#[test]
fn an_argument_that_is_changed_in_place() {
    let in_place = "bb0:\n mem64[rsp + 8] = mem64[rsp + 8] + rdi\n rax = mem64[rsp + 8] * 3\n RET";
    let spared = "bb0:\n rax = (mem64[rsp + 8] + rdi) * 3\n RET";
    for (a, b) in [(in_place, spared), (spared, in_place)] {
        let named = proven(a, b, &options());
        assert!(named.contains(&Assumption::SpentArgs(8)), "{named:?}");
        // That it has got one is taken for granted as well.
        assert!(named.contains(&Assumption::OwnArgs(8)), "{named:?}");
        told_apart(a, b, Granted::default());
    }
    let named = proven(in_place, &in_place.replace("* 3", "* 4 - mem64[rsp + 8]"), &options());
    assert!(!named.iter().any(|a| matches!(a, Assumption::SpentArgs(_))), "{named:?}");
    refuted(&r(in_place), &r(&spared.replace("+ rdi", "- rdi")));
    refuted(&r(in_place), &r(&spared.replace(" RET", " mem64[rsp + 0x10] = rdi\n RET")));
    refuted(&r(in_place), &r(&spared.replace(" RET", " mem8[rsp + 0x10] = rdi[7:0]\n RET")));
    // A function that says nothing of arguments has none.
    refuted(&r("bb0:\n rax = 1\n RET"), &r("bb0:\n rax = 1\n mem64[rsp + 8] = 1\n RET"));
    // Only half of it is known.
    let half = "bb0:\n rax = zx64(mem32[rsp + 8])\n RET";
    refuted(&r(half), &r("bb0:\n rax = zx64(mem32[rsp + 8])\n mem8[rsp + 0xc] = 1:8\n RET"));
    let named = proven(half, "bb0:\n rax = zx64(mem32[rsp + 8])\n mem8[rsp + 0xb] = 1:8\n RET", &options());
    assert!(named.contains(&Assumption::SpentArgs(4)), "{named:?}");
}

/// What a function has left there at a trap can be seen by nobody but its caller.
#[test]
fn an_argument_at_a_trap() {
    let a = "bb0:\n if mem64[rsp + 8] == 0 goto bb1 else bb2\nbb1:\n mem64[rsp + 8] = 1\n trap 3\nbb2:\n RET";
    let b = "bb0:\n if mem64[rsp + 8] == 0 goto bb1 else bb2\nbb1:\n trap 3\nbb2:\n RET";
    for (a, b) in [(a, b), (b, a)] {
        let named = proven(a, b, &options());
        assert!(named.contains(&Assumption::SpentArgs(8)), "{named:?}");
        refuted(&r(a), &r(&b.replace("trap 3", "mem64[rdi] = 1\n trap 3")));
    }
}

#[test]
fn an_argument_across_a_call() {
    let again =
        "bb0:\n rsp = rsp - 0x18\n call 0x4000 then bb1\nbb1:\n rax = rax + mem64[rsp + 0x20]\n rsp = rsp + 0x18\n RET";
    let saved = "bb0:\n rsp = rsp - 0x18\n mem64[rsp + 0x10] = rbx\n rbx = mem64[rsp + 0x20]\n call 0x4000 then bb1\nbb1:\n rax = rax + rbx\n rbx = mem64[rsp + 0x10]\n rsp = rsp + 0x18\n RET";
    let o = Options { stack_args: StackArgs::AssumeNone, ..options() };
    for (a, b) in [(again, saved), (saved, again)] {
        assert!(proven(a, b, &o).contains(&Assumption::OwnArgs(8)));
        refused(a, &b.replace("+ 0x20]", "+ 0x28]"), &o);
    }
    // The callee gets its address.
    let given = again.replace(" call", " rdi = rsp + 0x20\n call");
    refused(&given, &saved.replace(" call", " rdi = rsp + 0x20\n call"), &o);
    proven(&given, &given, &o);
}

/// Before a jump to another function its arguments on the stack lie where those of the function were.
#[test]
fn arguments_for_the_next_function() {
    let with =
        |s: &str| format!("bb0:\n {s}\n t0:64 = mem64[rsp]\n rsp = rsp + 8\n call 0x5000 then bb1\nbb1:\n ret t0:64");
    let a = with("mem64[rsp + 8] = mem64[rsp + 8] + rdi");
    proven(&a, &with("mem64[rsp + 8] = rdi + mem64[rsp + 8]"), &options());
    let dropped = with("rax = rax");
    told_apart(&a, &dropped, Granted { own: 8, spent: 8, ..Granted::default() });
    for b in [&dropped, &with("mem64[rsp + 8] = mem64[rsp + 8] - rdi")] {
        refused(&a, b, &options());
        refused(b, &a, &options());
        let known = Options { callee_args: [(0x5000, 8)].into(), ..options() };
        refuted_with(&a, b, &known);
        // It is said that the callee takes none.
        let none = Options { callee_args: [(0x5000, 0)].into(), ..options() };
        let named = proven(&a, b, &none);
        assert!(named.iter().any(|a| matches!(a, Assumption::NoStackArgs(_))), "{named:?}");
    }
}

fn refuted_with(a: &str, b: &str, o: &Options) {
    let v = run(&r(a), &r(b), o).verdict;
    assert_eq!(v.word(), "refuted", "{v:?}\n{a}\n{b}");
    refused(a, b, o);
}

/// Only what runs after a call can meet what a callee has left. In a loop before the last jump that is nothing.
#[test]
fn a_loop_before_a_jump_to_a_function() {
    let a = "bb0:\n rsp = rsp - 0x28\n mem64[rsp + 8] = rsi\n mem64[rsp + 0x10] = rdx\n rcx = 0\n rax = 0\n goto bb1\nbb1:\n if rcx <u zx64(rdi[3:0]) goto bb2 else bb3\nbb2:\n rax = rax + mem64[rsp + 8 + (rcx & 1) * 8]\n rcx = rcx + 1\n goto bb1\nbb3:\n rdi = rax\n rsp = rsp + 0x28\n t0:64 = mem64[rsp]\n rsp = rsp + 8\n call 0x5000 then bb4\nbb4:\n ret t0:64";
    let named = proven(a, &a.replace("(rcx & 1) * 8", "((rcx * 8) & 8)"), &options());
    assert!(!named.contains(&Assumption::DeadStack), "{named:?}");
    // With a call in the loop it is not known whether the place that is read is one where the callee was.
    let around = a
        .replace("rcx = rcx + 1\n goto bb1", "call 0x4000 then bb5")
        .replace("\nbb4:", "\nbb5:\n rcx = rax\n rdi = rdx\n goto bb1\nbb4:");
    let named = proven(&renumbered(&around), &renumbered(&around), &options());
    assert!(named.contains(&Assumption::DeadStack), "{named:?}");
}

/// Blocks have to stand in their order.
fn renumbered(s: &str) -> String {
    s.replace("bb4", "bbX").replace("bb5", "bb4").replace("bbX", "bb5")
}

/// A call alone needs the assumption that nobody leads the callee into the frame.
#[test]
fn a_callee_that_could_find_the_frame() {
    let with = |s: &str| format!("bb0:\n rsp = rsp - 0x18\n {s}\n call 0x4000 then bb1\nbb1:\n rsp = rsp + 0x18\n RET");
    let o = Options { callee_args: [(0x4000, 0)].into(), ..options() };
    let named = proven(&with("mem64[rsp + 8] = rdi"), &with("mem64[rsp + 8] = 0"), &o);
    assert!(named.contains(&Assumption::PrivateFrame), "{named:?}");
}

/// The callee is known to take eight bytes, and there is no place for them in one of the frames, or nobody has
/// written them.
#[test]
fn arguments_that_are_not_there() {
    let with = |n: u32, s: &str| {
        format!("bb0:\n rsp = rsp - {n:#x}\n {s}\n call 0x4000 then bb1\nbb1:\n rsp = rsp + {n:#x}\n RET")
    };
    let o = |n: u32| Options { callee_args: [(0x4000, n)].into(), ..options() };
    let given = with(8, "mem64[rsp] = rdi");
    let larger = with(0x18, "mem64[rsp] = rdi");
    proven(&given, &larger, &o(8));
    // The return address of the original would be the second. That is the same only if all of the stack is.
    proven(&given, &given, &o(16));
    refused(&given, &larger, &o(16));
    refused(&larger, &given, &o(16));
    let nothing = with(0x18, "rax = rax");
    proven(&nothing, &nothing, &o(8));
    refused(&nothing, &with(0x28, "rax = rax"), &o(8));
    refused(&nothing, &with(0x18, "mem64[rsp] = 0"), &o(8));
}
