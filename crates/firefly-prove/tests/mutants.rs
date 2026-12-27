//! Changes correct candidates and asks the gate again. Whatever it still calls proven is run on many inputs by code
//! that shares nothing with the gate.
//!
//! `FIREFLY_MUTANTS=2000 cargo test -p firefly-prove --release --test mutants` tries more of them, and
//! `FIREFLY_SEED` other ones.

mod common;

use common::mutate::{KEY, copies, hidden, mutant};
use common::oracle::{Granted, differ, difference, longer, more_with, unnamed};
use common::random::Rng;
use common::{ARRAY, f, options};
use firefly_ir::{Function, text};
use firefly_prove::{Assumption, Options, Verdict, check};

fn number(name: &str, default: u64) -> u64 {
    std::env::var(name).ok().and_then(|v| v.parse().ok()).unwrap_or(default)
}

/// C functions as clang compiled them without and with optimisation, for x86-64, lifted by `firefly-lift`.
fn compiled() -> Vec<(&'static str, Function, Function)> {
    macro_rules! pair {
        ($n:literal) => {
            ($n, include_str!(concat!("data/", $n, ".O0.txt")), include_str!(concat!("data/", $n, ".O2.txt")))
        };
    }
    let all =
        [pair!("len"), pair!("sum"), pair!("xorbuf"), pair!("collatz"), pair!("hash"), pair!("maxi"), pair!("mix")];
    all.map(|(n, a, b)| (n, text::parse(a).unwrap(), text::parse(b).unwrap())).into()
}

fn written() -> Vec<(&'static str, Function, Function)> {
    let r = |s: &str| f(&s.replace("RET", "t9:64 = mem64[rsp]\n rsp = rsp + 8\n ret t9:64"));
    let frame = r(
        "bb0:\n mem64[rsp - 8] = rbx\n rsp = rsp - 0x28\n mem64[rsp + 8] = rdi\n rbx = rsi\n rdi = rsi\n call 0x4000 then bb1\nbb1:\n rcx = mem64[rsp + 8]\n mem64[rcx] = rax\n rdi = rcx + rbx\n call 0x5000 then bb2\nbb2:\n rax = rax ^ rbx\n rsp = rsp + 0x28\n rbx = mem64[rsp - 8]\n RET",
    );
    let around = r(
        "bb0:\n mem64[rsp - 8] = rbx\n mem64[rsp - 16] = rbp\n rsp = rsp - 0x18\n rbx = zx64(rdi[3:0])\n rbp = 0\n goto bb1\nbb1:\n if rbx == 0 goto bb4 else bb2\nbb2:\n rdi = rbx\n rsi = rbp\n call 0x4000 then bb3\nbb3:\n rbp = rbp + rax\n rbx = rbx - 1\n goto bb1\nbb4:\n rax = rbp\n rsp = rsp + 0x18\n rbx = mem64[rsp - 8]\n rbp = mem64[rsp - 16]\n RET",
    );
    let stack = r(
        "bb0:\n rsp = rsp - 0x18\n mem64[rsp] = rdi * 3\n mem64[rsp + 8] = rsi\n call 0x4000 then bb1\nbb1:\n rax = rax + 1\n rsp = rsp + 0x18\n RET",
    );
    let flat = r(
        "bb0:\n t0:32 = 7\n rcx = 0\n rax = 0\n goto bb1\nbb1:\n switch zx64(t0:32) { 7: bb2, 13: bb3, 99: bb4, else: bb5 }\nbb2:\n t0:32 = ite(rcx <u zx64(rdi[4:0]), 13:32, 99:32)\n goto bb1\nbb3:\n rax = rax + mem64[rsi + rcx * 8]\n mem64[rsi + rcx * 8] = rax\n rcx = rcx + 1\n t0:32 = 7\n goto bb1\nbb4:\n RET\nbb5:\n trap 3",
    );
    let plain = r(
        "bb0:\n rcx = 0\n rax = 0\n goto bb1\nbb1:\n if rcx <u zx64(rdi[4:0]) goto bb2 else bb3\nbb2:\n rax = rax + mem64[rsi + rcx * 8]\n mem64[rsi + rcx * 8] = rax\n rcx = rcx + 1\n goto bb1\nbb3:\n RET",
    );
    let array = r(ARRAY);
    let local = r(
        "bb0:\n rsp = rsp - 0x18\n mem64[rsp + 0x10] = rbx\n mem64[rsp + 8] = rdi\n rbx = rsi\n rdi = rsp + 8\n call 0x4000 then bb1\nbb1:\n rax = rax + mem64[rsp + 8] * 3 + rbx\n rbx = mem64[rsp + 0x10]\n rsp = rsp + 0x18\n RET",
    );
    let windows = |s: &str| {
        let s = s.replace("RET", "t9:64 = mem64[rsp]\n rsp = rsp + 8\n ret t9:64");
        text::parse(&format!("fn f @ 0x1000 windows {{\n{s}\n}}")).unwrap()
    };
    let calls = windows(
        "bb0:\n mem64[rsp + 8] = rcx\n rsp = rsp - 0x48\n mem64[rsp + 0x38] = rdi\n mem128[rsp + 0x20] = xmm6\n rdi = rdx\n xmm6 = zx128(rcx)\n rdx = 5\n call 0x4000 then bb1\nbb1:\n rcx = rax + rdi\n rdx = xmm6[63:0]\n call 0x5000 then bb2\nbb2:\n rax = rax ^ rdi\n xmm6 = mem128[rsp + 0x20]\n rdi = mem64[rsp + 0x38]\n rsp = rsp + 0x48\n RET",
    );
    let saves = windows(
        "bb0:\n mem64[rsp + 8] = rbx\n mem64[rsp + 0x10] = rsi\n rsp = rsp - 0x28\n rbx = rcx\n rsi = 0\n goto bb1\nbb1:\n if rsi <u zx64(rdx[3:0]) goto bb2 else bb3\nbb2:\n mem64[rbx + rsi * 8] = mem64[rbx + rsi * 8] ^ 0x5a\n rsi = rsi + 1\n goto bb1\nbb3:\n rcx = rbx\n rdx = rsi\n call 0x4000 then bb4\nbb4:\n rax = rax + rsi\n rbx = mem64[rsp + 0x30]\n rsi = mem64[rsp + 0x38]\n rsp = rsp + 0x28\n RET",
    );
    let seventh = r(
        "bb0:\n rcx = 0\n mem64[rsp + 8] = mem64[rsp + 8] + rdx\n goto bb1\nbb1:\n if rcx <u zx64(rsi[3:0]) goto bb2 else bb3\nbb2:\n mem64[rdi + rcx * 8] = mem64[rsp + 8]\n rcx = rcx + 1\n goto bb1\nbb3:\n rax = mem64[rsp + 8] * 3\n RET",
    );
    let once = r(
        "bb0:\n rcx = 0\n t0:64 = mem64[rsp + 8] + rdx\n goto bb1\nbb1:\n if rcx <u zx64(rsi[3:0]) goto bb2 else bb3\nbb2:\n mem64[rdi + rcx * 8] = t0:64\n rcx = rcx + 1\n goto bb1\nbb3:\n rax = t0:64 * 3\n RET",
    );
    let jump = f(
        "bb0:\n rsp = rsp - 0x18\n mem64[rsp + 8] = rbx\n rbx = rdi\n call 0x4000 then bb1\nbb1:\n rdi = rax + rbx\n mem64[rsp + 0x20] = mem64[rsp + 0x20] ^ rbx\n rbx = mem64[rsp + 8]\n rsp = rsp + 0x18\n t0:64 = mem64[rsp]\n rsp = rsp + 8\n call 0x5000 then bb2\nbb2:\n ret t0:64",
    );
    let bytes = r("bb0:\n mem32[rdi] = esi\n mem8[rdi + 2] = rdx[7:0]\n rax = mem64[rdi]\n mem16[rdi + 6] = rax[31:16]\n xmm0 = xmm0 ^ mem128[rdi]\n RET".replace("esi", "rsi[31:0]").as_str());
    vec![
        ("two calls", frame.clone(), frame),
        ("a call in a loop", around.clone(), around),
        ("arguments on the stack", stack.clone(), stack),
        ("a flattened loop", flat, plain),
        ("overlapping accesses", bytes.clone(), bytes),
        ("an array in the frame", array.clone(), array),
        ("a local that is given away", local.clone(), local),
        ("two calls on Windows", calls.clone(), calls),
        ("registers above the return address", saves.clone(), saves),
        ("an argument on the stack", seventh.clone(), seventh.clone()),
        ("an argument that is read once", seventh, once),
        ("a jump to a function", jump.clone(), jump),
    ]
}

/// Functions that look at what a callee has left on the stack. They are not proven to be the same as themselves, and
/// what a callee saves tells them from others that seem to be the same.
fn nosy() -> Vec<(&'static str, Function, Function)> {
    let r = |s: &str| f(&s.replace("RET", "t9:64 = mem64[rsp]\n rsp = rsp + 8\n ret t9:64"));
    let array = r(&ARRAY.replace("rax = rax + mem64", "rax = rax + mem64[rsp - 0x20] + mem64"));
    let plain = r(
        "bb0:\n rsp = rsp - 0x18\n mem64[rsp + 0x10] = rbx\n rbx = rdi\n call 0x4000 then bb1\nbb1:\n rax = rax + mem64[rsp - 0x10]\n rbx = mem64[rsp + 0x10]\n rsp = rsp + 0x18\n RET",
    );
    vec![("leftovers and an array", array.clone(), array), ("leftovers of a callee", plain.clone(), plain)]
}

/// Loops that do two or three rounds at once, or some before they begin, against the original.
fn rounds() -> Vec<(&'static str, Function, Function)> {
    let all = compiled().into_iter().chain(written()).enumerate();
    all.map(|(n, (name, a, b))| (name, a, copies(&b, 2 + n % 2, n % 3 == 0))).collect()
}

fn hunt(pairs: &[(&str, Function, Function)], n: u64, o: &Options, hide: bool) {
    let mut r = Rng(number("FIREFLY_SEED", 1) << 32 | u64::from(hide));
    let mut count = [0; 3];
    let mut seen = 0;
    let mut k = 0;
    while k < n {
        let (name, a, b) = &pairs[(k % pairs.len() as u64) as usize];
        let g = if hide { hidden(b, &mut r) } else { mutant(b, &mut r) };
        let Some(g) = g else { continue };
        k += 1;
        let fixed = if hide { vec![KEY] } else { vec![] };
        // Compiled functions leave different things in the registers that are no results.
        let o = &Options { outputs: if name.contains(' ') { o.outputs.clone() } else { vec![] }, ..o.clone() };
        match check(a, &g, o).unwrap().verdict {
            Verdict::Proven { certificate, assumptions } => {
                count[0] += 1;
                let granted = Granted::by(&assumptions);
                if let Some(d) = differ(a, &g, &fixed, &o.outputs, &mut r, 400, granted) {
                    panic!("{name}: called proven, but\n{d}\n{a}\n{g}");
                }
                let named = assumptions.iter().any(|a| matches!(a, Assumption::MoreAccesses(_)));
                if !named && let Some(d) = more_with(a, &g, &fixed, &mut r, 200, granted) {
                    panic!("{name}: the candidate uses more memory, and nobody says so:\n{d}\n{a}\n{g}");
                }
                if let Some(d) = unnamed(a, &g, &fixed, &mut r, 200, &assumptions) {
                    panic!("{name}: nobody says that {d}\n{assumptions:?}\n{a}\n{g}");
                }
                let nodes = certificate.proof.covers.each_ref().map(|c| c.nodes.len());
                if let Some(d) = longer([a, &g], nodes, &fixed, &mut r, 200, granted) {
                    panic!("{name}: only one side ends:\n{d}\n{a}\n{g}");
                }
                certificate.verify(&o.solver).unwrap();
            }
            Verdict::Refuted(c) => {
                count[2] += 1;
                seen += u32::from(difference(a, &g, &fixed, &o.outputs, &mut r, 400).is_some());
                assert_eq!(c.replay(a, &g, o).as_ref(), Some(&c.difference), "{name}\n{a}\n{g}");
            }
            _ => count[1] += 1,
        }
    }
    // An oracle that sees nothing would make every proof look right.
    assert!(seen * 2 > count[2], "the oracle saw {seen} of {}", count[2]);
    println!("[proven, unknown, refuted]: {count:?}; the oracle saw {seen} of the refuted");
}

fn quick() -> Options {
    Options {
        runs: 40,
        total_ms: 6_000,
        unroll: 0,
        solver: firefly_prove::Solver { timeout_ms: 1500, ..Default::default() },
        ..options()
    }
}

#[test]
fn the_unchanged_ones_are_proven() {
    let mut r = Rng(5);
    for (name, a, b) in compiled().iter().chain(&written()).chain(&rounds()) {
        let o = Options { outputs: vec![], ..options() };
        let v = check(a, b, &o).unwrap().verdict;
        assert!(v.proven(), "{name}: {v:?}");
        if name.contains(' ') {
            // The oracle must not see differences where there are none, or it would prove nothing here.
            assert_eq!(difference(a, a, &[], &o.outputs, &mut r, 200), None, "{name}");
        }
    }
}

/// A change can leave anything in the stack pointer, and the callee puts something there all the same.
#[test]
fn the_oracle_takes_any_stack_pointer() {
    let call = |abi: &str, rsp: &str| {
        let s = "bb0:\n rsp = RSP\n call 0x4000 then bb1\nbb1:\n t0:64 = mem64[rsp]\n rsp = rsp + 8\n ret t0:64";
        text::parse(&format!("fn f @ 0x1000 {abi} {{\n{}\n}}", s.replace("RSP", rsp))).unwrap()
    };
    for abi in ["sysv", "windows"] {
        for rsp in ["0", "0x10", "0xfffffffffffffff8", "0xffffffffffffffd8"] {
            let d = difference(&call(abi, "rsp"), &call(abi, rsp), &[], &[], &mut Rng(1), 50);
            assert!(d.is_some(), "{abi} {rsp}");
        }
    }
}

#[test]
fn changes_are_not_proven() {
    let n = number("FIREFLY_MUTANTS", 34);
    let mut pairs = compiled();
    pairs.extend(written());
    pairs.extend(nosy());
    hunt(&pairs, n, &quick(), false);
}

#[test]
fn changes_for_one_input_are_not_proven() {
    let n = number("FIREFLY_MUTANTS", 34);
    let mut pairs = compiled();
    pairs.extend(written());
    pairs.extend(nosy());
    hunt(&pairs, n, &quick(), true);
}

/// A change in one of several copies of a loop shows in every second or third round only, or only behind the first.
#[test]
fn changes_of_some_rounds_are_not_proven() {
    hunt(&rounds(), number("FIREFLY_MUTANTS", 34), &quick(), false);
}
