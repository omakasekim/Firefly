//! Changes correct candidates and asks the gate again. Whatever it still calls proven is run on many inputs by code
//! that shares nothing with the gate.
//!
//! `FIREFLY_MUTANTS=2000 cargo test -p firefly-prove --release --test mutants` tries more of them, and
//! `FIREFLY_SEED` other ones.

mod common;

use common::mutate::{KEY, hidden, mutant};
use common::oracle::difference;
use common::random::Rng;
use common::{f, options};
use firefly_ir::{Function, text};
use firefly_prove::{Options, Verdict, check};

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
    let bytes = r("bb0:\n mem32[rdi] = esi\n mem8[rdi + 2] = rdx[7:0]\n rax = mem64[rdi]\n mem16[rdi + 6] = rax[31:16]\n xmm0 = xmm0 ^ mem128[rdi]\n RET".replace("esi", "rsi[31:0]").as_str());
    vec![
        ("two calls", frame.clone(), frame),
        ("a call in a loop", around.clone(), around),
        ("arguments on the stack", stack.clone(), stack),
        ("a flattened loop", flat, plain),
        ("overlapping accesses", bytes.clone(), bytes),
    ]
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
            Verdict::Proven { certificate, .. } => {
                count[0] += 1;
                if let Some(d) = difference(a, &g, &fixed, &o.outputs, &mut r, 400) {
                    panic!("{name}: called proven, but\n{d}\n{a}\n{g}");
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
    for (name, a, b) in compiled().iter().chain(&written()) {
        let o = Options { outputs: vec![], ..options() };
        let v = check(a, b, &o).unwrap().verdict;
        assert!(v.proven(), "{name}: {v:?}");
        if name.contains(' ') {
            // The oracle must not see differences where there are none, or it would prove nothing here.
            assert_eq!(difference(a, a, &[], &o.outputs, &mut r, 200), None, "{name}");
        }
    }
}

#[test]
fn changes_are_not_proven() {
    let n = number("FIREFLY_MUTANTS", 24);
    let mut pairs = compiled();
    pairs.extend(written());
    hunt(&pairs, n, &quick(), false);
}

#[test]
fn changes_for_one_input_are_not_proven() {
    let n = number("FIREFLY_MUTANTS", 24);
    let mut pairs = compiled();
    pairs.extend(written());
    hunt(&pairs, n, &quick(), true);
}
