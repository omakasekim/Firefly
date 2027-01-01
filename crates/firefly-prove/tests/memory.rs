//! A function in one long piece takes as much memory as it is long, and not the square of that. This is a test of its own
//! because it looks at the memory of the whole program, which Linux tells.
#![cfg(target_os = "linux")]

mod common;

use common::{f, options};
use firefly_prove::{Options, check};

/// The most memory that this program has had so far, in megabytes.
fn most() -> u64 {
    let all = std::fs::read_to_string("/proc/self/status").unwrap();
    let line = all.lines().find_map(|l| l.strip_prefix("VmHWM:")).unwrap();
    line.trim().trim_end_matches(" kB").parse::<u64>().unwrap() / 1024
}

#[test]
fn a_long_block() {
    let steps: String = (1..10_000).map(|n| format!(" t{n}:64 = t{}:64 * 3 + rsi\n", n - 1)).collect();
    let text =
        format!("bb0:\n t0:64 = rdi\n{steps} rax = t9999:64\n t10000:64 = mem64[rsp]\n rsp = rsp + 8\n ret t10000:64");
    let (a, b) = (f(&text), f(&text.replace("t5000:64 * 3 + rsi", "t5000:64 * 3 - rsi")));
    let r = check(&a, &b, &Options { total_ms: 2000, runs: 0, unroll: 0, ..options() }).unwrap();
    assert!(!r.verdict.proven());
    assert!(most() < 800, "{} MB", most());
}
