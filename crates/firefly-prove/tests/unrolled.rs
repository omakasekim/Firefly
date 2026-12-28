//! Loops that do not go in step: one side does in a round what takes the other several, does some rounds before or
//! after its loop, or has a loop where the other has none.

mod common;

use common::{f, options, proven, refused, refused_with, refuted};
use firefly_prove::certificate::make;
use firefly_prove::kernel::check_shape;
use firefly_prove::proof::Proof;
use firefly_prove::solver::Sat;
use firefly_prove::{Options, Report, Verdict, check};

fn r(s: &str) -> String {
    s.replace("RET", "t9:64 = mem64[rsp]\n rsp = rsp + 8\n ret t9:64")
}

/// A hash over the `rsi` bytes at `rdi`.
const HASH: &str = "bb0:\n rax = 0x1505\n rcx = 0\n goto bb1\nbb1:\n if rcx <u rsi goto bb2 else bb3\nbb2:\n rax = (rax ^ zx64(mem8[rdi + rcx])) * 0x1b3\n rcx = rcx + 1\n goto bb1\nbb3:\n RET";

/// One round of it with the byte at an address.
fn round(at: &str) -> String {
    format!(" rax = (rax ^ zx64(mem8[{at}])) * 0x1b3\n")
}

/// So many rounds at once, and what is left one by one.
fn at_once(n: u64) -> String {
    let rounds: String = (0..n).map(|k| round(&format!("rdi + rcx + {k}"))).collect();
    r(&format!(
        "bb0:\n rax = 0x1505\n rcx = 0\n r8 = rsi & {:#x}\n goto bb1\nbb1:\n if rcx == r8 goto bb3 else bb2\nbb2:\n{rounds} rcx = rcx + {n}\n goto bb1\nbb3:\n if rcx <u rsi goto bb4 else bb5\nbb4:\n{} rcx = rcx + 1\n goto bb3\nbb5:\n RET",
        n.wrapping_neg(),
        round("rdi + rcx"),
    ))
}

#[test]
fn four_rounds_at_once() {
    let a = r(HASH);
    for n in [2, 4] {
        proven(&a, &at_once(n));
        proven(&at_once(n), &a);
    }
    let b = at_once(4);
    // One round is wrong, one is left out, and one is done twice.
    refuted(&a, &b.replacen("rcx + 2])) * 0x1b3", "rcx + 2])) * 0x1b5", 1));
    refuted(&a, &b.replacen("rdi + rcx + 3", "rdi + rcx + 2", 1));
    refuted(&a, &b.replace("rcx = rcx + 4", "rcx = rcx + 5"));
    // The tail is not done, or once too often.
    refuted(&a, &b.replace("if rcx <u rsi goto bb4 else bb5", "goto bb5"));
    refuted(&a, &b.replace("if rcx <u rsi goto bb4 else bb5", "if rcx <=u rsi goto bb4 else bb5"));
    // Eight where the mask is for four: if four are left, the counter steps over the limit and never comes back to it.
    no_end(&refused(&a, &at_once(8).replace("fffffff8", "fffffffc")));
}

/// A loop that never ends is no difference that a run can show, but the reason names the input.
fn no_end(report: &Report) {
    let Verdict::Unknown { why } = &report.verdict else { panic!("{:?}", report.verdict) };
    assert!(why.contains("the original returns after") && why.contains("the candidate has not ended after"), "{why}");
}

#[test]
fn both_sides_several_rounds_at_once() {
    refused(&at_once(4), &at_once(2).replacen("0x1b3", "0x1b5", 1));
    proven(&at_once(4), &at_once(2));
}

/// The sum of the counter and four may be too large for a register. No run gets there, but the functions differ.
#[test]
fn a_limit_that_overflows() {
    let b = at_once(4).replace("if rcx == r8 goto bb3 else bb2", "if rcx + 4 <=u rsi goto bb2 else bb3");
    refused(&r(HASH), &b);
    // With eight bits a run does, and then the loop never ends.
    let short = |s: &str| {
        s.replace("rcx <u rsi", "rcx[7:0] <u rsi[7:0]")
            .replace("rcx + 4 <=u rsi", "rcx[7:0] + 4 <=u rsi[7:0]")
            .replace("rdi + rcx", "rdi + zx64(rcx[7:0])")
    };
    no_end(&refused(&short(&r(HASH)), &short(&b)));
    // Written so that nothing overflows it is right.
    let c = at_once(4).replace("if rcx == r8 goto bb3 else bb2", "if 4 <=u rsi - rcx goto bb2 else bb3");
    proven(&r(HASH), &c);
}

/// Pairs are counted down, and a last single byte is dealt with behind the loop.
#[test]
fn the_last_round_behind_the_loop() {
    let b = r(&format!(
        "bb0:\n rax = 0x1505\n rcx = rdi\n r8 = rsi >>u 1\n if r8 == 0 goto bb2 else bb1\nbb1:\n{}{} rcx = rcx + 2\n r8 = r8 - 1\n if r8 != 0 goto bb1 else bb2\nbb2:\n if rsi[0:0] == 1 goto bb3 else bb4\nbb3:\n{} goto bb4\nbb4:\n RET",
        round("rcx"),
        round("rcx + 1"),
        round("rcx"),
    ));
    let a = r(HASH);
    proven(&a, &b);
    proven(&b, &a);
    refuted(&a, &b.replace("rsi[0:0] == 1", "rsi[1:1] == 1"));
    // Without pairs this counts down from zero, and nobody can wait for the end of that.
    refused(&a, &b.replace("if r8 == 0 goto bb2 else bb1", "goto bb1"));
}

/// The first round stands before the loop.
#[test]
fn the_first_round_before_the_loop() {
    let b = r(&format!(
        "bb0:\n rax = 0x1505\n rcx = 1\n if rsi == 0 goto bb4 else bb1\nbb1:\n{} goto bb2\nbb2:\n if rcx <u rsi goto bb3 else bb4\nbb3:\n{} rcx = rcx + 1\n goto bb2\nbb4:\n RET",
        round("rdi"),
        round("rdi + rcx"),
    ));
    let a = r(HASH);
    proven(&a, &b);
    proven(&b, &a);
    refuted(&a, &b.replace("rcx = 1", "rcx = 0"));
    refuted(&a, &b.replace("if rsi == 0 goto bb4 else bb1", "goto bb1"));
}

/// The first half in one loop, the rest in the next one.
#[test]
fn a_loop_in_two_parts() {
    let b = r(&format!(
        "bb0:\n rax = 0x1505\n rcx = 0\n r8 = rsi >>u 1\n goto bb1\nbb1:\n if rcx <u r8 goto bb2 else bb3\nbb2:\n{} rcx = rcx + 1\n goto bb1\nbb3:\n if rcx <u rsi goto bb4 else bb5\nbb4:\n{} rcx = rcx + 1\n goto bb3\nbb5:\n RET",
        round("rdi + rcx"),
        round("rcx + rdi"),
    ));
    let a = r(HASH);
    proven(&a, &b);
    proven(&b, &a);
    refuted(&a, &b.replace("rcx + rdi", "rcx + rsi"));
    // Half of a number is never negative, the number itself may be.
    proven(&a, &b.replace("if rcx <u r8", "if rcx <s r8"));
    refused(&a, &b.replace("if rcx <u rsi", "if rcx <s rsi"));
}

/// The end is found in the middle of three rounds.
#[test]
fn a_length_in_steps_of_three() {
    let a = r(
        "bb0:\n rax = 0\n goto bb1\nbb1:\n if mem8[rdi + zx64(rax[31:0])] == 0 goto bb3 else bb2\nbb2:\n rax = zx64(rax[31:0] + 1)\n goto bb1\nbb3:\n RET",
    );
    let b = r(
        "bb0:\n t0:32 = 0\n goto bb1\nbb1:\n if mem8[rdi + zx64(t0:32)] == 0 goto bb5 else bb2\nbb2:\n t0:32 = t0:32 + 1\n if mem8[rdi + zx64(t0:32)] <u 1 goto bb5 else bb3\nbb3:\n t0:32 = t0:32 + 1\n if (mem8[rdi + zx64(t0:32)] ^ 0xff) == 0xff goto bb5 else bb4\nbb4:\n t0:32 = t0:32 + 1\n goto bb1\nbb5:\n rax = cat(0:32, t0:32)\n RET",
    );
    proven(&a, &b);
    proven(&b, &a);
    refuted(&a, &b.replacen("t0:32 = t0:32 + 1", "t0:32 = t0:32 + 2", 1));
    // A 64-bit counter goes on where the other one starts again. No run shows that.
    let wide =
        a.replace("rax[31:0] + 1", "rax + 1").replace("zx64(rax + 1)", "rax + 1").replace("zx64(rax[31:0])", "rax");
    refused(&a, &wide);
    refused(&b, &wide);
}

/// Bits are counted one after the other, or all together.
#[test]
fn a_loop_of_one_side() {
    let a = r(
        "bb0:\n rcx = zx64(rdi[7:0])\n rax = 0\n goto bb1\nbb1:\n if rcx == 0 goto bb3 else bb2\nbb2:\n rax = rax + (rcx & 1)\n rcx = rcx >>u 1\n goto bb1\nbb3:\n RET",
    );
    let b = r(
        "bb0:\n t0:8 = rdi[7:0]\n t1:8 = t0:8 - (t0:8 >>u 1 & 0x55)\n t2:8 = (t1:8 & 0x33) + (t1:8 >>u 2 & 0x33)\n rax = zx64(t2:8 + (t2:8 >>u 4) & 15)\n RET",
    );
    proven(&a, &b);
    proven(&b, &a);
    refuted(&a, &b.replace("0x33) +", "0x31) +"));
    // Only the highest bits are lost, and no run may show it: this is about nine bits.
    let nine = a.replace("zx64(rdi[7:0])", "zx64(rdi[8:0])");
    refused_with(&nine, &b, &Options { runs: 0, ..options() });
}

/// `x * (x + 1)` is always even, so the loop is never entered.
#[test]
fn a_loop_that_nothing_enters() {
    let a = r(
        "bb0:\n rcx = 0\n rax = rdi + rsi\n if (rdi[31:0] * (rdi[31:0] + 1) & 1) == 0 goto bb3 else bb1\nbb1:\n if rcx == rsi goto bb3 else bb2\nbb2:\n rax = rax * 5 + rcx\n rcx = rcx + 3\n goto bb1\nbb3:\n RET",
    );
    let b = r("bb0:\n rax = rsi + rdi\n RET");
    proven(&a, &b);
    proven(&b, &a);
    // Now it is entered for one number only.
    let rare = a.replace("(rdi[31:0] * (rdi[31:0] + 1) & 1) == 0", "rdi != 0x1234567890abcdef");
    refused_with(&rare, &b, &Options { runs: 0, ..options() });
    refused(&rare, &b);
}

/// Two loops that are entered for no input that is tried, and alike.
#[test]
fn a_loop_that_no_run_comes_to() {
    let rare = |body: &str| {
        r(&format!(
            "bb0:\n rcx = 0\n rax = rsi\n if rdi == 0x1234567890abcdef goto bb1 else bb3\nbb1:\n if rcx <u rsi goto bb2 else bb3\nbb2:\n{body} rcx = rcx + 1\n goto bb1\nbb3:\n RET"
        ))
    };
    let a = rare(" rax = rax * 5 + rcx\n");
    let o = Options { runs: 0, ..options() };
    let v = common::run(&a, &rare(" rax = rax + (rax << 2) + rcx\n"), &o).verdict;
    assert!(matches!(v, Verdict::Proven { .. }), "{v:?}");
    refused_with(&a, &rare(" rax = rax * 5 + rcx + 1\n"), &o);
}

/// A proof may let a side go on in another copy of the block where it is, and nowhere else.
#[test]
fn a_side_that_goes_on_somewhere_else() {
    let (a, b) = (f(&r(HASH)), f(&at_once(4)));
    let Verdict::Proven { certificate, .. } = proven(&r(HASH), &at_once(4)).verdict else { unreachable!() };
    let proof = &certificate.proof;
    let solver = options().solver;
    let open = |p: &Proof| {
        let made = make([&a, &b], p, 100_000).unwrap();
        made.questions.iter().filter(|q| solver.check(&q.text).unwrap() != Sat::No).count()
    };
    assert_eq!(open(proof), 0);
    let (mut copies, mut others) = (0, 0);
    for (n, cut) in proof.cuts.iter().enumerate() {
        for side in [0, 1] {
            let nodes = &proof.covers[side].nodes;
            for to in 0..nodes.len() + 1 {
                let mut on = cut.start();
                on[side] = to;
                let mut other = proof.clone();
                other.cuts[n].on = Some(on);
                let copy = n > 0 && to > 0 && nodes.get(to).is_some_and(|x| x.block == nodes[cut.at[side]].block);
                assert_eq!(check_shape([&a, &b], &other).is_ok(), copy, "cut {n} goes on at {on:?}");
                *(if copy { &mut copies } else { &mut others }) += 1;
            }
        }
    }
    assert!(copies > 4 && others > 20, "{copies} {others}");
    // The right place, and still four rounds at once where one side has only one left.
    let change = proof.cuts.iter().position(|c| c.on.is_some()).expect("the number of rounds changes");
    let mut other = proof.clone();
    other.cuts[change].on = None;
    assert!(open(&other) > 0);
    // A function begins at its entry, also if there is another copy of the first block.
    let one = f(&r("bb0:\n rax = rdi\n RET"));
    let Verdict::Proven { certificate, .. } = check(&one, &one, &options()).unwrap().verdict else { unreachable!() };
    let mut p = certificate.proof;
    p.covers.iter_mut().for_each(|c| c.nodes.push(c.nodes[0].clone()));
    assert!(check_shape([&one, &one], &p).is_ok());
    p.cuts[0].on = Some([1, 1]);
    assert!(check_shape([&one, &one], &p).is_err());
}
