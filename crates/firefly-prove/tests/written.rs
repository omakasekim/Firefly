//! Candidates that a language model wrote when it was asked for some that are hard to decide: for each of six functions
//! six that are right and eight that are wrong, each with the reason. The gate must not prove a wrong one, unless the
//! result names the assumption under which it is right, and must not refute a right one. It should prove a right one,
//! but many of these are other algorithms: those that it cannot prove are listed.

mod common;

use common::options;
use common::oracle::{Granted, difference, longer, more, unnamed};
use common::random::Rng;
use firefly_ir::{Function, Loc, text};
use firefly_prove::{Assumption, Options, Verdict, check};

/// What the model says of a candidate, and the candidate.
type Answer = (&'static str, Function);

fn read(data: &'static str) -> (Function, Vec<Answer>) {
    let mut parts = data.split("\n=== ");
    let f = text::parse(parts.next().unwrap()).unwrap();
    let answer = |p: &'static str| {
        let (says, body) = p.split_once('\n').unwrap();
        (says, Function { name: f.name.clone(), addr: f.addr, ..text::parse(body).unwrap() })
    };
    let answers = parts.map(answer).collect();
    (f, answers)
}

/// The number of a wrong candidate, and the assumption under which it is right.
type Under = (usize, fn(&Assumption) -> bool);

/// `open` has the numbers of the right ones that no proof is found for.
fn decide(data: &'static str, open: &[usize], under: &[Under]) {
    let (f, answers) = read(data);
    assert_eq!(answers.len(), 14);
    let mut rng = Rng(41);
    for (n, (says, g)) in answers.iter().enumerate() {
        let right = says.starts_with("RIGHT");
        let proof = right && !open.contains(&n) || under.iter().any(|u| u.0 == n);
        let o = Options { total_ms: if proof { 120_000 } else { 3_000 }, ..options() };
        let verdict = check(&f, g, &o).unwrap().verdict;
        match &verdict {
            Verdict::Proven { assumptions, certificate } => {
                certificate.verify(&o.solver).unwrap();
                let named = || under.iter().any(|u| u.0 == n && assumptions.iter().any(u.1));
                assert!(right || named(), "{n} {says}: {assumptions:?}");
                assert_eq!(difference(&f, g, &[], &[Loc::Reg(2), Loc::Xmm(0)], &mut rng, 2000), None, "{n} {says}");
                let nodes = certificate.proof.covers.each_ref().map(|c| c.nodes.len());
                assert_eq!(longer([&f, g], nodes, &[], &mut rng, 500, Granted::default()), None, "{n} {says}");
                if !assumptions.iter().any(|a| matches!(a, Assumption::MoreAccesses(_))) {
                    assert_eq!(more(&f, g, &mut rng, 500), None, "{n} {says}");
                }
                assert_eq!(unnamed(&f, g, &[], &mut rng, 500, assumptions), None, "{n} {says}: {assumptions:?}");
            }
            Verdict::Refuted(c) => {
                assert!(!right, "{n} {says}: {c:?}");
                assert_eq!(c.replay(&f, g, &o).as_ref(), Some(&c.difference));
            }
            v => assert!(!proof, "{n} {says}: {v:?}"),
        }
    }
}

#[test]
fn the_length_of_a_string() {
    // It counts in the frame. That the string is not there is taken for granted, and said.
    let frame: Under = (9, |a| matches!(a, Assumption::PrivateFrame));
    decide(include_str!("data/written/length.txt"), &[], &[frame]);
}

#[test]
fn two_bytes_at_a_time() {
    decide(include_str!("data/written/decode.txt"), &[0, 1, 2, 3, 4], &[]);
}

#[test]
fn a_divisor() {
    // One subtracts, one shifts, and one divides by hand.
    decide(include_str!("data/written/gcd.txt"), &[0, 1, 3, 4, 5], &[]);
}

#[test]
fn a_search() {
    decide(include_str!("data/written/find.txt"), &[1, 2, 3, 4, 5], &[]);
}

#[test]
fn locals_and_calls() {
    decide(include_str!("data/written/frame.txt"), &[0, 2, 5], &[]);
}

#[test]
fn bits_of_two_words() {
    decide(include_str!("data/written/mix.txt"), &[0, 1, 5], &[]);
}
