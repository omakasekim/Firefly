//! `gate ORIGINAL CANDIDATE [MILLISECONDS]`: compares two functions in the text form.

use std::process::ExitCode;

use firefly_ir::text;
use firefly_prove::{Options, Verdict, check};

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().collect();
    let run = || -> Result<Verdict, String> {
        let [_, a, b, rest @ ..] = args.as_slice() else {
            return Err("two files with one function each are needed".into());
        };
        let read = |p: &str| {
            let t = std::fs::read_to_string(p).map_err(|e| format!("{p}: {e}"))?;
            text::parse(&t).map_err(|e| format!("{p}: {e}"))
        };
        let mut o = Options::default();
        if let Some(ms) = rest.first() {
            o.total_ms = ms.parse().map_err(|e| format!("{ms}: {e}"))?;
        }
        let r = check(&read(a)?, &read(b)?, &o).map_err(|e| e.to_string())?;
        eprintln!("{:?}, {} questions, {} ms", r.tested, r.questions, r.ms);
        Ok(r.verdict)
    };
    match run() {
        Err(e) => {
            eprintln!("{e}");
            ExitCode::from(2)
        }
        Ok(v) => {
            println!("{}", v.word());
            match &v {
                Verdict::Proven { assumptions, certificate } => {
                    assumptions.iter().for_each(|a| println!("assumed: {a}"));
                    for c in &certificate.proof.cuts {
                        println!("at nodes {} and {}:", c.at[0], c.at[1]);
                        for d in &c.relation.defs {
                            if let Some(v) = &d.is {
                                println!("  {:?} {} = {v}", d.side, d.item);
                            }
                        }
                        c.relation.facts.iter().for_each(|f| println!("  {f}"));
                    }
                }
                Verdict::Refuted(c) => println!("{}", c.difference),
                Verdict::Bounded { limit, why } => println!("{limit}; {why}"),
                Verdict::Unknown { why } => println!("{why}"),
            }
            ExitCode::from(u8::from(!v.proven()))
        }
    }
}
