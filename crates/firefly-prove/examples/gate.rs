//! `gate ORIGINAL CANDIDATE [MILLISECONDS [IMAGE..]]`: compares two functions in the text form. Read-only data that they
//! name is taken from the images.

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
        let (a, b) = (read(a)?, read(b)?);
        for path in rest.iter().skip(1) {
            let bytes = std::fs::read(path).map_err(|e| format!("{path}: {e}"))?;
            let image = firefly_lift::Image::parse(&bytes).map_err(|e| format!("{path}: {e}"))?;
            for addr in firefly_prove::concrete::bases([&a, &b]) {
                let size = [512, 256, 128, 64, 32, 16].into_iter().find_map(|n| image.constant(addr, n));
                if let Some(bytes) = size
                    && !o.constants.iter().any(|c| c.holds(addr))
                {
                    o.constants.push(firefly_prove::Constant { addr, bytes });
                }
            }
        }
        if std::env::var_os("GATE_RAX_ONLY").is_some() {
            o.outputs.clear();
        }
        let r = check(&a, &b, &o).map_err(|e| e.to_string())?;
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
                Verdict::Bounded { limit, why, assumptions } => {
                    println!("only if {limit}; {why}");
                    assumptions.iter().for_each(|a| println!("assumed: {a}"));
                }
                Verdict::Unknown { why } => println!("{why}"),
            }
            ExitCode::from(u8::from(!v.proven()))
        }
    }
}
