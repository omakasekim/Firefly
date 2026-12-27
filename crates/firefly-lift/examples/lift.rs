//! Lifts functions of a file and prints them: `lift FILE [ADDRESS or NAME | all | cfg ADDRESS]`.

use firefly_lift::{Image, Limits, cfg, functions, lift};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let [file, rest @ ..] = &args[..] else { return Err("usage: lift FILE [ADDRESS | NAME | all]".into()) };
    let image = Image::parse(&std::fs::read(file)?)?;
    let found = functions(&image);
    let find = |w: &str| {
        let hex = w.strip_prefix("0x").and_then(|h| u64::from_str_radix(h, 16).ok());
        hex.or_else(|| found.iter().find(|f| f.name == w).map(|f| f.addr)).ok_or(format!("no function {w}"))
    };
    match rest {
        [] => {
            for f in &found {
                println!("{:#x} {} {:?}", f.addr, f.name, f.how);
            }
        }
        [w] if w == "all" => {
            let mut ok = 0;
            for f in &found {
                match lift(&image, f.addr, &Limits::default()) {
                    Ok(_) => ok += 1,
                    Err(e) => println!("{}: {e}", f.name),
                }
            }
            println!("{ok} of {} lifted", found.len());
        }
        [w] => {
            let l = lift(&image, find(w)?, &Limits::default())?;
            println!("{}", l.function);
            for a in l.assumptions {
                println!("# {a}");
            }
        }
        [_, w, ..] => {
            for b in cfg(&image, find(w)?, &Limits::default())?.blocks {
                println!("{:#x}:", b.addr);
                for l in b.lines {
                    println!("  {:#x} {:20} {}", l.addr, l.bytes, l.text);
                }
                println!("  -> {:x?}", b.next);
            }
        }
    }
    Ok(())
}
