//! Prints what the triage says about files, with the time it took: `triage FILE... [--rules RULES]`.

use firefly_lift::Image;
use firefly_triage::{Options, analyse};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mut options = Options::default();
    let mut files = Vec::new();
    let mut args = std::env::args().skip(1);
    while let Some(a) = args.next() {
        if a == "--rules" {
            let path = args.next().ok_or("--rules needs a file")?;
            options.rules.push((path.clone(), std::fs::read_to_string(path)?));
        } else {
            files.push(a);
        }
    }
    for path in files {
        let bytes = std::fs::read(&path)?;
        let start = std::time::Instant::now();
        let t = analyse(&bytes, Image::parse(&bytes).ok().as_ref(), &options);
        println!("{path}: {} {} {}, {:.2?}", t.file.format, t.file.arch, t.file.kind, start.elapsed());
        println!("  sha256 {}", t.hashes.sha256);
        for f in &t.facts {
            println!("  {}: {}", f.name, f.value);
        }
        for f in &t.findings {
            println!("  {:3} {}: {}", f.weight, f.title, f.detail);
        }
        for i in t.iocs.iter().filter(|i| !i.common).take(40) {
            println!("      {:?} {} ({:?})", i.kind, i.defanged, i.encoding);
        }
        for n in &t.notes {
            println!("  note: {n}");
        }
        for e in t.yara.iter().flat_map(|y| &y.errors) {
            println!("  rules: {e}");
        }
    }
    Ok(())
}
