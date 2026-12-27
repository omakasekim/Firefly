//! Compares Firefly's graphs with those of another tool: `compare TOOL FILE [HOW MANY FUNCTIONS]`.

use firefly_backends::{Options, Tool, cfg, differences};
use firefly_lift::{Image, Limits};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let args: Vec<String> = std::env::args().collect();
    let [_, tool, path, rest @ ..] = args.as_slice() else {
        return Err("give a tool (rizin, radare2, ghidra) and a file".into());
    };
    let tool: Tool = tool.parse()?;
    let most = rest.first().map_or(Ok(20), |n| n.parse())?;
    let image = Image::parse(&std::fs::read(path)?)?;
    let (mut same, mut differ, mut failed) = (0, 0, 0);
    for f in firefly_lift::functions(&image).iter().filter(|f| !f.stub).take(most) {
        let ours = firefly_lift::cfg(&image, f.addr, &Limits::default());
        let (ours, theirs) = match (ours, cfg(tool, &image, f.addr, &Options::default())) {
            (Ok(a), Ok(b)) => (a, b),
            (a, b) => {
                failed += 1;
                println!(
                    "{:#x} {}: {}",
                    f.addr,
                    f.name,
                    a.err().map(|e| e.to_string()).or(b.err()).unwrap_or_default()
                );
                continue;
            }
        };
        let d = differences(&ours, &theirs);
        if d.is_empty() {
            same += 1;
            continue;
        }
        differ += 1;
        println!("{:#x} {}: {} differences", f.addr, f.name, d.len());
        for d in d.iter().take(5) {
            println!("    {:#x} {:?}: `{}` against `{}`", d.addr, d.kind, d.ours, d.theirs);
        }
    }
    println!("{path} with {tool}: {same} the same, {differ} differ, {failed} without a graph");
    Ok(())
}
