use firefly_lift::*;
use std::time::Instant;
fn main() {
    let a: Vec<String> = std::env::args().skip(1).collect();
    let image = Image::parse(&std::fs::read(&a[0]).unwrap()).unwrap();
    let show = a.get(1).filter(|x| *x != "all");
    let (mut lifted, mut proven, mut n) = (0, 0, 0);
    for f in functions(&image) {
        if show.is_some_and(|s| *s != f.name) {
            continue;
        }
        n += 1;
        let l = match lift(&image, f.addr, &Limits::default()) {
            Ok(l) => l,
            Err(e) => {
                println!("{:30} refused {e}", f.name);
                continue;
            }
        };
        lifted += 1;
        if show.is_some() {
            println!("{}", l.function);
        }
        let mut z = firefly::oracle::Z3::new(firefly_prove::Solver { timeout_ms: 2000, ..Default::default() }, 20000);
        let t = Instant::now();
        let o =
            firefly_simplify::Options { keep_stack_arguments: std::env::var("DROP").is_err(), ..Default::default() };
        let Some(o) = firefly_simplify::simplify(&l.function, &o, &mut z) else {
            println!("{:30} nothing", f.name);
            continue;
        };
        let ms = t.elapsed().as_millis();
        if show.is_some() {
            println!("{}", o.function);
        }
        let p = firefly_prove::Options {
            stack_args: if std::env::var("DROP").is_err() {
                firefly_prove::StackArgs::Compare
            } else {
                firefly_prove::StackArgs::AssumeNone
            },
            total_ms: 30000,
            ..Default::default()
        };
        let (x, y) = (firefly_simplify::size(&l.function), firefly_simplify::size(&o.function));
        match firefly_prove::check(&l.function, &o.function, &p) {
            Ok(r) => {
                proven += usize::from(r.verdict.proven());
                let v = match &r.verdict {
                    firefly_prove::Verdict::Proven { .. } => "".into(),
                    v => format!("{v:?}").chars().take(300).collect::<String>(),
                };
                println!(
                    "{:30} {:8} {}/{} -> {}/{} simp {ms} ms, gate {} ms {:?} {v}",
                    f.name,
                    r.verdict.word(),
                    x.blocks,
                    x.nodes,
                    y.blocks,
                    y.nodes,
                    r.ms,
                    o.patterns
                );
            }
            Err(e) => println!("{:30} {e}", f.name),
        }
    }
    println!("{proven} proven, {lifted} lifted of {n}");
}
