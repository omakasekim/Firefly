//! The tools that are installed, on our own samples. One that is missing is named and left out, unless
//! `FIREFLY_BACKENDS=all` asks for every one.

use firefly_backends::{Options, Tool, available, cfg, differences, functions, missing};
use firefly_ir::Abi;
use firefly_lift::{Image, Limits};

fn sample(name: &str) -> Image {
    let path = format!("{}/../../corpus/bin/{name}", env!("CARGO_MANIFEST_DIR"));
    Image::parse(&std::fs::read(path).unwrap()).unwrap()
}

fn tools() -> Vec<Tool> {
    let mut out = Vec::new();
    for b in available() {
        match (&b.version, &b.help) {
            (Some(v), None) => {
                println!("{} {v}", b.tool);
                out.push(b.tool);
            }
            (_, help) => {
                assert_ne!(std::env::var("FIREFLY_BACKENDS").as_deref(), Ok("all"), "{help:?}");
                assert!(help.as_ref().is_some_and(|h| h.contains("missing")), "{help:?}");
                println!("not checked: {} is not installed", b.tool);
            }
        }
    }
    out
}

/// On plain code everybody sees the same.
#[test]
fn plain_functions_agree() {
    for tool in tools() {
        for file in ["plain-O2.elf", "plain-O1.exe", "plain-O2.macho"] {
            let img = sample(file);
            let all = firefly_lift::functions(&img);
            // The PE file has no names. Ghidra takes ten seconds for each question.
            let named = |f: &&firefly_lift::Found| {
                let n = f.name.trim_start_matches('_');
                !f.stub && (file.ends_with("exe") || ["crc", "decode", "gcd", "sort", "tea"].contains(&n))
            };
            let all: Vec<_> = all.iter().filter(named).take(if tool == Tool::Ghidra { 1 } else { 8 }).collect();
            assert!(!all.is_empty());
            for f in all {
                let theirs = cfg(tool, &img, f.addr, &Options::default()).unwrap();
                let ours = firefly_lift::cfg(&img, f.addr, &Limits::default()).unwrap();
                let same = differences(&ours, &theirs);
                assert_eq!(same, [], "{tool} {file} {} {}", f.name, theirs.name);
            }
        }
    }
}

#[test]
fn lists_of_functions() {
    for tool in tools() {
        for file in ["plain-O2.elf", "plain-O2.exe"] {
            let img = sample(file);
            let theirs = functions(tool, &img, &Options::default()).unwrap();
            let ours = firefly_lift::functions(&img);
            let (only_ours, _) = missing(&ours, &theirs);
            let named = |a: &u64| ours.iter().any(|f| f.addr == *a && !f.stub);
            let gone: Vec<_> = only_ours.into_iter().filter(named).collect();
            assert!(gone.is_empty(), "{tool} {file}: {gone:x?}");
        }
    }
}

/// `push target; ret` is a jump for us; whatever a tool makes of it, the difference is shown and nothing fails.
#[test]
fn obfuscated_code_differs() {
    for tool in tools() {
        let img = sample("pushret.elf");
        let f = firefly_lift::functions(&img).into_iter().find(|f| f.name == "sort").unwrap();
        let ours = firefly_lift::cfg(&img, f.addr, &Limits::default()).unwrap();
        let theirs = cfg(tool, &img, f.addr, &Options::default()).unwrap();
        println!("{tool}: {} differences", differences(&ours, &theirs).len());
        assert!(!differences(&ours, &theirs).is_empty(), "{tool} sees through it, so this test has to change");
    }
}

#[test]
fn raw_code() {
    // test edi, edi; je +2; inc edi; mov eax, edi; ret
    let img = Image::raw(&[0x85, 0xff, 0x74, 0x02, 0xff, 0xc7, 0x89, 0xf8, 0xc3], 0x40_0000, Abi::SysV).unwrap();
    let ours = firefly_lift::cfg(&img, 0x40_0000, &Limits::default()).unwrap();
    for tool in tools() {
        let theirs = cfg(tool, &img, 0x40_0000, &Options::default()).unwrap();
        assert_eq!(differences(&ours, &theirs), [], "{tool}");
        assert_eq!(theirs.blocks.len(), 3, "{tool}");
        assert!(cfg(tool, &img, 0x10, &Options::default()).unwrap_err().contains("not in the code"));
    }
}

#[test]
fn time_is_limited() {
    let o = Options { timeout: std::time::Duration::from_millis(5), ..Options::default() };
    for tool in tools() {
        let e = functions(tool, &sample("plain-O2.elf"), &o).unwrap_err();
        assert!(e.contains("was ended after"), "{e}");
    }
}
