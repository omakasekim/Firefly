//! The samples in corpus/: what was obfuscated there comes out as simple as what never was.

use std::path::PathBuf;

use crate::common::{Place, function, json};

fn sample(name: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../corpus/bin").join(name)
}

#[test]
fn obfuscations_are_removed_and_proven() {
    let p = Place::new();
    for (file, names) in [
        ("mba.elf", ["clamp", "mix"]),
        ("opaque.elf", ["clamp", "classify"]),
        ("junk.elf", ["clamp", "classify"]),
        ("flatten.elf", ["clamp", "gcd"]),
    ] {
        let path = sample(file);
        let mut args = vec!["run", path.to_str().unwrap(), "-o", file];
        names.iter().for_each(|n| args.extend(["-f", n]));
        p.run(&args).ends(0);
        let j = json(&p.path(file));
        for n in names {
            let f = function(&j, n);
            assert_eq!(f["level"], "proven", "{file} {n}: {f:#}");
            let size = |k: &str| f[k][1].as_u64().unwrap();
            assert!(size("after") * 4 < size("before") * 3, "{file} {n}: {} to {}", f["before"], f["after"]);
        }
        p.run(&["verify", file, "--sample", path.to_str().unwrap()]).ends(0);
    }
}

#[test]
fn a_suspicious_file_is_described() {
    let p = Place::new();
    let path = sample("suspect.exe");
    let path = path.to_str().unwrap();
    let text = p.run(&["triage", path]).ends(0).out();
    for want in ["PE executable for x86-64", "hxxp://update[.]example[.]com", "AES", "VirtualAlloc", "xor 0x5a"] {
        assert!(text.contains(want), "{want}: {text}");
    }
    let t: serde_json::Value = serde_json::from_str(&p.run(&["triage", path, "--json"]).ends(0).out()).unwrap();
    assert!(t["findings"][0]["weight"].as_u64().unwrap() >= t["findings"][1]["weight"].as_u64().unwrap());

    // The report has it too, made harmless, and beside the functions what is in them.
    p.run(&["run", path, "-o", "s", "--limit", "9", "--time", "1"]).ends(0);
    let j = json(&p.path("s"));
    assert_eq!(j["triage"]["hashes"]["sha256"], j["sample"]["sha256"]);
    let facts: String = j["functions"].as_array().unwrap().iter().map(|f| f["facts"].to_string()).collect();
    assert!(facts.contains("it uses the string"), "{facts}");
    for f in ["report.html", "report.md"] {
        let r = std::fs::read_to_string(p.path("s").join(f)).unwrap();
        assert!(r.contains("What stands out"), "{f}: {r}");
        assert!(r.contains("198[.]51") || r.contains("198\\[.\\]51"), "{f}: {r}");
        assert!(!r.contains("href=\"http"), "{f}");
    }
}

#[test]
fn rules_need_a_build_that_has_them() {
    let p = Place::new();
    p.write("r.yar", b"rule pipe { strings: $a = \"firefly-sample\" wide condition: $a }");
    let path = sample("suspect.exe");
    let r = p.run(&["triage", path.to_str().unwrap(), "--rules", "r.yar"]);
    if cfg!(feature = "yara") {
        assert!(r.ends(0).out().contains("pipe"));
    } else {
        assert!(r.ends(2).err().contains("--features yara"));
    }
}

#[test]
fn another_tool_is_asked() {
    let p = Place::new();
    let table = sample("table.elf");
    let r = p.run(&["compare", table.to_str().unwrap(), "classify"]);
    if r.err().contains("is installed") {
        println!("not checked: none of Rizin, radare2 and Ghidra is installed");
        return;
    }
    let out = r.out();
    assert!(out.starts_with("firefly: ") && [0, 1].contains(&r.code()), "{out} {}", r.err());
    assert_eq!(out.ends_with("no difference\n"), r.code() == 0, "{out}");
}
