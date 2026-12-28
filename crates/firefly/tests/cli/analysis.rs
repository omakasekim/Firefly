//! Whole analyses through the command line: without a model, stopped and continued, and changed behind its back.

use std::fs;
use std::time::{Duration, Instant};

use crate::common::{ALL, CPUID, Place, function, json};

#[test]
fn one_command_from_a_binary_to_a_report() {
    let p = Place::new();
    let sample = p.sample(&ALL);
    let before = fs::read(&sample).unwrap();
    let r = p.run(&["run", "sample.elf"]).ends(0);
    assert!(r.out().contains("5  simplified, proven to be the same"), "{}", r.out());
    let dir = p.path("sample.elf.firefly");
    for f in ["MANIFEST.json", "report.html", "report.md", "report.json", "verification.log", "callgraph.dot"] {
        assert!(dir.join(f).is_file(), "{f}");
    }
    let j = json(&dir);
    let f = function(&j, "opaque");
    assert_eq!((&f["level"], &f["source"], &f["after"][0]), (&"proven".into(), &"builtin".into(), &1.into()));
    assert!(f["patterns"].as_array().unwrap().contains(&"opaque-predicate".into()));
    let c = p.run(&["show", "sample.elf.firefly", "mba"]).ends(0).out();
    assert!(c.starts_with("u32 mba(u32 edi, u32 esi)\n{"), "{c}");
    assert!(c.contains("return edi + esi;") || c.contains("return esi + edi;"), "{c}");
    assert_eq!(function(&j, "calls")["calls"][0]["name"], "twice");
    // Everything can be checked again, also against the sample.
    let v = p.run(&["verify", "sample.elf.firefly", "--sample", "sample.elf"]).ends(0).out();
    assert!(v.contains("5 proofs verified, 0 wrong"), "{v}");
    // Nothing is left to do.
    let again = p.run(&["run", "sample.elf"]).ends(0);
    assert_eq!(again.err(), "going on with the analysis in sample.elf.firefly\n");
    assert_eq!(fs::read(&sample).unwrap(), before);
}

#[test]
fn what_is_not_modelled_is_said() {
    let p = Place::new();
    p.sample(&[("odd", CPUID), ("twice", crate::common::TWICE)]);
    p.run(&["run", "sample.elf", "--strict"]).ends(0);
    let j = json(&p.path("sample.elf.firefly"));
    assert_eq!(function(&j, "odd")["status"], "refused");
    assert!(function(&j, "odd")["reason"].as_str().unwrap().contains("cpuid"));
    let log = fs::read_to_string(p.path("sample.elf.firefly/verification.log")).unwrap();
    assert!(log.contains("refused  0x401000 odd"), "{log}");
    // Without --strict the function is there, and the hole in it is an assumption.
    p.run(&["run", "sample.elf", "-o", "other"]).ends(0);
    let j = json(&p.path("other"));
    let all = function(&j, "odd")["assumptions"].to_string();
    assert!(all.contains("not modelled") && all.contains("cpuid"), "{all}");
}

#[test]
fn functions_that_only_lifted_code_calls() {
    let p = Place::new();
    // `push` and `ret` jump to a call of a function that does the same, and that one calls `lea eax, [rdi + 5]; ret`.
    let hidden = |to: u8| format!("68{to:02x}104000 c3cccc e813000000 ffc0c3 {}", "cc".repeat(16));
    p.sample(&[("first", &(hidden(0x08) + &hidden(0x28) + "8d4705c3"))]);
    assert_eq!(p.run(&["functions", "sample.elf"]).ends(0).out().lines().count(), 1);
    p.run(&["run", "sample.elf"]).ends(0);
    let j = json(&p.path("sample.elf.firefly"));
    for (name, calls) in [("first", Some("sub_401020")), ("sub_401020", Some("sub_401040")), ("sub_401040", None)] {
        let f = function(&j, name);
        assert_eq!((&f["level"], f["calls"][0]["name"].as_str()), (&"proven".into(), calls), "{name}");
    }
    p.run(&["verify", "sample.elf.firefly", "--sample", "sample.elf"]).ends(0);
    assert_eq!(p.run(&["run", "sample.elf"]).ends(0).err(), "going on with the analysis in sample.elf.firefly\n");
    // Who asks for one function gets one.
    p.run(&["run", "sample.elf", "-o", "one", "--function", "first"]).ends(0);
    assert_eq!(json(&p.path("one"))["functions"].as_array().unwrap().len(), 1);
}

#[test]
fn a_changed_analysis_does_not_verify() {
    let p = Place::new();
    p.sample(&ALL[..2]);
    p.run(&["run", "sample.elf"]).ends(0);
    let dir = p.path("sample.elf.firefly");
    let file = fs::read_dir(dir.join("functions")).unwrap().next().unwrap().unwrap().path().join("simplified.ffir");
    let good = fs::read(&file).unwrap();
    fs::write(&file, "nonsense").unwrap();
    assert!(
        p.run(&["verify", "sample.elf.firefly"]).ends(1).out().contains("simplified.ffir is missing or was changed")
    );
    fs::write(&file, good).unwrap();
    p.run(&["verify", "sample.elf.firefly"]).ends(0);
    // A solver that gives no answer says nothing against a proof, and nothing for it.
    let v = p.run(&["verify", "sample.elf.firefly", "--solver", "/bin/echo"]).ends(1).out();
    assert!(
        v.contains("OPEN     0x401000") && !v.contains("WRONG") && v.contains("0 proofs verified, 0 wrong, "),
        "{v}"
    );
    assert!(v.contains(" open. --solver-time gives the solver more than 5 s"), "{v}");
    // Somebody who can write the database puts in another function, with the old certificate.
    let db = rusqlite::Connection::open(dir.join("session.db")).unwrap();
    let n = db
        .execute(
            "update rewrites set text = replace(text, ' + 1)', ' + 2)') where current = 1 and function = 0x401000",
            [],
        )
        .unwrap();
    assert_eq!(n, 1);
    let v = p.run(&["verify", "sample.elf.firefly"]).ends(1).out();
    assert!(v.contains("WRONG") && v.contains("another simplified form"), "{v}");
}

/// An analysis from somebody who changes what stands in it, and makes the reports of that.
#[test]
fn an_analysis_that_lies_does_not_verify() {
    let p = Place::new();
    p.sample(&[ALL[3], ALL[4], ("odd", CPUID)]);
    let dir = p.path("sample.elf.firefly");
    let verify = |more: &[&str]| p.run(&[&["verify", "sample.elf.firefly"], more].concat());
    let with = ["--sample", "sample.elf"];
    p.run(&["run", "sample.elf"]).ends(0);
    fs::copy(dir.join("session.db"), p.path("good.db")).unwrap();
    let v = verify(&with).ends(0).out();
    assert!(v.contains("ok       what the analysis says about the sample"), "{v}");
    let one = "function = (select min(function) from rewrites where current = 1)";
    let (is_so, other) = ("size, reason or assumptions are others", "it has other calls or another graph");
    for (change, sample, why) in [
        // What the proof itself shows.
        (format!("update rewrites set assumptions = '[]' where {one}"), false, "does not say what the proof takes for"),
        (format!("update rewrites set certificate = '[]' where {one}"), false, "there is no certificate"),
        (format!("update rewrites set certificate = null where {one}"), false, "the certificate cannot be read"),
        (
            "update rewrites set certificate = replace(certificate, 'max_terms\":', 'max_terms\":9')".into(),
            false,
            "work",
        ),
        ("update questions set text = '(check-sat)'".into(), false, "other questions than the proof"),
        ("update functions set original = replace(original, ' + ', ' - ')".into(), false, "lifts to something else"),
        // What only the sample shows.
        ("update functions set assumptions = '[]' where name = 'odd'".into(), true, is_so),
        ("update functions set name = 'harmless' where name = 'odd'".into(), true, is_so),
        ("update functions set size = 1 where name = 'odd'".into(), true, is_so),
        (
            "update functions set status = 'refused', reason = 'x', original = null where name = 'odd'".into(),
            true,
            is_so,
        ),
        ("update calls set name = 'puts'".into(), true, other),
        ("delete from calls".into(), true, other),
        ("update flows set kind = 'tail'".into(), true, other),
        ("insert into calls values(5, 5, 0x401000, 'puts', 0)".into(), true, "calls of functions that the analysis"),
        (
            "update meta set value = '{\"4198400\":{\"c\":\"puts\"}}' where key = 'places'".into(),
            true,
            "names in the C text",
        ),
        ("delete from meta where key = 'places'".into(), true, "names in the C text"),
        (
            "update meta set value = replace(value, 'ELF', 'PE') where key = 'triage'".into(),
            true,
            "the file as a whole",
        ),
        ("delete from meta where key = 'triage'".into(), true, "the file as a whole"),
    ] {
        fs::copy(p.path("good.db"), dir.join("session.db")).unwrap();
        let db = rusqlite::Connection::open(dir.join("session.db")).unwrap();
        db.pragma_update(None, "foreign_keys", false).unwrap();
        assert!(db.execute(&change, []).unwrap() > 0, "{change}");
        drop(db);
        p.run(&["report", "sample.elf.firefly"]).ends(0);
        // Alone it says only what it can know.
        verify(&[]).ends(i32::from(!sample));
        let v = verify(&with).ends(1).out();
        assert!(v.lines().any(|l| l.starts_with("WRONG") && l.contains(why)), "{change}: {v}");
    }
}

/// Killed again and again, at another moment each time. In the end the result is the same as without.
#[test]
fn killed_and_continued() {
    let p = Place::new();
    p.sample(&ALL);
    p.run(&["run", "sample.elf", "-o", "whole", "--jobs", "2"]).ends(0);
    let mut kills = 0;
    for n in 0..200u64 {
        let mut c = p.command(&["run", "sample.elf", "-o", "pieces", "--jobs", "2"]);
        let mut c = c.stdout(std::process::Stdio::null()).stderr(std::process::Stdio::null()).spawn().unwrap();
        std::thread::sleep(Duration::from_millis(30 + 23 * (n % 40)));
        if c.try_wait().unwrap().is_some() {
            break;
        }
        c.kill().unwrap();
        c.wait().unwrap();
        kills += 1;
    }
    assert!(kills > 0);
    // A piece of work that was killed too often is left out once, and done by the run after that.
    if p.run(&["run", "sample.elf", "-o", "pieces"]).code() == 3 {
        p.run(&["run", "sample.elf", "-o", "pieces"]).ends(0);
    }
    p.run(&["verify", "pieces"]).ends(0);
    let (a, b) = (json(&p.path("whole")), json(&p.path("pieces")));
    for f in ALL {
        let (a, b) = (function(&a, f.0), function(&b, f.0));
        assert_eq!((&a["ir"], &a["level"], &a["assumptions"]), (&b["ir"], &b["level"], &b["assumptions"]));
    }
}

#[test]
fn stopped_by_ctrl_c_and_by_time() {
    let p = Place::new();
    p.sample(&ALL);
    let r = p.run(&["run", "sample.elf", "--total-time", "0.05", "--jobs", "1"]).ends(3);
    assert!(r.err().contains("goes on from here"), "{}", r.err());
    let slow = p.agent("slow.sh", "sleep 30; echo NOTHING");
    let start = Instant::now();
    let c = p
        .command(&["run", "sample.elf", "--simplifier", &slow])
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped())
        .spawn()
        .unwrap();
    std::thread::sleep(Duration::from_secs(6));
    std::process::Command::new("kill").args(["-INT", &c.id().to_string()]).status().unwrap();
    let out = c.wait_with_output().unwrap();
    assert_eq!(out.status.code(), Some(3), "{}", String::from_utf8_lossy(&out.stderr));
    assert!(start.elapsed() < Duration::from_secs(20));
    let s = p.run(&["status", "sample.elf.firefly"]).ends(0).out();
    assert!(s.contains("agent: 0 done, 5 left") || s.contains("agent: 1 done, 4 left"), "{s}");
    // Without the agent there is nothing left to do.
    p.run(&["run", "sample.elf"]).ends(0);
}

#[test]
fn stopped_between_two_kinds_of_work() {
    let p = Place::new();
    // The time is over while this one is lifted. Then no task is open, and yet not everything is done.
    p.sample(&[("long", &("83c705".repeat(5000) + "89f8c3"))]);
    for time in ["0.01", "0.03", "0.09"] {
        let r = p.run(&["run", "sample.elf", "-o", time, "--jobs", "1", "--total-time", time]).ends(3);
        assert!(r.err().contains("goes on from here"), "{}", r.err());
    }
    assert!(p.run(&["run", "sample.elf", "-o", "0.01"]).ends(0).out().contains("1  simplified, proven to be the same"));
}

#[test]
fn errors_say_what_to_do() {
    let p = Place::new();
    p.sample(&ALL[..1]);
    p.write("text.txt", b"no program");
    let says = |args: &[&str], what: &str| {
        let r = p.run(args).ends(2);
        assert!(r.err().contains(what) && r.err().lines().count() <= 2, "{args:?}: {}", r.err());
    };
    says(&["run", "missing"], "No such file");
    says(&["run", "text.txt"], "--raw");
    says(&["run", "."], "not a file");
    says(&["run", "sample.elf", "--solver", "/nonexistent/z3"], "brew install z3");
    says(&["run", "sample.elf", "-f", "nobody"], "`firefly functions FILE` lists them");
    says(&["run", "sample.elf", "--agent", "sh 'a"], "quote");
    says(&["show", "missing"], "firefly run FILE");
    says(&["run", "sample.elf", "--time=-1"], "--time");
    assert!(!p.path("sample.elf.firefly").exists(), "an error before the work leaves nothing behind");
    // The folder of another sample is not mixed up with this one.
    p.run(&["run", "sample.elf", "-o", "a"]).ends(0);
    fs::write(p.path("other.elf"), crate::common::elf(&ALL[1..2])).unwrap();
    says(&["run", "other.elf", "-o", "a"], "belongs to another sample");
}

#[test]
fn single_steps() {
    let p = Place::new();
    p.sample(&ALL);
    let list = p.run(&["functions", "sample.elf"]).ends(0).out();
    assert!(list.contains("0x401000") && list.contains("opaque"), "{list}");
    assert!(p.run(&["cfg", "sample.elf", "opaque"]).ends(0).out().contains("imul"));
    let ir = p.run(&["lift", "sample.elf", "twice"]).ends(0).out();
    let a = p.write("a.ffir", ir.as_bytes());
    let simple = p.run(&["simplify", "a.ffir", "--form", "ir"]).ends(0).out();
    p.write("b.ffir", simple.as_bytes());
    let r = p.run(&["prove", "a.ffir", "b.ffir", "--certificate", "cert"]).ends(0).out();
    assert!(r.starts_with("proven\n") && r.contains("assumption: "), "{r}");
    assert!(p.path("cert/certificate.json").is_file());
    // Other words for the same thing do not help a wrong function.
    p.write("c.ffir", simple.replace("<< 1", "<< 2").as_bytes());
    assert_ne!(fs::read(p.path("c.ffir")).unwrap(), fs::read(p.path("b.ffir")).unwrap(), "{simple}");
    let r = p.run(&["prove", "a.ffir", "c.ffir"]).ends(1).out();
    assert!(r.starts_with("refuted\n") && r.contains("on this input"), "{r}");
    let e = p.run(&["emulate", "sample.elf", "twice", "--set", "rdi=21"]).ends(0).out();
    assert!(e.contains("\"rax\": \"0x2a\"") && e.contains("returned"), "{e}");
    assert!(p.run(&["doctor"]).ends(0).out().contains("ok       solver"));
    assert!(a.is_file());
}
