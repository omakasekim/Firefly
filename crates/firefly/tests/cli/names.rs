//! Names of functions: those with which a file wants to be in the way, and those by which somebody says which one is meant.

use crate::common::{HOSTILE, Place, TWICE, compile, exe, json};
use crate::mcp::Client;

fn hex(code: &[u8]) -> String {
    code.iter().map(|b| format!("{b:02x}")).collect()
}

/// Functions with these names. Each calls the one before it, and leaves the address of a text that has its name in rdx.
fn hostile(names: &[&str]) -> Vec<(String, String)> {
    let n = names.len() as i32;
    let (mut all, mut texts) = (vec![], vec![]);
    for (i, name) in (0..).zip(names) {
        let (call, text) = (32 * ((i + n - 1) % n - i) - 12, 32 * n + 64 * i - 32 * i - 21);
        // push rbx; mov ebx, edi; lea edi, [rdi + 2 * rsi + i + 1]; call; add eax, ebx; lea rdx, [rip + text]; pop rbx; ret
        let code = [
            &[0x53, 0x89, 0xfb, 0x8d, 0x7c, 0x77, i as u8 + 1, 0xe8][..],
            &call.to_le_bytes(),
            &[0x01, 0xd8, 0x48, 0x8d, 0x15],
            &text.to_le_bytes(),
            &[0x5b, 0xc3],
        ];
        all.push((name.to_string(), hex(&code.concat())));
        let ascii: String = name.chars().filter(|c| matches!(c, ' '..='~')).collect();
        let mut text = format!("a text */ of /* {ascii} */ {ascii}").into_bytes();
        text.truncate(63);
        text.resize(64, 0);
        texts.extend(text);
    }
    all.push(("texts".into(), hex(&texts)));
    all
}

/// What a function calls itself, and what it calls the one that it calls.
fn own_and_called(text: &str) -> (String, String) {
    let call = text.lines().find_map(|l| l.strip_prefix("    eax = ")).unwrap_or_else(|| panic!("no call:\n{text}"));
    let head = text.split('(').next().unwrap();
    (head.rsplit(' ').next().unwrap().into(), call.split('(').next().unwrap().into())
}

#[test]
fn a_file_that_wants_to_be_in_the_way() {
    let p = Place::new();
    let names: Vec<&str> = HOSTILE.iter().copied().chain(["twice", "twice", "check"]).collect();
    let stay = ["a_b", "foo_cold", "memcpy", "main", "check"];
    let functions = hostile(&names);
    let functions: Vec<(&str, &str)> = functions.iter().map(|(n, c)| (&**n, &**c)).collect();
    p.sample(&functions);
    p.run(&["run", "sample.elf", "-o", "out", "--time", "20"]).ends(0);
    let r = json(&p.path("out"));
    let all = r["functions"].as_array().unwrap();
    let of = |n: usize| {
        let addr = format!("{:#x}", 0x401000 + 32 * n);
        all.iter().find(|f| f["addr"] == *addr).and_then(|f| f["pseudo_c"].as_str()).unwrap().to_string()
    };
    let texts: Vec<String> = (0..names.len()).map(of).collect();
    compile(&texts, &[]);
    let mut c = Client::new(&p, &["--allow", "."]);
    for (n, text) in texts.iter().enumerate() {
        // Those who call a function call it what it calls itself, and the comment with the text ends where it should.
        let (own, called) = own_and_called(text);
        assert_eq!(called, own_and_called(&texts[(n + names.len() - 1) % names.len()]).0, "{text}");
        let remark = text.lines().find(|l| l.contains("/* left in rdx: ")).unwrap_or_else(|| panic!("{text}"));
        assert!(remark.ends_with("\") */") && remark.matches("*/").count() == 1, "{text}");
        assert_eq!(own.ends_with(&format!("_{:x}", 0x401000 + 32 * n)), !stay.contains(&names[n]), "{text}");
        // It is the same wherever it is shown.
        let addr = format!("{:#x}", 0x401000 + 32 * n);
        assert_eq!(p.run(&["show", "out", &addr]).ends(0).out(), *text);
        let lifted = c.good("get_pseudo_code", serde_json::json!({"path": "sample.elf", "function": addr}));
        assert_eq!(own_and_called(lifted["code"].as_str().unwrap()), (own, called));
    }
    let markdown = std::fs::read_to_string(p.path("out/report.md")).unwrap();
    let blocks: Vec<String> =
        markdown.split("```c\n").skip(1).map(|b| b.split("```").next().unwrap().to_string()).collect();
    assert!(texts.iter().all(|t| blocks.contains(&t.replace('`', "'"))));
    c.end();
}

#[test]
fn imports_that_want_to_be_in_the_way() {
    let imports = [
        ("a.dll", "int", "int_140002000"),
        ("a.dll", "Evil(); return 1; }  /*", "Evil_return_1_140002010"),
        ("a.dll", "#7", "ordinal_7_140002020"),
        // Two functions of two libraries.
        ("a.dll", "init", "init_140002030"),
        ("b.dll", "init", "init_140002040"),
        ("a.dll", "edi", "edi_140002050"),
        ("a.dll", "Sleep@4", "Sleep_4_140002060"),
        ("KERNEL32.dll", "GetLastError", "GetLastError"),
    ];
    // sub rsp, 28h; call [rip + ...] for each; add rsp, 28h; ret
    let mut code = vec![0x48, 0x83, 0xec, 0x28];
    for n in 0..imports.len() {
        let next = 0x1000 + code.len() as u32 + 6;
        code.extend([0xff, 0x15]);
        code.extend((0x2000 + 16 * n as u32 - next).to_le_bytes());
    }
    code.extend([0x48, 0x83, 0xc4, 0x28, 0xc3]);
    let p = Place::new();
    p.write("imports.exe", &exe(&code, &imports.map(|i| (i.0, i.1))));
    p.run(&["run", "imports.exe", "-o", "out", "--time", "20"]).ends(0);
    let text = p.run(&["show", "out", "0x140001000"]).ends(0).out();
    let mut rest = &*text;
    for (_, _, name) in imports {
        rest = rest
            .split_once(&format!(" {name}("))
            .unwrap_or_else(|| panic!("no call of {name} in its place:\n{text}"))
            .1;
    }
    compile(&[text], &imports.map(|i| i.2.to_string()));
}

#[test]
fn a_name_goes_before_an_address() {
    let p = Place::new();
    let all = ["401010", "_add", "add", "_only", "same", "same", "4010aa"].map(|n| (n, TWICE));
    p.sample(&all);
    p.run(&["run", "sample.elf", "-o", "out", "--time", "20"]).ends(0);
    for before in [&["show", "out", "--form", "ir"][..], &["lift", "sample.elf"]] {
        let run = |what: &str| p.run(&[before, &[what]].concat());
        for (what, at) in [
            // The name of one function and the address of another one.
            ("401010", 0x401000),
            ("0x401010", 0x401010),
            ("401020", 0x401020),
            // With and without what some systems put in front.
            ("_add", 0x401010),
            ("add", 0x401020),
            ("only", 0x401030),
        ] {
            let text = run(what).ends(0).out();
            assert!(text.contains(&format!(" @ {at:#x} ")), "{what}: {text}");
        }
        let two = run("same").ends(2).err();
        assert!(two.contains("2 functions have the name `same`") && two.contains("0x401040, 0x401050"), "{two}");
        run("nobody").ends(2);
    }
    // The same in a run and for an agent.
    let two = p.run(&["run", "sample.elf", "-o", "one", "--function", "same"]).ends(2).err();
    assert!(two.contains("0x401040, 0x401050"), "{two}");
    let mut c = Client::new(&p, &["--allow", "."]);
    let code = |what: &str| serde_json::json!({"path": "sample.elf", "function": what});
    assert!(c.bad("get_pseudo_code", code("same")).contains("0x401040, 0x401050"));
    assert!(c.good("get_pseudo_code", code("401010"))["code"].as_str().unwrap().contains(" _401010_401000("));
    c.end();
}

#[test]
fn names_as_the_tools_of_a_mac_show_them() {
    let p = Place::new();
    for name in ["plain-O0.macho", "plain-O0.elf"] {
        let from = format!("{}/../../corpus/bin/{name}", env!("CARGO_MANIFEST_DIR"));
        std::fs::copy(from, p.path(name)).unwrap();
    }
    let run = |file: &str| p.run(&["run", file, "-f", "_mix", "-o", "out", "--time", "20"]);
    run("plain-O0.elf").ends(2);
    run("plain-O0.macho").ends(0);
    for before in [&["show", "out"][..], &["prompt", "out"], &["lift", "plain-O0.macho"]] {
        let of = |what: &str| p.run(&[before, &[what]].concat()).ends(0).out();
        assert_eq!(of("_mix"), of("mix"));
    }
    let mut c = Client::new(&p, &["--allow", "."]);
    let code = c.good("get_pseudo_code", serde_json::json!({"path": "plain-O0.macho", "function": "_mix"}));
    assert!(code["code"].as_str().unwrap().contains(" mix("), "{code}");
    c.end();
}
