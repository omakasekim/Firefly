//! The MCP server from the side of a client: good calls, bad calls, and ways out of the allowed folder.

use std::io::{BufRead, BufReader, Write};
use std::process::{Child, ChildStdin, ChildStdout, Stdio};
use std::time::{Duration, Instant};

use crate::common::{ALL, Place};
use serde_json::{Value, json};

pub struct Client {
    child: Child,
    to: Option<ChildStdin>,
    from: BufReader<ChildStdout>,
    id: u64,
}

impl Client {
    pub fn new(p: &Place, args: &[&str]) -> Client {
        let mut all = vec!["mcp"];
        all.extend(args);
        let mut child =
            p.command(&all).stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(Stdio::inherit()).spawn().unwrap();
        let (to, from) = (child.stdin.take(), BufReader::new(child.stdout.take().unwrap()));
        let mut c = Client { child, to, from, id: 0 };
        let r = c.ask(
            "initialize",
            json!({"protocolVersion": "2025-06-18", "capabilities": {}, "clientInfo": {"name": "t", "version": "1"}}),
        );
        assert_eq!((&r["protocolVersion"], &r["serverInfo"]["name"]), (&json!("2025-06-18"), &json!("firefly")));
        c.send(&json!({"jsonrpc": "2.0", "method": "notifications/initialized"}));
        c
    }

    fn line(&mut self, l: &[u8]) {
        let to = self.to.as_mut().unwrap();
        to.write_all(l).and_then(|()| to.write_all(b"\n")).and_then(|()| to.flush()).unwrap();
    }

    fn send(&mut self, v: &Value) {
        self.line(v.to_string().as_bytes());
    }

    fn read(&mut self) -> Value {
        let mut l = String::new();
        self.from.read_line(&mut l).unwrap();
        serde_json::from_str(&l).unwrap_or_else(|e| panic!("{e}: {l:?}"))
    }

    fn whole(&mut self, method: &str, params: Value) -> Value {
        self.id += 1;
        self.send(&json!({"jsonrpc": "2.0", "id": self.id, "method": method, "params": params}));
        let r = self.read();
        assert_eq!(r["id"], self.id);
        r
    }

    fn ask(&mut self, method: &str, params: Value) -> Value {
        self.whole(method, params)["result"].clone()
    }

    /// The result of a tool, and whether it is an error.
    fn call(&mut self, tool: &str, arguments: Value) -> (Value, bool) {
        let r = self.ask("tools/call", json!({"name": tool, "arguments": arguments}));
        let text: Value = serde_json::from_str(r["content"][0]["text"].as_str().unwrap()).unwrap();
        assert_eq!(text, r["structuredContent"]);
        (text, r["isError"].as_bool().unwrap())
    }

    #[track_caller]
    pub fn good(&mut self, tool: &str, arguments: Value) -> Value {
        let (v, bad) = self.call(tool, arguments);
        assert!(!bad, "{tool}: {v}");
        v
    }

    #[track_caller]
    pub fn bad(&mut self, tool: &str, arguments: Value) -> String {
        let (v, bad) = self.call(tool, arguments);
        assert!(bad, "{tool}: {v}");
        v["error"].as_str().unwrap().into()
    }

    /// Closes the input: the server has to end by itself.
    pub fn end(mut self) {
        self.to = None;
        let start = Instant::now();
        while self.child.try_wait().unwrap().is_none() {
            assert!(start.elapsed() < Duration::from_secs(10), "it does not end");
            std::thread::sleep(Duration::from_millis(20));
        }
        assert!(self.child.wait().unwrap().success());
    }
}

impl Drop for Client {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

#[test]
fn a_whole_session() {
    let p = Place::new();
    let sample = p.sample(&ALL);
    let before = std::fs::read(&sample).unwrap();
    let mut c = Client::new(&p, &["--allow", ".", "--sessions", "kept"]);
    let t = c.good("triage_binary", json!({"path": "sample.elf"}));
    assert_eq!((&t["file"]["format"], &t["file"]["entry"]), (&json!("ELF"), &json!("0x401000")), "{t}");
    let l = c.good("list_functions", json!({"path": sample, "query": "OPA"}));
    assert_eq!((&l["total"], &l["functions"][0]["name"]), (&json!(1), &json!("opaque")));
    let f = |extra: Value| {
        let mut v = json!({"path": "sample.elf", "function": "opaque"});
        v.as_object_mut().unwrap().extend(extra.as_object().unwrap().clone());
        v
    };
    let g = c.good("get_cfg_slice", f(json!({"depth": 1})));
    assert_eq!((&g["blocks_reached"], &g["blocks_in_function"]), (&json!(3), &json!(4)), "{g}");
    assert_eq!(
        (&g["blocks"][0]["addr"], &g["blocks"][0]["code"][0]),
        (&json!("0x401000"), &json!("0x401000 push rbp"))
    );
    assert_eq!(g["blocks"][0]["next"].as_array().unwrap().len(), 2);
    let g = c.good("get_cfg_slice", f(json!({"depth": 0, "bytes": true})));
    assert_eq!(
        (g["blocks"].as_array().unwrap().len(), &g["blocks"][0]["code"][0]),
        (1, &json!("0x401000 [55] push rbp"))
    );
    let ir = c.good("lift_to_ir", f(json!({})))["ir"].as_str().unwrap().to_string();
    // A wrong one, then the built-in simplifier.
    let wrong =
        "fn opaque @ 0x401000 sysv {\nbb0:\n  rax = zx64(rsi[31:0] + 2)\n  rsp = rsp + 8\n  ret mem64[rsp - 8]\n}";
    let r = c.good("propose_simplification", f(json!({"candidate": wrong})));
    assert_eq!((&r["result"], &r["stored"]), (&json!("refuted"), &json!(false)));
    assert!(r["counterexample"]["difference"].is_string());
    let r = c.good("propose_simplification", f(json!({})));
    assert_eq!((&r["result"], &r["stored"]), (&json!("proven"), &json!(true)), "{r}");
    let simple = r["function"].as_str().unwrap().to_string();
    let r = c.good("propose_simplification", f(json!({"candidate": ir})));
    assert_eq!(r["stored"], false, "a longer form replaces nothing: {r}");
    // The first that is said about another function, and the files of the folder follow.
    let same = c.good("lift_to_ir", f(json!({"function": "twice"})))["ir"].clone();
    let r = c.good("propose_simplification", f(json!({"function": "twice", "candidate": same})));
    assert_eq!((&r["result"], &r["stored"]), (&json!("proven"), &json!(false)), "{r}");
    let folder = || std::fs::read_dir(p.path("kept")).unwrap().next().unwrap().unwrap().path();
    p.run(&["verify", folder().to_str().unwrap(), "--sample", "sample.elf"]).ends(0);
    let r = c.good("get_pseudo_code", f(json!({})));
    assert!(r["result"] == "proven" && r["code"].as_str().unwrap().contains("return esi + 1;"), "{r}");
    assert_eq!(c.good("verify_equivalence", json!({"original": ir, "candidate": simple}))["result"], "proven");
    assert_eq!(c.good("verify_equivalence", json!({"original": ir, "candidate": wrong}))["result"], "refuted");
    let r = c.good("emulate_slice", f(json!({"registers": {"rsi": 41, "rdi": "0x7"}})));
    assert_eq!((&r["ended"], &r["registers"]["rax"]), (&json!("returned"), &json!("0x2a")));
    let r = c.good("annotate_symbol", f(json!({"kind": "name", "text": "plus_one"})));
    assert_eq!(r["level"], "guess");
    c.bad("annotate_symbol", f(json!({"kind": "name", "text": "plus one"})));
    c.bad("annotate_symbol", f(json!({"kind": "level", "text": "proven"})));
    let r = c.good("get_report", json!({"path": "sample.elf"}));
    let log = r["report"].as_str().unwrap();
    assert!(
        log.contains("proven   0x401000 opaque") && log.contains("guess    0x401000 opaque: name `plus_one`"),
        "{log}"
    );
    c.end();
    // The same folder works with the command line.
    p.run(&["verify", folder().to_str().unwrap(), "--sample", "sample.elf"]).ends(0);
    assert_eq!(std::fs::read(&sample).unwrap(), before);
}

/// A sample of our own that has what malware has: hidden strings, names behind hashes, keys.
#[test]
fn what_a_file_hides() {
    let p = Place::new();
    let file = concat!(env!("CARGO_MANIFEST_DIR"), "/../../corpus/bin/suspect.exe");
    std::fs::copy(file, p.path("s.exe")).unwrap();
    let mut c = Client::new(&p, &["--allow", "."]);
    let of = |extra: Value| {
        let mut v = json!({"path": "s.exe"});
        v.as_object_mut().unwrap().extend(extra.as_object().unwrap().clone());
        v
    };
    let t = c.good("triage_binary", of(json!({})));
    assert_eq!((&t["file"]["format"], &t["calling_convention"]), (&json!("PE"), &json!("windows")));
    assert_eq!(t["hashes"]["sha256"], t["sample"]["sha256"]);
    let has = |list: &str, key: &str, value: &str| t[list].as_array().unwrap().iter().any(|x| x[key] == value);
    assert!(has("api_hashes", "name", "VirtualAlloc") && has("api_hashes", "hash", "0x91afca54"), "{t}");
    assert!(has("constants", "algorithm", "AES"), "{t}");
    assert!(has("indicators", "defanged", "hxxp://198[.]51[.]100[.]23/key"), "{t}");
    assert!(t["findings"][0]["addr"].as_str().unwrap().starts_with("0x14000"), "{t}");

    let l = c.good("list_strings", of(json!({"query": "198.51"})));
    assert_eq!((&l["total"], &l["strings"][0]["stored_as"]), (&json!(1), &json!({"xor": 0x5a})), "{l}");
    let user = c.good("list_strings", of(json!({})))["strings"].as_array().unwrap().iter().find_map(|s| {
        let used = s["used_by"].as_array().unwrap();
        used.first().map(|f| (f.as_str().unwrap().to_string(), s["text"].clone()))
    });
    let (function, text) = user.expect("a string that some function uses");
    let l = c.good("list_strings", of(json!({"function": function, "limit": 1000})));
    assert!(l["strings"].as_array().unwrap().iter().any(|s| s["text"] == text), "{function} {text}: {l}");
    assert_eq!(c.good("list_strings", of(json!({"offset": 100_000})))["strings"], json!([]));
    c.bad("list_strings", of(json!({"function": "nobody"})));
    c.bad("list_strings", of(json!({"limit": 0})));

    // Other programs only if that was allowed.
    assert!(c.bad("second_opinion", of(json!({}))).contains("--backends"));
    c.end();
}

#[test]
fn another_tool_gives_its_view() {
    let p = Place::new();
    std::fs::copy(concat!(env!("CARGO_MANIFEST_DIR"), "/../../corpus/bin/table.elf"), p.path("t.elf")).unwrap();
    let mut c = Client::new(&p, &["--allow", ".", "--backends"]);
    c.bad("second_opinion", json!({"path": "t.elf", "tool": "sh"}));
    let (v, bad) = c.call("second_opinion", json!({"path": "t.elf", "function": "clamp"}));
    if bad {
        println!("not checked: none of Rizin, radare2 and Ghidra is installed");
        assert!(v["error"].as_str().unwrap().contains("is installed"), "{v}");
    } else {
        assert_eq!((&v["same"], &v["difference_count"]), (&json!(true), &json!(0)), "{v}");
        assert!(v["blocks"][0]["code"][0].as_str().unwrap().starts_with(v["function"].as_str().unwrap()), "{v}");
        let all = c.good("second_opinion", json!({"path": "t.elf"}));
        assert!(all["functions"].as_u64().unwrap() > 0, "{all}");
    }
    c.end();
}

#[test]
fn nothing_outside_of_the_allowed_folder() {
    let p = Place::new();
    std::fs::create_dir(p.path("in")).unwrap();
    let outside = p.sample(&ALL);
    std::fs::copy(&outside, p.path("in/ok.elf")).unwrap();
    std::os::unix::fs::symlink(&outside, p.path("in/link.elf")).unwrap();
    std::os::unix::fs::symlink(p.0.path(), p.path("in/up")).unwrap();
    let mut c = Client::new(&p, &["--allow", "in"]);
    c.good("triage_binary", json!({"path": "ok.elf"}));
    let mut said = Vec::new();
    for path in
        ["../sample.elf", "link.elf", "up/sample.elf", outside.to_str().unwrap(), "/etc/passwd", ".", "", "none"]
    {
        let e = c.bad("triage_binary", json!({"path": path}));
        said.push(e.replacen(path, "", 1));
    }
    said.dedup();
    assert_eq!(said, [" is not a file in an allowed folder"], "the answer does not tell what exists outside");
    // Nothing is kept without a folder for it.
    assert!(
        c.bad("annotate_symbol", json!({"path": "ok.elf", "function": "sum", "kind": "comment", "text": "x"}))
            .contains("--sessions")
    );
    let r = c.good("propose_simplification", json!({"path": "ok.elf", "function": "twice"}));
    assert_eq!((&r["result"], &r["stored"]), (&json!("proven"), &json!(false)));
    c.end();
    let mut left: Vec<_> = std::fs::read_dir(p.0.path()).unwrap().map(|e| e.unwrap().file_name()).collect();
    left.sort();
    assert_eq!(left, ["in", "sample.elf"]);
}

#[test]
fn bad_messages_get_errors_and_the_server_lives() {
    let p = Place::new();
    p.sample(&ALL[..1]);
    let mut c = Client::new(&p, &["--allow", "."]);
    for (l, code) in [
        (&b"nonsense"[..], -32700),
        (b"[]", -32600),
        (b"{\"id\": 5}", -32600),
        (b"{\"id\": {}, \"method\": \"ping\"}", -32600),
        (b"{\"id\": 5, \"method\": \"rm\"}", -32601),
        (b"\xff\xfe", -32700),
    ] {
        c.line(l);
        assert_eq!(c.read()["error"]["code"], code);
    }
    c.line(&vec![b'x'; 17 << 20]);
    assert_eq!(c.read()["error"]["code"], -32700);
    for (name, args) in [
        ("no_tool", json!({})),
        ("triage_binary", json!({"path": "sample.elf", "write": true})),
        ("triage_binary", json!([])),
    ] {
        assert_eq!(c.whole("tools/call", json!({"name": name, "arguments": args}))["error"]["code"], -32602);
    }
    c.bad("triage_binary", json!({"path": 7}));
    c.bad("triage_binary", json!({}));
    c.bad("verify_equivalence", json!({"original": "x", "candidate": "(".repeat(100_000)}));
    c.bad("emulate_slice", json!({"path": "sample.elf", "function": "opaque", "steps": 0}));
    c.bad("emulate_slice", json!({"path": "sample.elf", "function": "opaque", "registers": {"rdi": "x"}}));
    assert_eq!(c.ask("ping", json!({})), json!({}));
    c.end();
}

#[test]
fn a_call_can_be_cancelled() {
    let p = Place::new();
    let mut c = Client::new(&p, &["--allow", ".", "--time", "300", "--solver-time", "100"]);
    // Hard: a cube root by brute force.
    let f = |op: &str| {
        format!(
            "fn f @ 0x1 sysv {{\nbb0:\n  rax = zx64((rdi * rdi * rdi * rsi {op} 0x1234567)[63:63])\n  rsp = rsp + 8\n  ret mem64[rsp - 8]\n}}"
        )
    };
    let (a, b) = (f("^"), f("-"));
    c.send(&json!({"jsonrpc": "2.0", "id": "x", "method": "tools/call", "params": {"name": "verify_equivalence", "arguments": {"original": a, "candidate": b}}}));
    // Meanwhile it listens.
    c.send(&json!({"jsonrpc": "2.0", "id": "y", "method": "ping"}));
    let mut first = c.read();
    if first["id"] == "x" {
        first = c.read();
    }
    assert_eq!(first["id"], "y");
    c.send(&json!({"jsonrpc": "2.0", "method": "notifications/cancelled", "params": {"requestId": "x"}}));
    c.end();
}

/// The document for people names every tool and every argument, and none that does not exist.
#[test]
fn the_document_is_complete() {
    let doc = std::fs::read_to_string(concat!(env!("CARGO_MANIFEST_DIR"), "/../../docs/mcp.md")).unwrap();
    let mut known = std::collections::BTreeSet::new();
    for t in firefly::mcp::tools().as_array().unwrap() {
        let name = t["name"].as_str().unwrap();
        let part = doc.split(&format!("### {name}\n")).nth(1).unwrap_or_else(|| panic!("{name} is not described"));
        let part = part.split("\n### ").next().unwrap();
        for a in t["inputSchema"]["properties"].as_object().unwrap().keys() {
            assert!(part.contains(&format!("`{a}`")), "{name}: `{a}` is not described");
        }
        known.insert(name.to_string());
    }
    let said: std::collections::BTreeSet<String> =
        doc.lines().filter_map(|l| l.strip_prefix("### ")).map(Into::into).collect();
    assert_eq!(said, known);
}
