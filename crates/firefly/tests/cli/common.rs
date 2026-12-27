//! Small programs made on the spot, and ways to start ours.

use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};

pub fn bytes(hex: &str) -> Vec<u8> {
    let digits: Vec<u8> = hex.bytes().filter(u8::is_ascii_hexdigit).collect();
    digits.chunks(2).map(|p| u8::from_str_radix(std::str::from_utf8(p).unwrap(), 16).unwrap()).collect()
}

/// `int opaque(int x, int y) { if ((x * (x + 1)) % 2 == 0) return y + 1; else return y * 77 - x; }`, not optimised.
pub const OPAQUE: &str = "554889e5897df88975f48b45f88b4df883c1010fafc1b90200000099f7f983fa00750b8b45f483c001\
                          8945fceb0a6b45f44d2b45f88945fc8b45fc5dc3";
/// `(x ^ y) + 2 * (x & y) + ((x | ~y) - ~y - (x & y))`.
pub const MBA: &str = "554889e5897dfc8975f88b45fc3345f88b4dfc234df8d1e101c88b4dfc8b55f883f2ff09d18b55f883f2ff29d1\
                       8b55fc2355f829d101c85dc3";
/// `for (i = 0; i < n; i++) s += i * 3;`.
pub const SUM: &str = "554889e5897dfcc745f800000000c745f4000000008b45f43b45fc7d156b45f4030345f88945f88b45f483c001\
                       8945f4ebe38b45f85dc3";
pub const TWICE: &str = "554889e5897dfc8b45fcd1e05dc3";
/// Calls the function 16 bytes before it, twice.
pub const CALLS: &str = "554889e54883ec10897dfc8975f88b7dfce8daffffff8945f48b45f43b45f87e0e8b7df8e8c7ffffff0345f4\
                         8945f48b45f44883c4105dc3";
/// `cpuid; ret`.
pub const CPUID: &str = "0fa2c3";

pub const BASE: u64 = 0x401000;

/// An executable for Linux with these functions, each at the next multiple of 16.
pub fn elf(functions: &[(&str, &str)]) -> Vec<u8> {
    let mut code = Vec::new();
    let mut names = vec![0u8];
    let mut symbols = vec![0u8; 24];
    for (name, hex) in functions {
        while code.len() % 16 != 0 {
            code.push(0xcc);
        }
        let b = bytes(hex);
        symbols.extend((names.len() as u32).to_le_bytes());
        // A global function in section 1.
        symbols.extend([0x12, 0, 1, 0]);
        symbols.extend((BASE + code.len() as u64).to_le_bytes());
        symbols.extend((b.len() as u64).to_le_bytes());
        names.extend(name.as_bytes());
        names.push(0);
        code.extend(b);
    }
    let sections = b"\0.text\0.symtab\0.strtab\0.shstrtab\0";
    let at_code = 0x1000u64;
    let at_symbols = (at_code + code.len() as u64).next_multiple_of(8);
    let at_names = at_symbols + symbols.len() as u64;
    let at_sections = at_names + names.len() as u64;
    let at_table = (at_sections + sections.len() as u64).next_multiple_of(8);
    let mut f = bytes("7f454c46020101000000000000000000");
    let half = |f: &mut Vec<u8>, v: &[u16]| v.iter().for_each(|x| f.extend(x.to_le_bytes()));
    let word = |f: &mut Vec<u8>, v: &[u32]| v.iter().for_each(|x| f.extend(x.to_le_bytes()));
    let long = |f: &mut Vec<u8>, v: &[u64]| v.iter().for_each(|x| f.extend(x.to_le_bytes()));
    half(&mut f, &[2, 62]);
    word(&mut f, &[1]);
    long(&mut f, &[BASE, 64, at_table]);
    word(&mut f, &[0]);
    half(&mut f, &[64, 56, 1, 64, 5, 4]);
    // Read and execute.
    word(&mut f, &[1, 5]);
    long(&mut f, &[at_code, BASE, BASE, code.len() as u64, code.len() as u64, 0x1000]);
    f.resize(at_code as usize, 0);
    f.extend(&code);
    f.resize(at_symbols as usize, 0);
    f.extend(&symbols);
    f.extend(&names);
    f.extend(sections);
    f.resize(at_table as usize + 64, 0);
    for (name, kind, flags, addr, at, size, link, info, align, each) in [
        (1u32, 1u32, 6u64, BASE, at_code, code.len(), 0u32, 0u32, 16u64, 0u64),
        (7, 2, 0, 0, at_symbols, symbols.len(), 3, 1, 8, 24),
        (15, 3, 0, 0, at_names, names.len(), 0, 0, 1, 0),
        (23, 3, 0, 0, at_sections, sections.len(), 0, 0, 1, 0),
    ] {
        word(&mut f, &[name, kind]);
        long(&mut f, &[flags, addr, at, size as u64]);
        word(&mut f, &[link, info]);
        long(&mut f, &[align, each]);
    }
    f
}

/// A program for Windows with this code at 0x140001000 that imports functions, each from a library: `#7` is number 7 there. The
/// address of the first one is kept at 0x140002000, that of the next one 16 bytes later, and so on.
pub fn exe(code: &[u8], imports: &[(&str, &str)]) -> Vec<u8> {
    let mut data = vec![0u8; 16 * imports.len()];
    let at = |data: &Vec<u8>| 0x2000 + data.len() as u32;
    let mut table = Vec::new();
    for (n, (library, name)) in imports.iter().enumerate() {
        let entry = match name.strip_prefix('#') {
            Some(number) => 1 << 63 | number.parse::<u64>().unwrap(),
            None => {
                let here = at(&data);
                data.extend([0, 0]);
                data.extend(name.as_bytes());
                data.push(0);
                here.into()
            }
        };
        data[16 * n..16 * n + 8].copy_from_slice(&entry.to_le_bytes());
        let slot = 0x2000 + 16 * n as u32;
        for x in [slot, 0, 0, at(&data), slot] {
            table.extend(x.to_le_bytes());
        }
        data.extend(library.as_bytes());
        data.push(0);
    }
    table.extend([0; 20]);
    let (table_at, table_size) = (at(&data), table.len() as u32);
    data.extend(table);
    assert!(code.len() <= 0x1000 && data.len() <= 0x1000);
    let mut f = b"MZ".to_vec();
    f.resize(0x3c, 0);
    let word = |f: &mut Vec<u8>, v: &[u32]| v.iter().for_each(|x| f.extend(x.to_le_bytes()));
    word(&mut f, &[0x40, 0x4550]);
    // x86-64, two sections, and a header with 16 directories: an executable that takes large addresses.
    word(&mut f, &[0x2_8664, 0, 0, 0, 0x22_00f0]);
    word(&mut f, &[0x20b, 0x1000, 0x1000, 0, 0x1000, 0x1000]);
    f.extend(0x1_4000_0000u64.to_le_bytes());
    word(&mut f, &[0x1000, 0x200, 6, 0, 6, 0, 0x3000, 0x400, 0, 3]);
    for x in [0x10_0000u64, 0x1000, 0x10_0000, 0x1000] {
        f.extend(x.to_le_bytes());
    }
    word(&mut f, &[0, 16]);
    for n in 0..16 {
        word(&mut f, &if n == 1 { [table_at, table_size] } else { [0, 0] });
    }
    for (name, addr, from, flags) in
        [(b".text\0\0\0", 0x1000, 0x400, 0x6000_0020), (b".data\0\0\0", 0x2000, 0x1400, 0xc000_0040)]
    {
        f.extend(name);
        word(&mut f, &[0x1000, addr, 0x1000, from, 0, 0, 0, flags]);
    }
    f.resize(0x400, 0);
    f.extend(code);
    f.resize(0x1400, 0);
    f.extend(data);
    f.resize(0x2400, 0);
    f
}

/// Names that a file can give its functions to be in the way.
pub const HOSTILE: [&str; 36] = [
    "nothing(); return 0; }  /*",
    "two\nlines();\n    return 1",
    "*/ int x; /*",
    "a b",
    "a-b",
    "a_b",
    "foo.part.0",
    "foo.cold",
    "foo_cold",
    "int",
    "return",
    "u32",
    "edi",
    "esi",
    "rax",
    "eax",
    "frame",
    "v0",
    "v1_32",
    "arg1",
    "undefined",
    "fn",
    "rotl32",
    "3abc",
    "#7",
    "\u{e9}",
    "\"",
    "\\",
    "-[Foo bar:baz:]",
    "operator+",
    "?foo@@YAHXZ",
    "sub_1000",
    "__builtin_trap",
    "memcpy",
    "main",
    "a_name_that_is_so_long_that_nobody_reads_a_call_of_it_to_the_end_and_that_therefore_is_cut_somewhere",
];

const DOC: &str = include_str!("../../../../docs/c-text.md");

/// The definitions in the documentation of the C text.
pub fn definitions() -> &'static str {
    DOC.split("```c\n").nth(1).and_then(|t| t.split("```").next()).expect("the definitions")
}

/// What a compiler has to be told, from the same place.
pub fn flags() -> Vec<&'static str> {
    let at = DOC.find("`-std=").expect("the flags");
    DOC[at + 1..].split('`').next().unwrap().split_whitespace().collect()
}

/// Fails if a C compiler does not take these functions, or finds two with the same name. `outside`: those that are only called.
pub fn compile(texts: &[String], outside: &[String]) {
    let dir = tempfile::tempdir().unwrap();
    let source = dir.path().join("all.c");
    let mut c = definitions().to_string();
    outside.iter().for_each(|n| c += &format!("u64 {n}();\n"));
    for t in texts {
        c += &format!("{};\n", t.split("\n{").next().unwrap());
    }
    texts.iter().for_each(|t| c += &format!("\n{t}"));
    std::fs::write(&source, &c).unwrap();
    let Ok(out) = Command::new("cc").args(flags()).args(["-w", "-fsyntax-only"]).arg(&source).output() else {
        println!("not checked: cc is not installed");
        return;
    };
    if !out.status.success() {
        let kept = std::env::temp_dir().join("firefly-c-names.c");
        std::fs::write(&kept, &c).unwrap();
        let why: String = String::from_utf8_lossy(&out.stderr).chars().take(4000).collect();
        panic!("{}\n{why}", kept.display());
    }
}

pub const ALL: [(&str, &str); 5] = [("opaque", OPAQUE), ("mba", MBA), ("sum", SUM), ("twice", TWICE), ("calls", CALLS)];

pub struct Place(pub tempfile::TempDir);

impl Place {
    pub fn new() -> Place {
        Place(tempfile::tempdir().unwrap())
    }

    pub fn path(&self, name: &str) -> PathBuf {
        self.0.path().join(name)
    }

    pub fn sample(&self, functions: &[(&str, &str)]) -> PathBuf {
        self.write("sample.elf", &elf(functions))
    }

    pub fn write(&self, name: &str, data: &[u8]) -> PathBuf {
        let p = self.path(name);
        std::fs::write(&p, data).unwrap();
        p
    }

    /// An agent as a shell script: the command that starts it.
    pub fn agent(&self, name: &str, script: &str) -> String {
        let p = self.write(name, script.as_bytes());
        format!("sh '{}'", p.display())
    }

    pub fn command(&self, args: &[&str]) -> Command {
        let mut c = Command::new(env!("CARGO_BIN_EXE_firefly"));
        c.args(args).current_dir(self.0.path()).stdin(Stdio::null());
        c
    }

    pub fn run(&self, args: &[&str]) -> Done {
        Done(self.command(args).output().unwrap())
    }
}

pub struct Done(Output);

impl Done {
    pub fn code(&self) -> i32 {
        self.0.status.code().unwrap_or(-1)
    }

    pub fn out(&self) -> String {
        String::from_utf8_lossy(&self.0.stdout).into_owned()
    }

    pub fn err(&self) -> String {
        String::from_utf8_lossy(&self.0.stderr).into_owned()
    }

    /// Fails the test with all that was printed if the code is another one.
    #[track_caller]
    pub fn ends(self, code: i32) -> Done {
        assert_eq!(self.code(), code, "\nstdout:\n{}\nstderr:\n{}", self.out(), self.err());
        self
    }
}

pub fn json(dir: &Path) -> serde_json::Value {
    serde_json::from_slice(&std::fs::read(dir.join("report.json")).unwrap()).unwrap()
}

pub fn function<'a>(report: &'a serde_json::Value, name: &str) -> &'a serde_json::Value {
    report["functions"].as_array().unwrap().iter().find(|f| f["name"] == name).unwrap()
}
