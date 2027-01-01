//! Whole functions: what the simplifier returns does the same as what it was given, and is shorter.

use std::collections::BTreeMap;

use firefly_ir::interp::{End, State, World, mix, run};
use firefly_ir::text::parse;
use firefly_ir::{Abi, Block, Function, Loc, RSP, Term};
use firefly_simplify::{Nobody, Options, Outcome, Pattern, local, simplify, size, sweep};

/// What a caller and the functions called can see.
#[derive(Debug, PartialEq, Eq)]
struct Seen {
    end: End,
    out: Vec<u128>,
    memory: BTreeMap<u64, u8>,
    calls: Vec<Vec<u128>>,
}

struct Outside {
    calls: Vec<Vec<u128>>,
    rsp: u64,
    abi: Abi,
}

impl World for Outside {
    fn havoc(&mut self, _: Loc) -> u128 {
        0
    }

    fn call(&mut self, target: u64, s: &mut State) -> bool {
        let regs = self.abi.args().iter().chain(&[0, 10, RSP]);
        let mut call: Vec<u128> = regs.map(|r| s.get(Loc::Reg(*r))).collect();
        call.push(target.into());
        // The arguments on the stack. On Windows the callee may write below them.
        let rsp = s.get(Loc::Reg(RSP)) as u64;
        let windows = self.abi == Abi::Windows;
        call.push(s.load(if windows { rsp + 32 } else { rsp }, 16));
        call.push(outside(s, self.rsp).iter().fold(0, |h, (a, b)| u128::from(mix(h as u64 ^ mix(*a) ^ u64::from(*b)))));
        let n = self.calls.len() as u64;
        self.calls.push(call);
        for r in (0..16).filter(|r| !self.abi.preserved().contains(r)) {
            s.set(Loc::Reg(r), mix(n << 8 | u64::from(r)).into());
        }
        if windows {
            (0..4).for_each(|i| s.store(rsp + 8 * i, 8, mix(n << 8 | i | 128).into()));
        }
        for x in 0..if windows { 6 } else { 16 } {
            s.set(Loc::Xmm(x), mix(n << 8 | u64::from(x) | 64).into());
        }
        for x in firefly_ir::Flag::ALL {
            s.set(Loc::Flag(x), 0);
        }
        s.store(0x5000, 8, mix(n).into());
        true
    }
}

/// Memory that is not below the first `rsp` and not as it was at the start.
fn outside(s: &State, rsp: u64) -> BTreeMap<u64, u8> {
    let before = State { fill: s.fill, ..State::default() };
    s.mem
        .iter()
        .filter(|(a, b)| (**a >= rsp || **a < rsp - 0x1000) && before.byte(**a) != **b)
        .map(|(a, b)| (*a, *b))
        .collect()
}

fn watch(f: &Function, start: &State) -> Seen {
    let mut s = start.clone();
    let rsp = start.get(Loc::Reg(RSP)) as u64;
    let mut w = Outside { calls: vec![], rsp, abi: f.abi };
    let end = run(f, &mut s, &mut w, 400);
    let mut out: Vec<u128> = f.abi.preserved().iter().chain(&[0, 2]).map(|r| s.get(Loc::Reg(*r))).collect();
    out.push(s.get(Loc::Xmm(0)));
    if !matches!(end, End::Ret(_)) {
        out.clear();
    }
    Seen { end, out, memory: outside(&s, rsp), calls: w.calls }
}

fn states() -> impl Iterator<Item = State> {
    (0..24u64).map(|n| {
        let mut s = State { fill: n, ..State::default() };
        for r in 0..16u8 {
            let x = mix(n << 8 | u64::from(r));
            let v = match n % 4 {
                0 => x % 5,
                1 => x % 300,
                2 => u64::MAX - x % 3,
                _ => x,
            };
            s.set(Loc::Reg(r), v.into());
        }
        s.set(Loc::Reg(RSP), 0x7fff_0000);
        s
    })
}

fn same(f: &Function, g: &Function) {
    for s in states() {
        let (a, b) = (watch(f, &s), watch(g, &s));
        if a.end == End::Steps || b.end == End::Steps {
            continue;
        }
        assert_eq!(a, b, "\n{f}\n{g}");
    }
}

fn function(body: &str) -> Function {
    parse(&format!("fn f @ 0x1000 sysv {{\n{body}\n}}")).unwrap()
}

fn done(body: &str) -> Outcome {
    let f = function(body);
    let out = simplify(&f, &Options::default(), &mut Nobody).expect("something to do");
    same(&f, &out.function);
    out
}

fn text(o: &Outcome) -> String {
    let all = o.function.to_string();
    let lines: Vec<&str> = all.lines().map(|l| l.trim_end()).collect();
    lines[1..lines.len() - 1].join("\n")
}

const PROLOGUE: &str = "
    mem64[rsp - 8] = rbp
    rsp = rsp - 8
    rbp = rsp";
const EPILOGUE: &str = "
    rbp = mem64[rsp]
    rsp = rsp + 8
    rsp = rsp + 8
    ret mem64[rsp - 8]";

#[test]
fn a_frame_disappears() {
    let o = done(&format!(
        "bb0: {PROLOGUE}
         mem32[rbp - 4] = rdi[31:0]
         mem32[rbp - 8] = rsi[31:0]
         rax = zx64(mem32[rbp - 4])
         rcx = zx64(mem32[rbp - 8])
         rax = zx64((rax[31:0] & rcx[31:0]) + (rax[31:0] | rcx[31:0]))
         rdx = 0
         {EPILOGUE}"
    ));
    assert_eq!(
        text(&o),
        "bb0:
  rax = zx64(rdi[31:0] + rsi[31:0])
  rdx = 0
  rsp = rsp + 8
  ret mem64[rsp - 8]"
    );
    assert!(o.patterns.contains(&Pattern::Mba) && o.patterns.contains(&Pattern::StackSlots));
}

#[test]
fn an_opaque_predicate() {
    let o = done(
        "bb0:
           t0:32 = rdi[31:0] * (rdi[31:0] + 1)
           zf = t0:32[0:0] == 0
           if zf goto bb1 else bb2
         bb1:
           rax = rdi + 1
           rsp = rsp + 8
           ret mem64[rsp - 8]
         bb2:
           mem8[rdi] = 1
           trap 3",
    );
    assert_eq!(text(&o), "bb0:\n  rax = rdi + 1\n  rsp = rsp + 8\n  ret mem64[rsp - 8]");
    assert!(o.patterns.contains(&Pattern::OpaquePredicate));
}

/// `x + x * 4` for a condition `x`, as compilers write 5 or 0, and the same with the opposite condition.
#[test]
fn one_condition_is_one_choice() {
    for (sum, want) in [
        ("zx64(rdi == 0) + ite(rdi == 0, 4, 0)", "ite(rdi == 0, 5, 0)"),
        ("zx64(rdi != 0) + ite(rdi == 0, 4, 0)", "ite(rdi == 0, 4, 1)"),
        ("sx64(rdi == 0) ^ zx64(rdi == 0)", "ite(rdi == 0, 0xfffffffffffffffe, 0)"),
    ] {
        let o = done(&format!("bb0: rax = {sum} rsp = rsp + 8 ret mem64[rsp - 8]"));
        assert!(text(&o).contains(want), "{sum}: {}", text(&o));
    }
}

/// `while (j >= 0 && v[j] > x)` as compilers write it that do not optimize: what is left of `&&` is kept in memory
/// and tested in the next block. The load stays behind its test, and the counters are left alone.
#[test]
fn a_condition_that_was_stored() {
    let o = done(&format!(
        "bb0: {PROLOGUE}
           mem32[rbp - 8] = rsi[31:0]
           goto bb1
         bb1:
           mem8[rbp - 1] = 0
           if mem32[rbp - 8] <s 0 goto bb3 else bb2
         bb2:
           rax = sx64(mem32[rbp - 8])
           mem8[rbp - 1] = zx8(rdx[31:0] <s mem32[rdi + rax * 4])
           goto bb3
         bb3:
           rax = zx64(mem8[rbp - 1])
           if rax[0:0] goto bb4 else bb5
         bb4:
           rax = sx64(mem32[rbp - 8])
           rcx = zx64(mem32[rdi + rax * 4])
           mem32[rdi + rax * 4 + 4] = rcx[31:0]
           mem32[rbp - 8] = mem32[rbp - 8] - 1
           goto bb1
         bb5:
           rax = zx64(mem32[rbp - 8])
           rcx = 0
           {EPILOGUE}"
    ));
    let text = text(&o);
    // One test of the counter, and then one of what is loaded; nothing else decides.
    let tests: Vec<&str> = text.lines().filter(|l| l.contains("if ")).collect();
    assert_eq!(tests.len(), 2, "{text}");
    let load = text.find("= mem32[").unwrap();
    assert!(text.find("if ").unwrap() < load && text.matches("mem32[").count() == 2, "{text}");
}

/// int f(int n) { int s = 0; for (int i = 0; i < n; i++) s += i; return s; }
fn flattened() -> String {
    format!(
        "bb0: {PROLOGUE}
           mem32[rbp - 4] = rdi[31:0]
           mem32[rbp - 0x14] = 0x1111
           goto bb1
         bb1:
           t0:32 = mem32[rbp - 0x14]
           if t0:32 == 0x1111 goto bb5 else bb2
         bb2:
           if t0:32 == 0x2222 goto bb6 else bb3
         bb3:
           if t0:32 == 0x3333 goto bb7 else bb4
         bb4:
           if t0:32 == 0x4444 goto bb8 else bb1
         bb5:
           mem32[rbp - 8] = 0
           mem32[rbp - 12] = 0
           mem32[rbp - 0x14] = 0x2222
           goto bb1
         bb6:
           rax = 0x4444
           rcx = 0x3333
           t1:32 = mem32[rbp - 12]
           rax = ite(t1:32 <s mem32[rbp - 4], rcx, rax)
           mem32[rbp - 0x14] = rax[31:0]
           goto bb1
         bb7:
           mem32[rbp - 8] = mem32[rbp - 8] + mem32[rbp - 12]
           mem32[rbp - 12] = mem32[rbp - 12] + 1
           mem32[rbp - 0x14] = 0x2222
           goto bb1
         bb8:
           rax = zx64(mem32[rbp - 8])
           rcx = 0
           rdx = 0
           {EPILOGUE}"
    )
}

#[test]
fn a_flattened_loop() {
    let o = done(&flattened());
    assert_eq!(
        text(&o),
        "bb0:
  t0:32 = 0
  t1:32 = 0
  goto bb1
bb1:
  if t0:32 <s rdi[31:0] goto bb2 else bb3
bb2:
  t1:32 = t0:32 + t1:32
  t0:32 = t0:32 + 1
  goto bb1
bb3:
  rax = zx64(t1:32)
  rdx = 0
  rsp = rsp + 8
  ret mem64[rsp - 8]"
    );
    assert!(o.patterns.contains(&Pattern::Flattening));
}

/// Random functions: blocks with random statements over few registers, stack slots and memory.
struct Maker {
    n: u64,
}

impl Maker {
    fn below(&mut self, n: u64) -> u64 {
        self.n += 1;
        mix(self.n) % n
    }

    fn pick<'a>(&mut self, from: &[&'a str]) -> &'a str {
        from[self.below(from.len() as u64) as usize]
    }

    /// 32 bits.
    fn value(&mut self, deep: u8) -> String {
        if deep == 0 {
            let leaves = [
                "rdi[31:0]",
                "rsi[31:0]",
                "rax[31:0]",
                "rcx[31:0]",
                "rbx[31:0]",
                "mem32[rsp - 0x10]",
                "mem32[rsp - 0x14]",
                "mem32[rsp - 0x18]",
                "mem32[rdi + 4]",
                "zx32(mem8[rsi])",
                "5:32",
                "0x1234:32",
                "1:32",
                "0:32",
                "mem32[rsp - 0x12]",
            ];
            return self.pick(&leaves).into();
        }
        let (a, b) = (self.value(deep - 1), self.value(deep - 1));
        let op = self.pick(&["+", "-", "*", "&", "|", "^", "+", "^", "<<", ">>u", ">>s", "/u", "%s"]);
        match self.below(8) {
            0 => format!("~({a})"),
            1 => format!("ite({}, {a}, {b})", self.test()),
            _ => format!("(({a}) {op} ({b}))"),
        }
    }

    fn test(&mut self) -> String {
        let (a, b) = (self.value(1), self.value(0));
        let op = self.pick(&["==", "!=", "<u", "<=u", "<s", "<=s"]);
        match self.below(4) {
            0 => "zf".into(),
            _ => format!("({a}) {op} ({b})"),
        }
    }

    fn statement(&mut self) -> String {
        let deep = self.below(3) as u8;
        let v = self.value(deep);
        match self.below(14) {
            0..5 => format!("{} = zx64({v})", self.pick(&["rax", "rcx", "rbx", "rdx", "rdi"])),
            5..9 => format!("mem32[{}] = {v}", self.pick(&["rsp - 0x10", "rsp - 0x14", "rsp - 0x18", "rsp - 0x14"])),
            9 => format!("mem16[rsp - 0x12] = ({v})[15:0]"),
            10 => format!("mem32[{}] = {v}", self.pick(&["rdi + 4", "rsi", "rdi + 6", "rcx"])),
            11 => format!("zf = {}", self.test()),
            12 => format!("mem64[rsp - 0x18] = sx64({v})"),
            _ => format!("rcx = mem64[{}]", self.pick(&["rsp - 0x18", "rdi", "rsp - 0x14"])),
        }
    }

    fn function(&mut self) -> String {
        let blocks = 1 + self.below(9);
        let mut out = String::new();
        let (mut behind, mut next) = (String::new(), blocks + 1);
        for b in 0..blocks {
            out += &format!("bb{b}:\n");
            for _ in 0..self.below(6) {
                out += &format!("  {}\n", self.statement());
            }
            let (x, y) = (self.below(blocks), self.below(blocks));
            out += &match self.below(9) {
                0 | 1 => format!("  goto bb{x}\n"),
                2 => {
                    // The slots lie above rsp then.
                    behind += &format!("bb{next}:\n  rsp = rsp + 0x28\n  goto bb{x}\n");
                    next += 1;
                    format!("  rsp = rsp - 0x28 call 0x4000 then bb{}\n", next - 1)
                }
                3 => format!("  switch zx64({} & 3) {{ 1: bb{x}, 3: bb{y}, else: bb{blocks} }}\n", self.value(1)),
                4 => format!("  goto bb{blocks}\n"),
                _ => format!("  if {} goto bb{x} else bb{y}\n", self.test()),
            };
        }
        out + &format!("bb{blocks}:\n  rsp = rbp + 8\n  ret mem64[rsp - 8]\n") + &behind
    }
}

/// The hash FNV-1a and the greatest common divisor as a compiler makes them. In the end each is one block that goes back
/// to itself, with the next values set before the test.
#[test]
fn loops_as_people_write_them() {
    let one = |f: &Function| {
        let o = simplify(f, &Options::default(), &mut Nobody).unwrap().function;
        same(f, &o);
        let round = |b: &Block| matches!(b.term, Some(Term::If(_, x, y)) if o.blocks[x] == *b || o.blocks[y] == *b);
        assert_eq!(o.blocks.iter().filter(|b| round(b)).count(), 1, "{o}");
        o.to_string()
    };
    let f = function(
        "bb0: rax = zx64(0x811c9dc5:32) if rsi[31:0] == 0 goto bb2 else bb1
         bb1: rcx = 0 goto bb3
         bb2: rsp = rsp + 8 ret mem64[rsp - 8]
         bb3: rdx = zx64(mem8[rdi + rcx]) rax = zx64((rax[31:0] ^ rdx[31:0]) * 0x1000193) rcx = rcx + 1
              if zx64(rsi[31:0]) == rcx goto bb2 else bb3",
    );
    let text = one(&f);
    assert!(text.contains(" + 1\n"), "{text}");
    let f = function(
        "bb0: rax = zx64(rdi[31:0]) if rsi[31:0] == 0 goto bb3 else bb1
         bb1: if rsi[31:0] == 0 goto bb4 else bb2
         bb2: rdx = zx64(rax[31:0] %u rsi[31:0]) rax = zx64(rsi[31:0]) rsi = rdx
              if rdx[31:0] == 0 goto bb3 else bb1
         bb3: rsp = rsp + 8 ret mem64[rsp - 8]
         bb4: trap 0",
    );
    // The divisor is never 0: neither at the start nor after a round that goes on.
    let text = one(&f);
    assert!(!text.contains("trap"), "{text}");
}

/// On Windows the 32 bytes above the return address belong to the callee; what lies higher stays.
#[test]
fn the_home_of_a_callee() {
    let mut f = function(
        "bb0: rsp = rsp - 0x38 mem64[rsp + 8] = rbx mem64[rsp + 0x20] = rsi call 0x10 then bb1
         bb1: rax = mem64[rsp + 8] + mem64[rsp + 0x20] rsp = rsp + 0x40 ret mem64[rsp - 8]",
    );
    let o = simplify(&f, &Options::default(), &mut Nobody).unwrap().function;
    same(&f, &o);
    assert!(!o.to_string().contains("mem64[rsp - 0x"), "{o}");
    f.abi = Abi::Windows;
    let o = simplify(&f, &Options::default(), &mut Nobody).map_or(f.clone(), |o| o.function);
    same(&f, &o);
    assert!(o.to_string().contains("rax = rsi + mem64[rsp + 8]"), "{o}");
}

/// Two values that change places in every round, and a third that both are made of.
#[test]
fn values_that_go_round() {
    let f = function(
        "bb0: rax = 1 rcx = 2 rdx = 3 goto bb1
         bb1: t0:64 = rcx rcx = rdx + rax rdx = t0:64 ^ rax rax = mem64[rdi] rdi = rdi + 8
              if rax != 0 goto bb1 else bb2
         bb2: rax = rcx * rdx rsp = rsp + 8 ret mem64[rsp - 8]",
    );
    same(&f, &simplify(&f, &Options::default(), &mut Nobody).map_or(f.clone(), |o| o.function));
}

/// Values of 32 and of 8 bits that lie in registers of 64.
#[test]
fn joins_have_the_width_of_their_values() {
    let f = function(
        "bb0: rax = zx64(rdi[31:0]) goto bb1
         bb1: rcx = rcx * 5 + 1 mem8[rsi] = rcx[7:0] rsi = rsi + 1 rax = zx64(rax[31:0] - 1)
              if rax != 0 goto bb1 else bb2
         bb2: rsp = rsp + 8 ret mem64[rsp - 8]",
    );
    let g = simplify(&f, &Options::default(), &mut Nobody).unwrap().function;
    same(&f, &g);
    let text = g.to_string();
    assert!(text.contains(":32 = rdi[31:0]") && text.contains(":8 = rcx[7:0]"), "{text}");
    assert!(text.contains(":8 * 5 + 1") && !text.contains("cat("), "{text}");
}

#[test]
fn random_functions() {
    let (mut shorter, mut inside) = (0, 0);
    for n in 0..1000u64 {
        let mut m = Maker { n: n << 32 };
        let mut f = function(&m.function());
        if n % 3 == 0 {
            f.abi = Abi::Windows;
        }
        // rbp keeps the rsp of the entry; the test gives it that value.
        f.blocks[0].stmts.insert(0, firefly_ir::Stmt::Set(Loc::Reg(5), firefly_ir::Expr::reg(RSP)));
        if let Some(g) = sweep(&f) {
            same(&f, &g);
        }
        if let Some(g) = local(&f) {
            same(&f, &g);
            let (before, after) = (size(&sweep(&f).unwrap_or(f.clone())), size(&g));
            assert!(after.nodes <= before.nodes && after.blocks <= before.blocks, "{before:?} {after:?}\n{f}\n{g}");
            inside += usize::from(after.nodes < before.nodes);
        }
        let options = Options { keep_stack_arguments: n % 2 == 0, ..Options::default() };
        let Some(o) = simplify(&f, &options, &mut Nobody) else { continue };
        same(&f, &o.function);
        shorter += usize::from(size(&o.function) < size(&f));
    }
    assert!(shorter > 750 && inside > 500, "{shorter} {inside}");
}

#[test]
fn arguments_on_the_stack() {
    let of = |body: &str| firefly_simplify::stack_arguments(&function(body));
    assert_eq!(of("bb0: rax = rdi ret mem64[rsp]"), Some(0));
    assert_eq!(of("bb0: rsp = rsp - 0x18 rax = zx64(mem32[rsp + 0x28]) rsp = rsp + 0x18 ret mem64[rsp]"), Some(12));
    // A tail call hands them on.
    assert_eq!(of("bb0: t0:64 = mem64[rsp] rsp = rsp + 8 call 0x10 then bb1 bb1: ret t0:64"), None);
    assert_eq!(of("bb0: rax = mem64[rsp + 8 + rdi] ret mem64[rsp]"), None);
}

/// Answers with what it is told, and keeps what it was asked.
struct Script(Vec<(String, String)>, bool);

impl firefly_simplify::Oracle for Script {
    fn always(&mut self, given: &[firefly_ir::Expr], c: &firefly_ir::Expr) -> Option<bool> {
        let given: Vec<String> = given.iter().map(ToString::to_string).collect();
        self.0.push((given.join(", "), c.to_string()));
        (self.1 && !given.is_empty()).then_some(true)
    }
}

#[test]
fn the_way_to_a_branch_is_told() {
    let f = function(
        "bb0: if rdi <u 5 goto bb1 else bb2
         bb1: t0:64 = rdi * rsi + rdi if t0:64 != 77 goto bb2 else bb3
         bb2: rax = 1 rsp = rsp + 8 ret mem64[rsp - 8]
         bb3: rax = 2 rsp = rsp + 8 ret mem64[rsp - 8]",
    );
    let mut s = Script(vec![], true);
    let o = simplify(&f, &Options::default(), &mut s).unwrap();
    assert!(s.0.contains(&("rdi <u 5".into(), "rdi + rsi * rdi != 0x4d".into())), "{:?}", s.0);
    assert!(o.patterns.contains(&Pattern::OpaquePredicate));
    assert_eq!(size(&o.function).blocks, 1);
}

#[test]
fn a_test_before_a_load_stays_before_it() {
    let f = function(
        "bb0: t0:32 = 0xffffffff if rdi <u 6 goto bb1 else bb2
         bb1: t0:32 = mem32[(rdi << 2) + 0x890] goto bb2
         bb2: rax = zx64(t0:32) rsp = rsp + 8 ret mem64[rsp - 8]",
    );
    let g = simplify(&f, &Options::default(), &mut Nobody).map_or(f, |o| o.function);
    let first = g.blocks[0].stmts.iter().map(ToString::to_string).collect::<String>();
    assert!(!first.contains("mem32"), "{g}");
}

/// What is read before a loop is not read in each round or after it instead.
#[test]
fn memory_is_read_when_the_function_reads_it() {
    let f = function(
        "bb0: t0:32 = mem32[rsi] t1:32 = mem32[rsi + 4] rax = 0 rcx = 0 goto bb1
         bb1: rax = rax + (zx64(t0:32) ^ rcx) rcx = rcx + 1 if rcx == zx64(rdx[31:0]) goto bb2 else bb1
         bb2: rax = rax ^ zx64(t1:32) rcx = mem64[rsi + 8] rax = rax + rcx rsp = rsp + 8 ret mem64[rsp - 8]",
    );
    let o = simplify(&f, &Options::default(), &mut Nobody).unwrap().function;
    same(&f, &o);
    let reads = |b: &Block| b.stmts.iter().map(ToString::to_string).filter(|s| s.contains("mem32[rsi")).count();
    assert_eq!((reads(&o.blocks[0]), o.to_string().matches("mem32[rsi").count()), (2, 2), "{o}");
    assert!(!o.blocks[0].stmts.iter().any(|s| s.to_string().contains("rsi + 8]")), "{o}");
}

/// What one of two callees left in the registers is in the same ones where the ways meet, and at the next call and at the
/// return. Nothing has to be copied for that. Where another call comes in between, a copy is needed.
#[test]
fn what_is_in_its_register_stays_there() {
    let f = function(
        "bb0: rsp = rsp - 8 if rdi[31:0] == 0 goto bb1 else bb2
         bb1: rcx = 1 call 0x2000 then bb3
         bb2: rcx = 2 call 0x3000 then bb3
         bb3: rdi = 3 rbx = rbx + 0 goto bb4
         bb4: call 0x4000 then bb5
         bb5: rsp = rsp + 0x10 ret mem64[rsp - 8]",
    );
    let o = simplify(&f, &Options::default(), &mut Nobody).unwrap().function;
    same(&f, &o);
    let text = o.to_string();
    assert!(o.blocks.len() == 5 && !text.contains("xmm") && !text.contains("t0"), "{o}");
    let f = function(
        "bb0: rsp = rsp - 8 if rdi[31:0] == 0 goto bb1 else bb2
         bb1: call 0x2000 then bb3
         bb2: call 0x3000 then bb3
         bb3: mem64[rsp] = rax rdi = 3 call 0x4000 then bb4
         bb4: rax = rax + mem64[rsp] rsp = rsp + 0x10 ret mem64[rsp - 8]",
    );
    let o = simplify(&f, &Options::default(), &mut Nobody).unwrap().function;
    same(&f, &o);
    assert!(o.blocks.len() == 5 && o.to_string().matches(" = rax\n").count() == 1, "{o}");
}

/// The names of temporaries that only one block uses mean nothing: a function with many blocks is no larger for them.
#[test]
fn many_small_blocks() {
    let mut body = String::from("bb0: t0:64 = rdi goto bb1\n");
    for b in 1..3000 {
        let n = 3 * b;
        body += &format!(
            "bb{b}: t{n}:64 = mem64[rsi + {}] t{}:64 = t{n}:64 ^ rdx t{}:64 = t{}:64 + 1 t0:64 = t0:64 + t{}:64
             if t{}:64 == 0 goto bb3000 else bb{}\n",
            8 * b,
            n + 1,
            n + 2,
            n + 1,
            n + 2,
            n + 1,
            b + 1
        );
    }
    let f = function(&(body + "bb3000: rax = t0:64 rsp = rsp + 8 ret mem64[rsp - 8]"));
    let start = std::time::Instant::now();
    let options = Options { time: std::time::Duration::from_secs(60), ..Options::default() };
    let o = simplify(&f, &options, &mut Nobody);
    println!("{} blocks in {:?}", f.blocks.len(), start.elapsed());
    same(&f, &o.unwrap().function);
}

/// What lies below rsp at a call belongs to the callee: the return address of a tail call is read before it.
#[test]
fn the_return_address_of_a_tail_call() {
    let f = function(
        "bb0: mem64[rsp - 8] = rbp rsp = rsp - 8 t0:64 = mem64[rsp] rsp = rsp + 8 rbp = t0:64
         t1:64 = mem64[rsp] rsp = rsp + 8 call 0x2000 then bb1 bb1: ret t1:64",
    );
    let o = simplify(&f, &Options::default(), &mut Nobody).unwrap();
    assert!(o.function.to_string().contains("then bb1\nbb1:\n  ret t0:64"), "{}", o.function);
}

/// A value that hangs on thousands of others is written in several statements: what comes after the simplifier goes down
/// into expressions on a small stack, and a text that is nested too deeply is not read again.
#[test]
fn a_long_way_to_a_value() {
    let steps = ["rax = mem64[rax + 8]", "rax = (rax * 3 ^ rsi) + 1", "xmm0 = xmm0 * 3 ^ xmm1"];
    for step in steps {
        for n in [150, 3000] {
            let f = function(&format!("bb0: rax = rdi {} ret mem64[rsp]", format!("{step} ").repeat(n)));
            let g = simplify(&f, &Options { mba: false, ..Options::default() }, &mut Nobody).unwrap().function;
            assert_eq!(parse(&g.to_string()).unwrap(), g, "{step}, {n} times");
            same(&f, &g);
        }
    }
}
