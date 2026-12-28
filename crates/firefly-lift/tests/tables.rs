//! Jumps through tables whose length the code does not tell, or only in a roundabout way. Where no check says how far the
//! index goes, the rows are read from the table itself, and every other index is a place that is not modelled.

mod emu;

use std::collections::BTreeSet;
use std::path::PathBuf;
use std::time::Instant;

use emu::{Emulator, Stop, bare, both};
use firefly_ir::{Abi, Loc, Term};
use firefly_lift::{Image, Lifted, Limits, Refusal, TRAP_HOLE, cfg, functions, lift};
use iced_x86::code_asm::*;

const BASE: u64 = 0x40_0000;
const RCX: u8 = 1;
const RSI: u8 = 6;
const RDI: u8 = 7;

/// What the reason says when no check was found, or when the index has more values than the table rows.
const UNKNOWN: &str = "the range of the index is not known";
const BEYOND: &str = "the index may go beyond its end";
const NEXT: &str = "up to one that does not lead to an instruction of this function";
const OTHER: &str = "up to the start of another table";
const PART: &str = "as many as a check of a part of the index lets through";
const MOST: &str = "which is the most that are read";
const FILE: &str = "up to the end that the file gives for it";

type Piece<'a> = &'a dyn Fn(&mut CodeAssembler) -> Result<(), IcedError>;
type Owned = Box<dyn Fn(&mut CodeAssembler) -> Result<(), IcedError>>;

/// Code as compilers made it, in hexadecimal.
fn bytes(text: &str) -> Vec<u8> {
    let digits: Vec<u8> = text.bytes().filter_map(|b| char::from(b).to_digit(16)).map(|d| d as u8).collect();
    digits.chunks(2).map(|d| d[0] << 4 | d[1]).collect()
}

/// Such code, and at the distance `callee` the function that it calls. It also goes there with a jump at its end.
fn raw(text: &str, callee: usize) -> Image {
    let mut all = bytes(text);
    assert!(all.len() <= callee);
    all.resize(callee, 0xcc);
    all.extend(assemble(
        &|a| {
            a.lea(eax, ptr(rdi * 8 + 3))?;
            a.ret()
        },
        BASE + callee as u64,
    ));
    Image::raw(&all, BASE, Abi::SysV).unwrap()
}

fn assemble(make: Piece, at: u64) -> Vec<u8> {
    let mut a = CodeAssembler::new(64).unwrap();
    make(&mut a).unwrap();
    a.assemble(at).unwrap()
}

/// Pieces of code and of data, each at its distance from `BASE`. Between them lies `int3`.
fn parts(list: &[(usize, Piece)]) -> Image {
    let mut all = Vec::new();
    for (at, make) in list {
        assert!(all.len() <= *at, "{:#x} bytes before {at:#x}", all.len());
        all.resize(*at, 0xcc);
        all.extend(assemble(make, BASE + *at as u64));
    }
    Image::raw(&all, BASE, Abi::SysV).unwrap()
}

/// `mov eax, n; ret`: where a case goes.
fn case(n: i32) -> impl Fn(&mut CodeAssembler) -> Result<(), IcedError> {
    move |a| {
        a.mov(eax, n)?;
        a.ret()
    }
}

/// Rows of 32 bits, from the table at `at` to these places.
fn offsets(at: usize, to: &[usize]) -> impl Fn(&mut CodeAssembler) -> Result<(), IcedError> + use<> {
    let rows: Vec<u32> = to.iter().map(|t| (*t as u32).wrapping_sub(at as u32)).collect();
    move |a| a.dd(&rows)
}

fn addresses(to: &[usize]) -> impl Fn(&mut CodeAssembler) -> Result<(), IcedError> + use<> {
    let rows: Vec<u64> = to.iter().map(|t| BASE + *t as u64).collect();
    move |a| a.dq(&rows)
}

/// A jump through the table at this distance from `BASE`, by the index in a register, which is lost behind the load.
fn through(a: &mut CodeAssembler, table: usize, index: AsmRegister64) -> Result<(), IcedError> {
    a.lea(r11, ptr(BASE + table as u64))?;
    a.movsxd(rax, dword_ptr(r11 + index * 4))?;
    a.mov(index, r11)?;
    a.add(rax, r11)?;
    a.jmp(rax)
}

fn with_holes() -> Limits {
    Limits { holes: true, ..Limits::default() }
}

fn strict(image: &Image, at: u64) -> Result<Lifted, Refusal> {
    lift(image, at, &Limits::default())
}

/// A switch of the lifted function: where each index leads, and whether any other one is a place that is not modelled.
#[derive(Debug, PartialEq)]
struct Switch {
    rows: Vec<(u64, u64)>,
    open: bool,
}

impl Switch {
    fn indices(&self) -> Vec<u64> {
        self.rows.iter().map(|r| r.0).collect()
    }
}

/// All of them, in the order of their blocks.
fn switches(l: &Lifted) -> Vec<Switch> {
    let blocks = &l.function.blocks;
    let find = |t: &Term| {
        let Term::Switch(_, rows, other) = t else { return None };
        let other = &blocks[*other];
        assert_eq!(other.term, Some(Term::Trap(TRAP_HOLE)));
        assert!(rows.windows(2).all(|w| w[0].0 < w[1].0), "each index once");
        let rows = rows.iter().map(|(k, to)| (*k, blocks[*to].addr.unwrap())).collect();
        // The one for an index that is impossible stands for no place of the program.
        Some(Switch { rows, open: other.addr.is_some() })
    };
    blocks.iter().filter_map(|b| b.term.as_ref().and_then(find)).collect()
}

/// Lifts a function whose tables have no known end. It has to be refused where nothing may be missing, and to name each
/// of these jumps with the reason.
fn lifted(image: &Image, at: u64, why: &[&str]) -> Lifted {
    let is_table = |reason: &str| reason.contains(UNKNOWN) || reason.contains(BEYOND);
    let r = strict(image, at).expect_err("something is missing");
    // It ends at the first of them, where not all is known yet, and so it does not say how many rows there are.
    assert!(is_table(&r.reason) && !r.reason.contains("rows"), "{r}");
    let l = lift(image, at, &with_holes()).unwrap();
    let reasons: Vec<&str> = l.holes.iter().map(|h| h.reason.as_str()).collect();
    assert_eq!(reasons.len(), why.len(), "{reasons:?}\n{}", l.function);
    for (r, w) in reasons.iter().zip(why) {
        assert!(is_table(r) && r.contains(w), "{r}: {w}");
    }
    let n = l.holes.len();
    let what = if n == 1 { "place that is".to_owned() } else { format!("{n} places that are") };
    let said = format!("The function does not come to the {what} not modelled.");
    assert!(l.assumptions.contains(&said), "{:?}", l.assumptions);
    assert!(l.assumptions.iter().any(|a| a.starts_with("Read-only memory")));
    // The graph for reading has the same rows.
    let c = cfg(image, at, &Limits::default()).unwrap();
    assert_eq!((c.holes.len(), &c.tables), (n, &l.tables));
    l
}

/// Runs the function with these values in registers from several states. Tells how that ended, the same from all of them.
fn run(image: &Image, l: &Lifted, values: &[(u8, u64)]) -> Stop {
    let mut ends = BTreeSet::new();
    for (seed, havoc) in (0..4).zip([0, u128::MAX].into_iter().cycle()) {
        let mut s = bare(seed);
        values.iter().for_each(|(r, v)| s.set(Loc::Reg(*r), u128::from(*v)));
        match both(&mut Emulator::new(image, havoc, 0), l, &s, 5000) {
            Ok(e) => ends.insert(format!("{e:?}")),
            Err(e) => panic!("{values:x?}, state {seed}: {e}\n{}", l.function),
        };
        if ends.len() > 1 {
            panic!("{values:x?}: {ends:?}\n{}", l.function);
        }
    }
    match ends.pop_first().unwrap().as_str() {
        "Back" => Stop::Back,
        "Hole" => Stop::Hole,
        e => panic!("{values:x?}: {e}\n{}", l.function),
    }
}

/// `switch (x & 7)` with a gap. The check is on a copy: `mov ecx, edi; and cl, 7; cmp cl, 6; ja; and edi, 7`.
const MASKED_BYTE: &str = "
    554889e5535089f389f980e107b84d00000080f906774183e707488d0d43000000486314b94801caffe289dfe88fef000083
    c005eb22bf6d000000eb05bf640000004883c4085b5de973ef00008d041b8d0480eb036bc32631d84883c4085b5dc30f1f00
    d9ffffffe9ffffffc6ffffffd2fffffff4fffffff1ffffffc6ffffff";

/// The same with 15, and the copy is in `al`.
const MASKED_BYTE_12: &str = "
    554889e5535089f389f8240f3c0b776983e70f488d056600000048630cb84801c1ffe189dfe8a60d010083c00531d84883c4
    085b5dc3bf76000000eb31bf6d000000eb2a89d8c1e00529d8ebe08d04db8d04c3ebd8bf64000000eb128d041b8d0480ebc9
    6bc334ebc4bf7f0000004883c4085b5de9570d0100b84d000000ebadd5ffffffdcffffffa3ffffffbdffffffc4ffffffa3ff
    ffffb6ffffffe4ffffffa3ffffffe9ffffffcdffffffa3ffffff";

/// Both are the same bits of the same value, so nothing is missing.
#[test]
fn a_check_of_a_copy() {
    for (code, callee, n) in [(MASKED_BYTE, 0xefc0, 7), (MASKED_BYTE_12, 0x10dd0, 12)] {
        let image = raw(code, callee);
        let l = strict(&image, BASE).unwrap();
        let s = switches(&l);
        assert_eq!((s.len(), s[0].indices(), s[0].open), (1, (0..n).collect(), false), "{}", l.function);
        for x in (0..64).chain([u64::MAX, 0x1234_5678_9abc_def3, 0xffff_ff06]) {
            assert_eq!(run(&image, &l, &[(RDI, x)]), Stop::Back);
        }
    }
}

/// `x & 7` minus 5, and then the check is `<= 8`: a part of the condition can never be true, so the other one is.
#[test]
fn a_check_of_which_one_half_cannot_hold() {
    let image = parts(&[
        (0, &|a| {
            let mut out = a.create_label();
            a.and(edi, 7)?;
            a.sub(edi, 5)?;
            a.cmp(edi, 8)?;
            a.ja(out)?;
            through(a, 0x80, rdi)?;
            a.set_label(&mut out)?;
            a.ret()
        }),
        (0x30, &case(20)),
        (0x38, &case(21)),
        (0x40, &case(22)),
        // The others are for an index that the check would let through.
        (0x80, &offsets(0x80, &[0x30, 0x38, 0x40, 0x30, 0x30, 0x30, 0x30, 0x30, 0x30])),
    ]);
    let l = strict(&image, BASE).unwrap();
    let s = switches(&l);
    assert_eq!((s.len(), s[0].indices(), s[0].open), (1, vec![0, 1, 2], false), "{}", l.function);
    for x in 0..40 {
        assert_eq!(run(&image, &l, &[(RDI, x)]), Stop::Back);
    }
    // Here it is the first part of `<= 5`: what is not below 5 can only be 5, and so there is only one row.
    let image = parts(&[
        (0, &|a| {
            let (mut out, mut on) = (a.create_label(), a.create_label());
            a.cmp(edi, 5)?;
            a.jb(out)?;
            a.cmp(edi, 5)?;
            a.jbe(on)?;
            a.set_label(&mut out)?;
            a.xor(eax, eax)?;
            a.ret()?;
            a.set_label(&mut on)?;
            a.mov(edi, edi)?;
            a.jmp(qword_ptr(rdi * 8 + (BASE + 0x80)))
        }),
        (0x40, &case(20)),
        (0x80, &addresses(&[0x100_0000; 5])),
        (0xa8, &addresses(&[0x40])),
    ]);
    let l = strict(&image, BASE).unwrap();
    assert!(switches(&l).is_empty() && l.function.to_string().contains("rax = 0x14"), "{}", l.function);
    for x in 0..12 {
        assert_eq!(run(&image, &l, &[(RDI, x)]), Stop::Back);
    }
}

/// `mov al, 3; sub al, r8b; and al, 7; cmp al, 6; ja; movzx eax, al` behind a loop: the block behind the check is seen a
/// first time before all of the ways to it are known, and then with another value in the upper part of the register.
const BEHIND_A_LOOP: &str = "
    4189d0b983ffffff4989f149c1e10748ba81808080808080804c89c848f7e248c1ea0789d0c1e00829c24401ca89f00fafc7
    39c27506450fb6d0eb3b89f0baabaaaaaa480fafd048c1ea218d045289f229c24c8d89c8df3eba4931f94931d14489c0c0e8
    030fb6c04831f04835ffffff7f4929c14531d2554889e541565341f6c001752e410fb6d8b0034428c024073c060f87c30000
    000fb6c0488d1517010000486304824801d0ffe04531d2e9f90000004863d789f883e0074869d2d34d62104989d349c1eb3f
    48c1fa264401da4531dbeb466666662e0f1f8400000000004531c04889f348c1e3054829f34883c3c2450fbff141c1e11045
    09ce4d63ce4909d941ffc3410fb6d8448d341b4183e6024539f30f836effffff4885c0742183f80174bc83f80375274589c2
    4180e2b8450fb6d2ebad662e0f1f8400000000004c89ceeb9e66662e0f1f840000000000468d144a41c1ea04eb8981f38000
    0000b883ffffff29f839c3b8581b0000480f42c8eb374889f9eb324c89d1eb2d48b9851e00803e0000804889f848f7e14889
    d048c1e81f4489d183c90131d2f7f189d149f7d94983c9104c29c9490fbec24831c85b415e5dc390f3ffffffa2fffffff2fe
    ffffbcffffffc1ffffffa2ffffffc6ffffff";

#[test]
fn a_check_of_a_byte_behind_a_loop() {
    let image = raw(BEHIND_A_LOOP, 0x1d4);
    let l = strict(&image, BASE).unwrap();
    let s = switches(&l);
    assert_eq!((s.len(), s[0].indices(), s[0].open), (1, (0..7).collect(), false), "{}", l.function);
    for x in 0..40 {
        for y in [0, 1, 7, 8, 0x8000_0003, u64::MAX] {
            assert_eq!(run(&image, &l, &[(2, x), (RSI, y)]), Stop::Back);
        }
    }
}

/// On two ways to a jump the lowest byte is checked in two ways, or on one of them not at all. Each time something else
/// is in the upper part.
#[test]
fn two_checks_of_a_byte_meet() {
    let table = 0x100;
    let cases: Vec<usize> = (0..12).map(|n| 0x80 + 8 * n).collect();
    let make = |second: Option<i32>| {
        let first = move |a: &mut CodeAssembler| {
            let (mut other, mut meet, mut out) = (a.create_label(), a.create_label(), a.create_label());
            a.test(rsi, rsi)?;
            a.je(other)?;
            a.mov(rax, 0x7700i64)?;
            a.mov(al, dil)?;
            a.cmp(al, 6)?;
            a.ja(out)?;
            a.jmp(meet)?;
            a.set_label(&mut other)?;
            a.mov(rax, -1i64)?;
            a.mov(al, dil)?;
            if let Some(n) = second {
                a.cmp(al, n)?;
                a.ja(out)?;
            }
            a.set_label(&mut meet)?;
            a.movzx(eax, al)?;
            a.lea(rdx, ptr(BASE + table as u64))?;
            a.movsxd(rax, dword_ptr(rdx + rax * 4))?;
            a.add(rax, rdx)?;
            a.jmp(rax)?;
            a.set_label(&mut out)?;
            a.xor(eax, eax)?;
            a.ret()
        };
        let mut all: Vec<(usize, Owned)> = vec![(0, Box::new(first))];
        for (n, at) in cases.iter().enumerate() {
            all.push((*at, Box::new(case(n as i32))));
        }
        all.push((table, Box::new(offsets(table, &cases))));
        let all: Vec<(usize, Piece)> = all.iter().map(|(at, p)| (*at, &**p as Piece)).collect();
        parts(&all)
    };
    let every = |image: &Image, l: &Lifted, to: u64| {
        for x in 0..to {
            for (y, high) in [(0, 0x5500), (1, 0)] {
                assert_eq!(run(image, l, &[(RDI, x | high), (RSI, y)]), Stop::Back, "{x} {y}");
            }
        }
    };
    // Of 6 and 9 only the larger one is right for both.
    for n in [9, 3] {
        let image = make(Some(n));
        let l = strict(&image, BASE).unwrap();
        let s = switches(&l);
        assert_eq!((s[0].indices(), s[0].open), ((0..=n.max(6) as u64).collect(), false), "{}", l.function);
        every(&image, &l, 256);
    }
    let image = make(None);
    let l = lifted(&image, BASE, &[NEXT]);
    // It is a byte, and more is not known.
    assert!(l.holes[0].reason.contains(BEYOND));
    assert_eq!(switches(&l)[0].indices(), (0..12).collect::<Vec<_>>());
    every(&image, &l, 7);
    assert_eq!(run(&image, &l, &[(RDI, 11), (RSI, 0)]), Stop::Back);
    assert_eq!(run(&image, &l, &[(RDI, 12), (RSI, 0)]), Stop::Hole);
}

/// `cmp al, 6; ja; jmp [table + rax * 4]`: clang relies on the caller, who has to extend the argument to the whole
/// register. The convention does not say so, and neither does the code.
const BYTE_OF_AN_ARGUMENT: &str = "
    554889e5535089f383fe01b8030000000f44c73c067732488d0d52000000486304814801c8ffe089dfe892f9000083c005eb
    24bf6d000000eb2bbf64000000eb248d041b8d0480eb0eb84d000000eb0789d8c1e00529d831d84883c4085b5dc3bf760000
    004883c4085b5de950f90000caffffffd1ffffffb7ffffffc3ffffffe0ffffffb7fffffff0ffffff";

/// The same with 16 bits.
const WORD_OF_AN_ARGUMENT: &str = "
    554889e5535089f383fe01b8030000000f44c76683f8067732488d0d54000000486304814801c8ffe089dfe860b4000083c0
    05eb24bf6d000000eb2bbf64000000eb248d041b8d0480eb0eb84d000000eb0789d8c1e00529d831d84883c4085b5dc3bf76
    0000004883c4085b5de91eb400006690c8ffffffcfffffffb5ffffffc1ffffffdeffffffb5ffffffeeffffff";

#[test]
fn a_check_of_a_part_of_the_index() {
    for (code, callee, upper) in [(BYTE_OF_AN_ARGUMENT, 0xf9c0, 0x100), (WORD_OF_AN_ARGUMENT, 0xb490, 0x1_0000)] {
        let image = raw(code, callee);
        let l = lifted(&image, BASE, &[PART]);
        let s = switches(&l);
        assert_eq!((s.len(), s[0].indices(), s[0].open), (1, (0..7).collect(), true), "{}", l.function);
        // The argument is the index if the second one is 1.
        for x in 0..40 {
            assert_eq!(run(&image, &l, &[(RDI, x), (RSI, 1)]), Stop::Back);
            // The upper half of the register is not looked at.
            assert_eq!(run(&image, &l, &[(RDI, x | 7 << 32), (RSI, 1)]), Stop::Back);
            // Nobody has extended this one: behind the check of the lowest bits it goes far beyond the table.
            let end = if x <= 6 { Stop::Hole } else { Stop::Back };
            assert_eq!(run(&image, &l, &[(RDI, x | upper), (RSI, 1)]), end, "{x:#x}");
            assert_eq!(run(&image, &l, &[(RDI, x | upper), (RSI, 2)]), Stop::Back);
        }
    }
}

/// `x % 9` as compilers calculate it, with a multiplication: nothing in the code says that this is less than 9.
const REMAINDER: &str = "
    554889e5535089f389f84869c0398ee33848c1e8218d04c029c7488d055300000048630cb84801c1ffe189dfe87f76000083
    c005eb32bf76000000eb15bf6d000000eb0e89d8c1e00529d8eb1bbf640000004883c4085b5de9537600008d041b8d0480eb
    036bc33431d84883c4085b5dc30f1f00d9ffffffe9ffffffb6ffffffc9ffffffd0ffffffb6ffffffc2fffffff1ffffffb6ff
    ffff";

/// `switch (f(x))`, where the compiler has seen that the function behind this one gives 0 to 4.
const RESULT: &str = "
    5389f3e84800000089c0488d0d27000000486304814801c8ffe0ffc3eb14f7d3eb1081f35a5a0000eb08c1fb03eb038d1c5b
    89d85bc36690e2fffffff7ffffffeafffffff2ffffffe6ffffff0f1f4000b80400000083ff28771db80300000083ff1e7713
    31c983ff0b0f93c183ff15b8020000000f42c1c3";

#[test]
fn no_check_at_all() {
    for (code, callee, n) in [(REMAINDER, 0x76b0, 9), (RESULT, 0x1000, 5)] {
        let image = raw(code, callee);
        let l = lifted(&image, BASE, &[NEXT]);
        let s = switches(&l);
        assert_eq!((s.len(), s[0].indices(), s[0].open), (1, (0..n).collect(), true), "{}", l.function);
        assert!(l.holes[0].reason.contains(&format!("{n} rows were read from the table itself")), "{}", l.holes[0]);
        // Whatever the argument is, the function never comes to the place that is not modelled.
        for x in (0..60).chain([u64::MAX, 0x8000_0000, 0x1234_5678_9abc_def3]) {
            assert_eq!(run(&image, &l, &[(RDI, x)]), Stop::Back, "{x:#x}");
        }
    }
}

/// The index lies in the frame while another function runs, which may change what is there as far as anybody can see.
#[test]
fn an_index_that_lay_on_the_stack() {
    let image = parts(&[
        (0, &|a| {
            a.sub(rsp, 0x18)?;
            a.and(edi, 3)?;
            a.mov(dword_ptr(rsp + 8), edi)?;
            a.call(BASE + 0x1000)?;
            a.mov(ecx, dword_ptr(rsp + 8))?;
            a.add(rsp, 0x18)?;
            through(a, 0x80, rcx)
        }),
        (0x50, &case(10)),
        (0x58, &case(11)),
        (0x60, &case(12)),
        (0x68, &case(13)),
        (0x80, &offsets(0x80, &[0x50, 0x58, 0x60, 0x68])),
    ]);
    let l = lifted(&image, BASE, &[NEXT]);
    assert_eq!(switches(&l)[0].indices(), [0, 1, 2, 3], "{}", l.function);
    for x in 0..9 {
        assert_eq!(run(&image, &l, &[(RDI, x)]), Stop::Back);
    }
}

/// The rows of the second table lead to places of the function also when they are counted from the first one. Only the
/// jump that goes through the second one, and is found later, shows where the first one ends.
#[test]
fn one_table_behind_the_other() {
    let (first, second) = (0x200, 0x20c);
    // 12 bytes in front of each case of the second table there is code, too: that is where the first one would lead.
    let slide: Piece = &|a| {
        for n in 0..4 {
            (0..15).try_for_each(|_| a.nop())?;
            case(30 + n)(a)?;
            (0..11).try_for_each(|_| a.nop())?;
        }
        Ok(())
    };
    let to = [0x10f, 0x12f, 0x14f, 0x16f];
    for check in [None, Some(3), Some(1)] {
        let next: Piece = &|a| {
            if let Some(n) = check {
                let mut on = a.create_label();
                a.cmp(rsi, n)?;
                a.jbe(on)?;
                a.xor(eax, eax)?;
                a.ret()?;
                a.set_label(&mut on)?;
            }
            through(a, second, rsi)
        };
        let image = parts(&[
            (0, &|a| through(a, first, rdi)),
            (0x20, &case(20)),
            (0x30, next),
            (0x60, &case(21)),
            (0x100, slide),
            (first, &offsets(first, &[0x20, 0x30, 0x60])),
            (second, &offsets(second, &to)),
        ]);
        let l = lifted(&image, BASE, if check.is_some() { &[OTHER] } else { &[OTHER, NEXT] });
        let s = switches(&l);
        let at =
            |list: &[usize]| list.iter().map(|t| BASE + *t as u64).enumerate().map(|(k, a)| (k as u64, a)).collect();
        let rows: [Vec<(u64, u64)>; 2] = [at(&[0x20, 0x30, 0x60]), at(&to[..check.map_or(4, |n| n as usize + 1)])];
        assert_eq!((&s[0].rows, s[0].open), (&rows[0], true), "{check:?}\n{}", l.function);
        assert_eq!((&s[1].rows, s[1].open), (&rows[1], check.is_none()), "{check:?}\n{}", l.function);
        for x in 0..9 {
            for y in 0..6 {
                let open = x > 2 || x == 1 && y > 3 && check.is_none();
                let want = if open { Stop::Hole } else { Stop::Back };
                assert_eq!(run(&image, &l, &[(RDI, x), (RSI, y)]), want, "{x} {y}");
            }
        }
    }
}

/// What only the rows behind a table led to is forgotten when it is known where the table ends. Here one of them comes to
/// a third jump, by a way on which nobody has checked the index of that, one to a call, and one to an instruction that is
/// not modelled.
#[test]
fn nothing_is_left_of_the_rows_behind_a_table() {
    let (first, second, third) = (0x100, 0x108, 0x140);
    let nops = |a: &mut CodeAssembler, n: usize| (0..n).try_for_each(|_| a.nop());
    let image = parts(&[
        (0, &|a| through(a, first, rdi)),
        (0x20, &case(20)),
        (0x30, &|a| {
            let mut out = a.create_label();
            a.cmp(rsi, 2)?;
            a.ja(out)?;
            a.lea(r11, ptr(BASE + second as u64))?;
            a.movsxd(rax, dword_ptr(r11 + rsi * 4))?;
            a.add(rax, r11)?;
            a.jmp(rax)?;
            a.set_label(&mut out)?;
            a.ret()
        }),
        (0x58, &case(21)),
        (0x60, &case(22)),
        (0x68, &case(23)),
        // The rows of the second table lead to 8 bytes behind these places, and to them if they are taken for more rows of
        // the first table.
        (0x80, &|a| {
            nops(a, 8)?;
            a.jmp(qword_ptr(rsi * 8 + (BASE as i32 + third)))
        }),
        (0xa0, &|a| {
            a.call(BASE + 0x180)?;
            nops(a, 3)?;
            case(24)(a)
        }),
        (0xc0, &|a| {
            a.cpuid()?;
            nops(a, 6)?;
            case(25)(a)
        }),
        (first, &offsets(first, &[0x20, 0x30])),
        (second, &offsets(second, &[0x88, 0xa8, 0xc8])),
        (third as usize, &addresses(&[0x58, 0x60, 0x68])),
        (0x180, &case(26)),
    ]);
    let l = lifted(&image, BASE, &[OTHER]);
    let s: Vec<_> = switches(&l).iter().map(|s| (s.indices(), s.open)).collect();
    assert_eq!(s, [(vec![0, 1], true), (vec![0, 1, 2], false), (vec![0, 1, 2], false)], "{}", l.function);
    assert!(l.calls.is_empty(), "{:?}", l.calls);
    for x in 0..5 {
        for y in 0..4 {
            assert_eq!(run(&image, &l, &[(RDI, x), (RSI, y)]), if x < 2 { Stop::Back } else { Stop::Hole }, "{x} {y}");
        }
    }
}

/// The same with addresses in the rows, which mean the same in whichever table they are.
#[test]
fn one_table_of_addresses_behind_the_other() {
    let (first, second) = (0x100, 0x118);
    let jump = |table: usize, index: AsmRegister64| {
        move |a: &mut CodeAssembler| {
            a.lea(rdx, ptr(BASE + table as u64))?;
            a.jmp(qword_ptr(rdx + index * 8))
        }
    };
    let image = parts(&[
        (0, &jump(first, rdi)),
        (0x20, &case(20)),
        (0x30, &jump(second, rsi)),
        (0x50, &case(21)),
        (0x60, &case(22)),
        (first, &addresses(&[0x20, 0x30, 0x50])),
        (second, &addresses(&[0x60, 0x50, 0x20, 0x20])),
    ]);
    let l = lifted(&image, BASE, &[OTHER, NEXT]);
    let s = switches(&l);
    assert_eq!([s[0].indices(), s[1].indices()], [vec![0, 1, 2], vec![0, 1, 2, 3]], "{}", l.function);
    for x in 0..8 {
        for y in 0..6 {
            let want = if x > 2 || x == 1 && y > 3 { Stop::Hole } else { Stop::Back };
            assert_eq!(run(&image, &l, &[(RDI, x), (RSI, y)]), want, "{x} {y}");
        }
    }
}

/// What lies behind the table looks like more rows, which lead to instructions of the function. The processor does not know
/// better either: with such an index it goes exactly there. Only a row that leads into the middle of an instruction, or to
/// where there is none, shows that this is no table any more.
#[test]
fn data_that_looks_like_rows() {
    for (last, n) in [(0x25, 6), (0x51, 5), (0x60, 5)] {
        let image = parts(&[
            (0, &|a| through(a, 0x80, rdi)),
            (0x20, &case(20)),
            (0x30, &case(21)),
            (0x40, &case(22)),
            // The place behind its first byte is `ret` once more.
            (0x50, &case(0xc3c3)),
            // `push es`, which 64-bit code does not have.
            (0x60, &|a| a.db(&[0x06])),
            (0x80, &offsets(0x80, &[0x20, 0x30, 0x40])),
            (0x8c, &offsets(0x80, &[0x50, 0x35, last])),
            (0x98, &|a| a.dd(&[0x7654_3210])),
        ]);
        let l = lifted(&image, BASE, &[NEXT]);
        assert_eq!(switches(&l)[0].indices(), (0..n).collect::<Vec<_>>());
        for x in 0..9 {
            assert_eq!(run(&image, &l, &[(RDI, x)]), if x < n { Stop::Back } else { Stop::Hole }, "{last:#x} {x}");
        }
    }
}

/// A byte in front of the jump, and one in front of each case, make another instruction out of the ones behind them for
/// everybody who reads one instruction after the other. If that is so of the jump it says nothing about the rows.
#[test]
fn code_that_is_made_to_confuse() {
    let junk: Piece = &|a| a.db(&[0xb8]);
    let jump: Piece = &|a| a.jmp(qword_ptr(rdx + rdi * 8));
    let (one, two) = (case(20), case(21));
    let head = |last: usize| {
        move |a: &mut CodeAssembler| {
            a.mov(edx, BASE as u32 + 0x100)?;
            a.jmp(BASE + last as u64)
        }
    };
    let table = addresses(&[0x40, 0x50]);
    let cases: [(usize, Piece); 5] = [(0x3f, junk), (0x40, &one), (0x4f, junk), (0x50, &two), (0x100, &table)];
    let image = |list: &[(usize, Piece)]| parts(&[list, &cases].concat());
    let confused = image(&[(0, &head(0x20)), (0x1f, junk), (0x20, jump)]);
    let l = lifted(&confused, BASE, &[NEXT]);
    assert_eq!(switches(&l)[0].indices(), [0, 1], "{}", l.function);
    let ends = [0, 1, 2].map(|x| run(&confused, &l, &[(RDI, x)]));
    assert_eq!(ends, [Stop::Back, Stop::Back, Stop::Hole]);
    // If the jump is an instruction like all others, so are its cases.
    let r = strict(&image(&[(0, &head(0x20)), (0x20, jump)]), BASE).unwrap_err();
    assert!(r.reason.contains("could not be found"), "{r}");
    // The index is known here, and so it is not asked where the rows lead to, not even if only some of them look wrong.
    let checked: Piece = &|a| {
        a.and(edi, 3)?;
        a.jmp(qword_ptr(rdx + rdi * 8))
    };
    let (three, four) = (case(22), case(23));
    let more: [(usize, Piece); 3] = [(0x60, &three), (0x70, &four), (0x100, &addresses(&[0x60, 0x70, 0x40, 0x50]))];
    let known = parts(&[&[(0, &head(0x20) as Piece), (0x20, checked)], &cases[..4], &more].concat());
    for l in [strict(&known, BASE).unwrap(), lift(&known, BASE, &with_holes()).unwrap()] {
        assert_eq!((switches(&l)[0].indices(), l.holes.len()), (vec![0, 1, 2, 3], 0), "{}", l.function);
        (0..8).for_each(|x| assert_eq!(run(&known, &l, &[(RDI, x)]), Stop::Back));
    }
}

/// The same table for two jumps. One of them has dealt with the index 0 before, so its first row is the second one, and
/// that is not the start of another table.
#[test]
fn one_table_for_two_jumps() {
    let image = parts(&[
        (0, &|a| {
            let mut other = a.create_label();
            a.test(rsi, rsi)?;
            a.je(other)?;
            through(a, 0x100, rdi)?;
            a.set_label(&mut other)?;
            let mut on = a.create_label();
            a.cmp(rdi, 1)?;
            a.jae(on)?;
            a.xor(eax, eax)?;
            a.ret()?;
            a.set_label(&mut on)?;
            through(a, 0x100, rdi)
        }),
        (0x80, &case(20)),
        (0x90, &case(21)),
        (0xa0, &case(22)),
        (0x100, &offsets(0x100, &[0x80, 0x90, 0xa0])),
    ]);
    let l = lifted(&image, BASE, &[NEXT, NEXT]);
    let s = switches(&l);
    assert_eq!([s[0].indices(), s[1].indices()], [vec![0, 1, 2], vec![1, 2]], "{}", l.function);
    for x in 0..6 {
        for y in 0..2 {
            assert_eq!(run(&image, &l, &[(RDI, x), (RSI, y)]), if x < 3 { Stop::Back } else { Stop::Hole });
        }
    }
}

/// The cases begin at 5, and the compiler has not made that a 0: the table is said to begin five rows before its first one.
#[test]
fn an_index_that_begins_later() {
    let image = parts(&[
        (0, &|a| {
            let mut on = a.create_label();
            a.cmp(rdi, 5)?;
            a.jae(on)?;
            a.xor(eax, eax)?;
            a.ret()?;
            a.set_label(&mut on)?;
            a.jmp(qword_ptr(rdi * 8 + (BASE + 0x100 - 5 * 8)))
        }),
        (0x20, &case(20)),
        (0x30, &case(21)),
        (0x40, &case(22)),
        (0x100, &addresses(&[0x20, 0x30, 0x40])),
    ]);
    let l = lifted(&image, BASE, &[NEXT]);
    assert_eq!(switches(&l)[0].indices(), [5, 6, 7], "{}", l.function);
    for x in 0..12 {
        assert_eq!(run(&image, &l, &[(RDI, x)]), if x < 8 { Stop::Back } else { Stop::Hole }, "{x}");
    }
}

/// A 32-bit address: `jmp [edi * 8 + table]`. Whoever looks at the whole register finds something else.
#[test]
fn an_index_of_32_bits() {
    let cases = [0x20, 0x30, 0x40];
    for check in [false, true] {
        let image = parts(&[
            (0, &|a| {
                if check {
                    let mut on = a.create_label();
                    a.cmp(edi, 2)?;
                    a.jbe(on)?;
                    a.ret()?;
                    a.set_label(&mut on)?;
                }
                a.jmp(qword_ptr(edi * 8 + (BASE as i32 + 0x100)))
            }),
            (0x20, &case(20)),
            (0x30, &case(21)),
            (0x40, &case(22)),
            (0x100, &addresses(&cases)),
        ]);
        let l = if check { strict(&image, BASE).unwrap() } else { lifted(&image, BASE, &[NEXT]) };
        assert_eq!(switches(&l)[0].indices(), [0, 1, 2], "{}", l.function);
        for x in 0..3 {
            assert_eq!(run(&image, &l, &[(RDI, x | 5 << 32)]), Stop::Back);
        }
        assert_eq!(run(&image, &l, &[(RDI, 3)]), if check { Stop::Back } else { Stop::Hole });
    }
}

/// Rows that lead to the start of this function or of others: that is a table of functions, and such a jump calls them.
#[test]
fn no_table_of_jumps() {
    for rows in [
        &[0, 0][..],
        // The second one leaves the function, so there is only one row that could be of a switch.
        &[0x20, 0],
        &[0x20, 0x20000],
        &[],
    ] {
        let image = parts(&[
            (0, &|a| through(a, 0x80, rdi)),
            (0x20, &case(20)),
            (0x80, &offsets(0x80, rows)),
            (0xc0, &case(1)),
        ]);
        let r = strict(&image, BASE).unwrap_err();
        assert!(r.reason.contains("could not be found"), "{rows:?}: {r}");
        let l = lift(&image, BASE, &with_holes()).unwrap();
        assert!(l.holes.len() == 1 && l.holes[0].reason.contains("could not be found"), "{rows:?}");
        assert!(l.tables.is_empty() && switches(&l).is_empty());
    }
}

/// A table of thousands of rows. Only so many are read as a known range may have.
#[test]
fn a_table_that_does_not_end() {
    let rows: Vec<usize> = (0..5000).map(|n| 0x20 + 0x10 * (n % 3)).collect();
    let image = parts(&[
        (0, &|a| through(a, 0x80, rdi)),
        (0x20, &case(20)),
        (0x30, &case(21)),
        (0x40, &case(22)),
        (0x80, &offsets(0x80, &rows)),
    ]);
    let l = lifted(&image, BASE, &[MOST]);
    assert_eq!(switches(&l)[0].indices(), (0..1024).collect::<Vec<_>>());
    for (x, want) in [(0, Stop::Back), (1023, Stop::Back), (1024, Stop::Hole), (4999, Stop::Hole), (5000, Stop::Hole)] {
        assert_eq!(run(&image, &l, &[(RDI, x)]), want, "{x}");
    }
}

/// Where the row was loaded in another block than the jump, nothing is read: that block may come to know something else
/// later, and nobody would look at the jump again.
#[test]
fn a_row_from_another_block() {
    let image = parts(&[
        (0, &|a| {
            let (mut next, mut on) = (a.create_label(), a.create_label());
            a.mov(rax, qword_ptr(rdi * 8 + (BASE + 0x100)))?;
            a.test(rsi, rsi)?;
            a.je(on)?;
            a.jmp(next)?;
            a.set_label(&mut next)?;
            a.inc(rsi)?;
            a.set_label(&mut on)?;
            a.jmp(rax)
        }),
        (0x40, &case(20)),
        (0x50, &case(21)),
        (0x100, &addresses(&[0x40, 0x50])),
    ]);
    assert!(strict(&image, BASE).unwrap_err().reason.contains("could not be found"));
    let l = lift(&image, BASE, &with_holes()).unwrap();
    assert!(l.tables.is_empty() && l.holes.len() == 1);
}

/// If reading the rows leads to more than the limits allow, the function is lifted without them.
#[test]
fn more_than_the_limits() {
    let cases: Vec<usize> = (0..40).map(|n| 0x100 + 8 * n).collect();
    let all: Vec<_> = cases.iter().enumerate().map(|(n, at)| (*at, case(n as i32))).collect();
    let head: Piece = &|a| {
        let mut on = a.create_label();
        a.test(rsi, rsi)?;
        a.je(on)?;
        a.mov(eax, 99)?;
        a.ret()?;
        a.set_label(&mut on)?;
        through(a, 0x300, rdi)
    };
    let table = offsets(0x300, &cases);
    let mut list: Vec<(usize, Piece)> = vec![(0, head)];
    list.extend(all.iter().map(|(at, c)| (*at, c as Piece)));
    list.push((0x300, &table));
    let image = parts(&list);
    let limits = |blocks| Limits { blocks, ..with_holes() };
    let l = lift(&image, BASE, &limits(100)).unwrap();
    assert_eq!(switches(&l)[0].indices().len(), 40);
    let l = lift(&image, BASE, &limits(20)).unwrap();
    assert!(switches(&l).is_empty() && l.holes[0].reason.contains("could not be found"), "{:?}", l.holes);
    assert_eq!(run(&image, &l, &[(RSI, 1)]), Stop::Back);
    assert_eq!(run(&image, &l, &[(RSI, 0), (RDI, 3)]), Stop::Hole);
    assert!(cfg(&image, BASE, &limits(20)).unwrap().tables.is_empty());
}

/// Tables in which every row leads to another place, and from each of these places it goes on to a jump through the next
/// table.
#[test]
fn tables_that_lead_everywhere() {
    let (code, tables) = (0x1000, 8);
    let mut all = vec![0x90; code];
    let mut places = BTreeSet::from_iter(1..code);
    for n in 0..tables {
        let at = 100 * n + 17 * (n % 5);
        let next: Piece = &|a| {
            a.mov(rcx, rdi)?;
            through(a, code + 4096 * n, rcx)
        };
        let piece = assemble(next, BASE + at as u64);
        all[at..at + piece.len()].copy_from_slice(&piece);
        // Every other byte is an instruction.
        (at + 1..at + piece.len()).for_each(|inside| assert!(places.remove(&inside)));
    }
    let places = Vec::from_iter(places);
    let mut x = 0x2545_f491u32;
    for n in 0..tables {
        for _ in 0..1024 {
            x ^= x << 13;
            x ^= x >> 17;
            x ^= x << 5;
            let to = places[x as usize % places.len()];
            all.extend((to as u32).wrapping_sub((code + 4096 * n) as u32).to_le_bytes());
        }
    }
    let image = Image::raw(&all, BASE, Abi::SysV).unwrap();
    let begin = Instant::now();
    // Either all of it or, if that is too much, without the tables.
    let l = lift(&image, BASE, &with_holes()).unwrap();
    let c = cfg(&image, BASE, &Limits::default()).unwrap();
    let time = begin.elapsed();
    println!("{} and {} tables, {} blocks, {time:?}", l.tables.len(), c.tables.len(), l.function.blocks.len());
    assert!(time.as_secs() < 60, "{time:?}");
}

/// A jump through a table to so many places, of which each changes another one of so many values on the stack and goes
/// back to the jump. Whatever is learned at one of them, all of them have to be looked at again.
fn spider(places: usize, values: i32, check: bool) -> Image {
    let (table, setup) = (0x20000, 0x10000);
    let at: Vec<usize> = (0..places).map(|n| 0x40 + 32 * n).collect();
    let mut list: Vec<(usize, Owned)> = Vec::new();
    list.push((0, Box::new(move |a| a.jmp(BASE + setup as u64))));
    list.push((
        8,
        Box::new(move |a| {
            a.mov(rcx, rdi)?;
            if check {
                a.and(ecx, places as i32 - 1)?;
            }
            through(a, table, rcx)
        }),
    ));
    for (n, at) in at.iter().enumerate() {
        list.push((
            *at,
            Box::new(move |a| {
                a.add(qword_ptr(rsp - 8 * (n as i32 % values) - 8), 1)?;
                a.inc(rdi)?;
                a.jmp(BASE + 8)
            }),
        ));
    }
    list.push((
        setup,
        Box::new(move |a| {
            (0..values).try_for_each(|k| a.mov(qword_ptr(rsp - 8 * k - 8), k))?;
            a.jmp(BASE + 8)
        }),
    ));
    list.push((table, Box::new(offsets(table, &at))));
    let list: Vec<(usize, Piece)> = list.iter().map(|(at, p)| (*at, &**p as Piece)).collect();
    parts(&list)
}

/// Time and memory have a limit, whatever a file does. Without a check of the index the function is explored again without
/// the rows, and that is little.
#[test]
fn a_table_that_costs_too_much() {
    let less = Limits { steps: 500_000, ..with_holes() };
    for (places, values, limits, why) in [
        (1024, 4000, with_holes(), "too many values to remember"),
        (1024, 100, less.clone(), "too much work"),
        (16, 4000, less, "too much work"),
    ] {
        for check in [false, true] {
            let image = spider(places, values, check);
            let begin = Instant::now();
            let l = lift(&image, BASE, &limits);
            let time = begin.elapsed();
            println!("{places} places, {values} values: {time:?}");
            assert!(time.as_secs() < 60, "{time:?}");
            if check {
                let r = l.unwrap_err();
                assert!(r.reason.contains(why), "{places} {values}: {r}");
            } else {
                assert!(l.unwrap().tables.is_empty());
            }
        }
    }
}

fn sample(name: &str) -> Vec<u8> {
    std::fs::read(PathBuf::from(concat!(env!("CARGO_MANIFEST_DIR"), "/../../corpus/bin")).join(name)).unwrap()
}

/// The programs with `switch (kind)`: the file, where in it that function and its check are, and what the first argument
/// is in.
fn programs() -> Vec<(&'static str, Vec<u8>, usize, usize, u8)> {
    [("plain-O2.elf", RDI, "83ff0677"), ("plain-O2.exe", RCX, "83f90677"), ("plain-O2.macho", RDI, "83ff0677")]
        .into_iter()
        .map(|(name, index, check)| {
            let (data, check) = (sample(name), bytes(check));
            let at: Vec<usize> = (0..data.len()).filter(|i| data[*i..].starts_with(&check)).collect();
            assert_eq!(at.len(), 1, "{name}");
            let image = Image::parse(&data).unwrap();
            let addr = image.addr_of(at[0] as u64).unwrap();
            let start = functions(&image).into_iter().map(|f| f.addr).filter(|a| *a <= addr).max().unwrap();
            assert!(addr - start < 8, "{name}");
            (name, data, at[0] - (addr - start) as usize, at[0], index)
        })
        .collect()
}

/// Files of all three kinds: `cmp edi, 6; ja` becomes a check that lets everything through.
#[test]
fn rows_of_offsets_in_files() {
    for (name, mut data, at, check, index) in programs() {
        let before = Image::parse(&data).unwrap();
        let addr = before.addr_of(at as u64).unwrap();
        let old = strict(&before, addr).unwrap();
        data[check + 2] = 0xff;
        let image = Image::parse(&data).unwrap();
        // The file for macOS says where its tables are.
        let l = lifted(&image, addr, &[if name.ends_with("macho") { FILE } else { NEXT }]);
        assert_eq!(
            (switches(&l)[0].indices(), &l.tables[0].targets),
            ((0..7).collect(), &old.tables[0].targets),
            "{name}"
        );
        for x in 0..12 {
            assert_eq!(run(&image, &l, &[(index, x)]), if x < 7 { Stop::Back } else { Stop::Hole }, "{name} {x}");
        }
    }
}

/// Two tables behind each other of which only the file says that they are two.
#[test]
fn the_file_knows_another_table() {
    let (_, mut data, at, check, _) = programs().pop().unwrap();
    data[check + 2] = 0xff;
    let u32_at = |d: &[u8], at: usize| u32::from_le_bytes(d[at..at + 4].try_into().unwrap());
    let list = [0x29u32.to_le_bytes(), 16u32.to_le_bytes()].concat();
    let command = data.windows(8).position(|w| w == list).unwrap();
    // One entry: offset, length and kind. Two of them in place of a text.
    let old = u32_at(&data, command + 8) as usize;
    let (table, kind) = (u32_at(&data, old), [4, 0]);
    let new = data.windows(9).position(|w| w == b"The quick").unwrap();
    let entry = |from: u32, len: u16| [&from.to_le_bytes()[..], &len.to_le_bytes(), &kind].concat();
    data[new..new + 16].copy_from_slice(&[entry(table, 12), entry(table + 12, 16)].concat());
    data[command + 8..command + 12].copy_from_slice(&(new as u32).to_le_bytes());
    data[command + 12..command + 16].copy_from_slice(&16u32.to_le_bytes());
    let image = Image::parse(&data).unwrap();
    let l = lifted(&image, image.addr_of(at as u64).unwrap(), &[OTHER]);
    assert_eq!(switches(&l)[0].indices(), [0, 1, 2]);
}

/// The same files with a function of ours in this place: its table has addresses of 64 bits.
#[test]
fn rows_of_addresses_in_files() {
    for (name, data, at, _, index) in programs() {
        let before = Image::parse(&data).unwrap();
        let addr = before.addr_of(at as u64).unwrap();
        let register = if index == RCX { rcx } else { rdi };
        // Read-only data that is long enough: a text.
        let text = data.windows(9).position(|w| w == b"The quick").unwrap() & !7;
        let table = before.addr_of(text as u64).unwrap();
        let code = assemble(
            &|a| {
                a.mov(rdx, table)?;
                a.jmp(qword_ptr(rdx + register * 8))?;
                (0..3).try_for_each(|n| case(40 + n)(a))
            },
            addr,
        );
        let first = code.len() as u64 - 18;
        let write = |rows: &[u64]| {
            let mut d = data.clone();
            d[at..at + code.len()].copy_from_slice(&code);
            for (n, r) in rows.iter().enumerate() {
                d[text + 8 * n..][..8].copy_from_slice(&r.to_le_bytes());
            }
            Image::parse(&d).unwrap()
        };
        let image = write(&[addr + first, addr + first + 6, addr + first + 12, 0]);
        let l = lifted(&image, addr, &[NEXT]);
        assert_eq!(switches(&l)[0].rows, [0, 1, 2].map(|k| (k, addr + first + 6 * k)), "{name}");
        for x in 0..5 {
            assert_eq!(run(&image, &l, &[(index, x)]), if x < 3 { Stop::Back } else { Stop::Hole }, "{name} {x}");
        }
        // The third row leads to another function or into it, which nobody takes for a part of this one.
        let blocks = |at: u64| strict(&image, at).ok().map(|l| l.function.blocks.iter().filter_map(|b| b.addr).max());
        let others = functions(&image).into_iter().filter(|f| f.addr != addr && !f.stub);
        let (other, inside) =
            others.filter_map(|f| Some((f.addr, blocks(f.addr)??))).find(|(other, inside)| inside > other).unwrap();
        for to in [other, inside] {
            let image = write(&[addr + first, addr + first + 6, to, addr + first]);
            let l = lifted(&image, addr, &[NEXT]);
            assert_eq!(switches(&l)[0].indices(), [0, 1], "{name}");
        }
    }
}

/// The index has eight values and the table three rows, as with a `match` in Rust over a byte from memory: that the others
/// never come is known only to the compiler. What lies behind the table leads into another function.
#[test]
fn an_index_with_more_values_than_rows() {
    // The program for Windows is stripped and has no table that would tell where another function begins.
    for (name, data, at, _, index) in programs().into_iter().filter(|p| p.4 == RDI) {
        let before = Image::parse(&data).unwrap();
        let addr = before.addr_of(at as u64).unwrap();
        let text = data.windows(9).position(|w| w == b"The quick").unwrap() & !7;
        let table = before.addr_of(text as u64).unwrap();
        let other = functions(&before).into_iter().map(|f| f.addr).filter(|a| *a > addr).min().unwrap();
        let code = assemble(
            &|a| {
                a.and(rdi, 7)?;
                a.mov(rdx, table)?;
                a.movsxd(rax, dword_ptr(rdx + rdi * 4))?;
                a.add(rax, rdx)?;
                a.jmp(rax)?;
                (0..3).try_for_each(|n| case(40 + n)(a))
            },
            addr,
        );
        assert!(code.len() as u64 <= other - addr);
        let first = addr + code.len() as u64 - 18;
        let write = |to: u64| {
            let mut d = data.clone();
            d[at..at + code.len()].copy_from_slice(&code);
            // Its second byte is `ret`, too.
            d[at + (other - addr) as usize..][..6].copy_from_slice(&assemble(&case(0xc3c3), other));
            let rows = [first, first + 6, first + 12, to, to, to, to, to];
            for (n, r) in rows.iter().enumerate() {
                d[text + 4 * n..][..4].copy_from_slice(&(r.wrapping_sub(table) as u32).to_le_bytes());
            }
            Image::parse(&d).unwrap()
        };
        let every = |image: &Image, l: &Lifted, end: Stop| {
            for x in 0..24 {
                assert_eq!(run(image, l, &[(index, x)]), if x % 8 < 3 { Stop::Back } else { end }, "{name} {x}");
            }
        };
        let image = write(other + 1);
        let l = lift(&image, addr, &with_holes()).unwrap();
        let rows = [0, 1, 2].map(|k| (k, first + 6 * k)).to_vec();
        assert_eq!(switches(&l), [Switch { rows, open: true }], "{name}");
        let reason = format!("{BEYOND}: 3 rows were read from the table itself, {NEXT}");
        assert!(l.holes.len() == 1 && l.holes[0].reason.contains(&reason), "{:?}", l.holes);
        every(&image, &l, Stop::Hole);
        // Where nothing may be missing each of the values has its place, also one that never comes.
        let l = strict(&image, addr).unwrap();
        assert_eq!((switches(&l)[0].indices(), switches(&l)[0].open), ((0..8).collect(), false), "{name}");
        every(&image, &l, Stop::Back);
        // Compilers do put a part of a function elsewhere. All rows lead to instructions, so all of them are rows.
        let image = write(other + 5);
        let l = lift(&image, addr, &with_holes()).unwrap();
        assert_eq!((switches(&l)[0].indices(), switches(&l)[0].open), ((0..8).collect(), false), "{name}");
        every(&image, &l, Stop::Back);
    }
}

/// A table that the program can write to: what is in the file is not what the jump finds.
#[test]
fn a_table_in_writable_memory() {
    let data = sample("suspect.macho");
    let image = Image::parse(&data).unwrap();
    let section = |n: &str| image.sections.iter().find(|s| s.name == n).unwrap();
    let (code, there) = (section("__text"), section("__data"));
    let mut d = data.clone();
    let make = |a: &mut CodeAssembler| {
        a.mov(rdx, there.addr)?;
        a.jmp(qword_ptr(rdx + rdi * 8))?;
        (0..2).try_for_each(|n| case(40 + n)(a))
    };
    let new = assemble(&make, code.addr);
    d[code.offset as usize..][..new.len()].copy_from_slice(&new);
    let first = code.addr + new.len() as u64 - 12;
    for (n, r) in [first, first + 6].into_iter().enumerate() {
        d[there.offset as usize + 8 * n..][..8].copy_from_slice(&r.to_le_bytes());
    }
    let r = strict(&Image::parse(&d).unwrap(), code.addr).unwrap_err();
    assert!(r.reason.contains("could not be found"), "{r}");
}
