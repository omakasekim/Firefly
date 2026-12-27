//! Whole functions: what the lifter makes of them does the same as their instructions one by one.

mod emu;

use emu::{Emulator, Stop, both, start};
use firefly_ir::{Abi, Loc, Term, interp};
use firefly_lift::{Image, Lifted, Limits, lift};
use iced_x86::code_asm::*;

const BASE: u64 = 0x40_0000;

fn code(make: impl Fn(&mut CodeAssembler) -> Result<(), IcedError>) -> Image {
    let mut a = CodeAssembler::new(64).unwrap();
    make(&mut a).unwrap();
    Image::raw(&a.assemble(BASE).unwrap(), BASE, Abi::SysV).unwrap()
}

fn lifted(image: &Image) -> Lifted {
    lift(image, BASE, &Limits::default()).unwrap_or_else(|r| panic!("{r:?}"))
}

/// Runs it with many states; at least one must come back.
fn same(image: &Image) -> Lifted {
    let l = lifted(image);
    let mut emu = Emulator::new(image, 0, 0);
    let mut back = 0;
    for seed in 0..400 {
        match both(&mut emu, &l, &start(image, seed), 5000) {
            Ok(Stop::Back) => back += 1,
            Ok(Stop::Trap(_)) => {}
            Ok(e) => panic!("{e:?}\n{}", l.function),
            Err(e) => panic!("state {seed}: {e}\n{}", l.function),
        }
    }
    assert!(back > 0);
    l
}

fn refused(image: &Image, why: &str) {
    match lift(image, BASE, &Limits::default()) {
        Ok(l) => panic!("lifted:\n{}", l.function),
        Err(r) => assert!(r.reason.contains(why), "{r:?}"),
    }
}

fn switches(l: &Lifted) -> Vec<(String, Vec<u64>)> {
    let terms = l.function.blocks.iter().filter_map(|b| b.term.as_ref());
    terms
        .filter_map(|t| match t {
            Term::Switch(e, c, _) => Some((e.to_string(), c.iter().map(|c| c.0).collect())),
            _ => None,
        })
        .collect()
}

/// A jump to nowhere known inside of a loop: the graph is a part and says so, and there is no lifted function.
#[test]
fn a_part_of_a_graph_names_its_hole() {
    // push rbx; xor eax, eax; cmp eax, 5; je out; mov rcx, [rdi]; jmp rcx; out: ret; pop rbx; ret
    // With rbx on the stack the jump cannot be a tail call.
    let code = [0x53, 0x31, 0xc0, 0x83, 0xf8, 0x05, 0x74, 0x05, 0x48, 0x8b, 0x0f, 0xff, 0xe1, 0xc3, 0x5b, 0xc3];
    let image = Image::raw(&code, 0x1000, firefly_ir::Abi::SysV).unwrap();
    assert_eq!(firefly_lift::cfg(&image, 0x1000, &Limits::default()).unwrap().holes[0].addr, 0x100b);
    assert_eq!(lift(&image, 0x1000, &Limits::default()).unwrap_err().addr, 0x100b);
}

/// Four cases and a table of 64-bit addresses.
#[test]
fn table_of_addresses() {
    let image = code(|a| {
        let (mut table, mut out) = (a.create_label(), a.create_label());
        let mut cases = [a.create_label(), a.create_label(), a.create_label(), a.create_label()];
        a.cmp(edi, 3)?;
        a.ja(out)?;
        a.mov(edi, edi)?;
        a.lea(rdx, ptr(table))?;
        a.jmp(qword_ptr(rdx + rdi * 8))?;
        for (n, c) in cases.iter_mut().enumerate() {
            a.set_label(c)?;
            a.mov(eax, 10 + n as i32)?;
            a.ret()?;
        }
        a.set_label(&mut out)?;
        a.xor(eax, eax)?;
        a.ret()?;
        a.set_label(&mut table)?;
        // The labels are at known places: 7 instructions before, 6 bytes for each case.
        let first = BASE + 3 + 2 + 2 + 7 + 3;
        a.dq(&[first, first + 6, first + 12, first + 18])?;
        Ok(())
    });
    let l = same(&image);
    let s = switches(&l);
    assert_eq!(s.len(), 1, "{}", l.function);
    assert_eq!(s[0].1, [0, 1, 2, 3], "over the index:\n{}", l.function);
}

/// Offsets of 32 bits, reached through a table of bytes, as compilers write it for sparse cases.
#[test]
fn table_of_offsets_behind_a_table_of_bytes() {
    let image = code(|a| {
        let (mut table, mut bytes, mut out) = (a.create_label(), a.create_label(), a.create_label());
        a.cmp(edi, 5)?;
        a.ja(out)?;
        a.mov(edi, edi)?;
        a.lea(rdx, ptr(bytes))?;
        a.movzx(eax, byte_ptr(rdx + rdi))?;
        a.lea(rdx, ptr(table))?;
        a.movsxd(rax, dword_ptr(rdx + rax * 4))?;
        a.add(rax, rdx)?;
        a.jmp(rax)?;
        for n in 0..3 {
            a.mov(eax, 10 + n)?;
            a.ret()?;
        }
        a.set_label(&mut out)?;
        a.xor(eax, eax)?;
        a.ret()?;
        a.set_label(&mut table)?;
        a.dd(&[-21i32, -15, -9].map(|n| n as u32))?;
        a.set_label(&mut bytes)?;
        a.db(&[2, 0, 1, 1, 0, 2])?;
        Ok(())
    });
    let l = same(&image);
    let s = switches(&l);
    assert_eq!(s.len(), 1);
    assert_eq!(s[0].1, [0, 1, 2, 3, 4, 5], "over the first index:\n{}", l.function);
}

/// The target is loaded in one round of a loop and used in a later one, when the index is a different one already.
#[test]
fn target_from_an_earlier_round() {
    let image = code(|a| {
        let (mut table, mut again, mut go) = (a.create_label(), a.create_label(), a.create_label());
        let mut one = a.create_label();
        a.and(edi, 1)?;
        a.xor(ecx, ecx)?;
        a.lea(rdx, ptr(table))?;
        a.lea(r8, ptr(one))?;
        a.set_label(&mut again)?;
        a.mov(r9, r8)?;
        a.mov(r8, qword_ptr(rdx + rdi * 8))?;
        a.xor(edi, 1)?;
        a.inc(ecx)?;
        a.cmp(ecx, 3)?;
        a.jb(again)?;
        a.set_label(&mut go)?;
        a.jmp(r9)?;
        a.set_label(&mut one)?;
        a.mov(eax, 10)?;
        a.ret()?;
        a.mov(eax, 11)?;
        a.ret()?;
        a.set_label(&mut table)?;
        let first = BASE + 3 + 2 + 7 + 7 + 3 + 4 + 3 + 2 + 3 + 2 + 3;
        a.dq(&[first, first + 6])?;
        Ok(())
    });
    same(&image);
}

/// The same load runs again between the load of the target and the jump.
#[test]
fn index_changes_before_the_jump() {
    let image = code(|a| {
        let (mut table, mut again) = (a.create_label(), a.create_label());
        a.and(edi, 1)?;
        a.lea(rdx, ptr(table))?;
        a.mov(r8, qword_ptr(rdx + rdi * 8))?;
        a.mov(ecx, 2)?;
        a.set_label(&mut again)?;
        a.xor(edi, 1)?;
        a.mov(rax, qword_ptr(rdx + rdi * 8))?;
        a.dec(ecx)?;
        a.jne(again)?;
        a.xor(edi, edi)?;
        a.jmp(r8)?;
        a.mov(eax, 10)?;
        a.ret()?;
        a.mov(eax, 11)?;
        a.ret()?;
        a.set_label(&mut table)?;
        let first = BASE + 3 + 7 + 4 + 5 + 3 + 4 + 2 + 2 + 2 + 3;
        a.dq(&[first, first + 6])?;
        Ok(())
    });
    let l = same(&image);
    assert_eq!(switches(&l)[0].1, [0, 1]);
}

/// The index has no bound: the jump may go anywhere.
#[test]
fn table_without_a_bound() {
    refused(
        &code(|a| {
            let mut table = a.create_label();
            a.lea(rdx, ptr(table))?;
            a.jmp(qword_ptr(rdx + rdi * 8))?;
            a.set_label(&mut table)?;
            a.dq(&[BASE, BASE])?;
            Ok(())
        }),
        "could not be found",
    );
}

/// The bound is checked, but on another register.
#[test]
fn bound_of_something_else() {
    refused(
        &code(|a| {
            let (mut table, mut out) = (a.create_label(), a.create_label());
            a.cmp(esi, 1)?;
            a.ja(out)?;
            a.mov(edi, edi)?;
            a.lea(rdx, ptr(table))?;
            a.jmp(qword_ptr(rdx + rdi * 8))?;
            a.set_label(&mut out)?;
            a.ret()?;
            a.set_label(&mut table)?;
            a.dq(&[BASE, BASE])?;
            Ok(())
        }),
        "could not be found",
    );
}

#[test]
fn push_and_return() {
    let l = same(&code(|a| {
        let mut to = a.create_label();
        a.lea(rax, ptr(to))?;
        a.push(rax)?;
        a.xor(rax, rdi)?;
        a.ret()?;
        a.db(&[0xe8, 0xff])?;
        a.set_label(&mut to)?;
        a.mov(rax, rdi)?;
        a.ret()?;
        Ok(())
    }));
    assert_eq!(l.function.blocks.iter().filter(|b| matches!(b.term, Some(Term::Ret(_)))).count(), 1);
}

/// The return address is changed in place: this does not return to the caller.
#[test]
fn return_address_plus_one() {
    refused(
        &code(|a| {
            a.add(qword_ptr(rsp), 1)?;
            a.ret()?;
            Ok(())
        }),
        "returns to an address",
    );
}

/// A number that is computed is no pointer to a function: this may lead back into the code here.
#[test]
fn stack_not_balanced() {
    refused(
        &code(|a| {
            a.lea(rax, ptr(rdi + rdi * 4))?;
            a.push(rax)?;
            a.ret()?;
            Ok(())
        }),
        "returns to an address",
    );
}

/// The same as `jmp rdi`.
#[test]
fn push_and_return_to_a_pointer() {
    let image = two(
        &|a| {
            a.push(rdi)?;
            a.ret()
        },
        &|a| {
            a.lea(rax, ptr(rsi + 1))?;
            a.ret()
        },
    );
    let l = same_with(&image, |s| s.set(Loc::Reg(7), G.into()));
    assert!(l.calls.len() == 1 && l.calls[0].tail);
}

/// Only on one of two paths a register is pushed.
#[test]
fn stack_differs_by_path() {
    refused(
        &code(|a| {
            let mut out = a.create_label();
            a.test(edi, edi)?;
            a.je(out)?;
            a.push(rdi)?;
            a.set_label(&mut out)?;
            a.ret()?;
            Ok(())
        }),
        "returns to an address",
    );
}

/// `call` to the next instruction, whose return address is popped: a way to get the own address.
#[test]
fn call_pop() {
    let l = same(&code(|a| {
        let mut to = a.create_label();
        a.call(to)?;
        a.set_label(&mut to)?;
        a.pop(rax)?;
        a.add(rax, rdi)?;
        a.ret()?;
        Ok(())
    }));
    assert!(l.calls.is_empty());
}

/// A jump into the middle of an instruction. `b8 imm32` hides `mov eax, edi; ret`.
#[test]
fn overlapping_code() {
    same(&Image::raw(&[0x85, 0xff, 0x74, 0x01, 0xb8, 0x89, 0xf8, 0xc3, 0x90, 0x90, 0xc3], BASE, Abi::SysV).unwrap());
}

/// A state machine with a dispatcher and a jump table in it.
#[test]
fn flattened_with_a_table() {
    let image = code(|a| {
        let (mut table, mut head) = (a.create_label(), a.create_label());
        a.xor(eax, eax)?;
        a.xor(ecx, ecx)?;
        a.lea(rdx, ptr(table))?;
        a.set_label(&mut head)?;
        a.movsxd(r8, dword_ptr(rdx + rcx * 4))?;
        a.add(r8, rdx)?;
        a.jmp(r8)?;
        // 0
        a.add(eax, edi)?;
        a.mov(ecx, 2)?;
        a.jmp(head)?;
        // 1
        a.xor(eax, 0x55)?;
        a.mov(ecx, 3)?;
        a.jmp(head)?;
        // 2
        a.add(eax, esi)?;
        a.mov(ecx, 1)?;
        a.jmp(head)?;
        // 3
        a.ret()?;
        a.set_label(&mut table)?;
        a.dd(&[-31i32, -22, -10, -1].map(|n| n as u32))?;
        Ok(())
    });
    let l = same(&image);
    assert_eq!(switches(&l)[0].1, [0, 1, 2, 3], "{}", l.function);
}

/// A constant in read-only memory is written into the function; one that may change is not.
#[test]
fn constants() {
    let image = code(|a| {
        let mut k = a.create_label();
        a.mov(rax, qword_ptr(k))?;
        a.xor(rax, rdi)?;
        a.ret()?;
        a.set_label(&mut k)?;
        a.dq(&[0x1122_3344_5566_7788])?;
        Ok(())
    });
    let l = same(&image);
    let text = l.function.to_string();
    assert!(text.contains("1122334455667788"), "{text}");
    assert!(l.assumptions.iter().any(|a| a.contains("Read-only memory")));
}

/// The same bytes under one convention and the other.
fn under(abi: Abi, make: Piece) -> Image {
    let mut a = CodeAssembler::new(64).unwrap();
    make(&mut a).unwrap();
    Image::raw(&a.assemble(BASE).unwrap(), BASE, abi).unwrap()
}

fn asks(l: &Lifted) -> bool {
    l.function.blocks.iter().any(|b| matches!(b.term, Some(Term::If(..))))
}

/// The callee writes to memory that the convention gives it: on Windows the 32 bytes at `rsp` of the call, elsewhere
/// its seventh argument. The caller looks whether the register it saved there is still the same. That is a question,
/// not something that is known.
#[test]
fn a_saved_register_in_the_space_of_the_callee() {
    for (abi, at) in [(Abi::Windows, 0), (Abi::Windows, 8), (Abi::Windows, 0x18), (Abi::SysV, 0)] {
        let image = under(abi, &|a| {
            let (mut g, mut out) = (a.create_label(), a.create_label());
            a.sub(rsp, 0x28)?;
            a.mov(qword_ptr(rsp + at), rbx)?;
            a.call(g)?;
            a.xor(eax, eax)?;
            a.cmp(qword_ptr(rsp + at), rbx)?;
            a.je(out)?;
            a.mov(eax, 1)?;
            a.set_label(&mut out)?;
            a.add(rsp, 0x28)?;
            a.ret()?;
            a.set_label(&mut g)?;
            a.mov(qword_ptr(rsp + 8 + at), rcx)?;
            a.ret()?;
            Ok(())
        });
        let l = same(&image);
        assert!(asks(&l), "{abi:?} {at}\n{}", l.function);
    }
}

/// A pointer may lead to the place where a register or the return address was saved. The result says that this is
/// not assumed to happen, but no more than where `ret` goes may follow from it.
#[test]
fn a_saved_value_decides_nothing() {
    let register = under(Abi::SysV, &|a| {
        let mut out = a.create_label();
        a.push(rbx)?;
        a.mov(qword_ptr(rdi), rsi)?;
        a.xor(eax, eax)?;
        a.cmp(qword_ptr(rsp), rbx)?;
        a.je(out)?;
        a.mov(eax, 1)?;
        a.set_label(&mut out)?;
        a.pop(rcx)?;
        a.ret()
    });
    let address = under(Abi::SysV, &|a| {
        let mut out = a.create_label();
        a.mov(rdx, qword_ptr(rsp))?;
        a.mov(qword_ptr(rdi), rsi)?;
        a.mov(rcx, qword_ptr(rsp))?;
        a.mov(qword_ptr(rsp), rdx)?;
        a.xor(eax, eax)?;
        a.cmp(rcx, rdx)?;
        a.je(out)?;
        a.mov(eax, 1)?;
        a.set_label(&mut out)?;
        a.ret()
    });
    for (image, place) in [(register, emu::STACK - 8), (address, emu::STACK)] {
        let l = same(&image);
        assert!(asks(&l), "{}", l.function);
        let mut emu = Emulator::new(&image, 0, 0);
        for (pointer, one) in [(place, 1), (place + 64, 0)] {
            let mut s = start(&image, 3);
            s.set(Loc::Reg(7), u128::from(pointer));
            assert_eq!(both(&mut emu, &l, &s, 100), Ok(Stop::Back));
            interp::run(&l.function, &mut s, &mut Nothing, 100);
            assert_eq!(s.get(Loc::Reg(0)), one);
        }
    }
    // An index of a table that is 0 only if nothing was overwritten.
    refused(
        &under(Abi::SysV, &|a| {
            let mut table = a.create_label();
            a.push(rbx)?;
            a.mov(qword_ptr(rdi), rsi)?;
            a.pop(rax)?;
            a.xor(rax, rbx)?;
            a.lea(rcx, ptr(table))?;
            a.push(rbx)?;
            a.jmp(qword_ptr(rcx + rax * 8))?;
            a.set_label(&mut table)?;
            a.dq(&[BASE])
        }),
        "could not be found",
    );
}

struct Nothing;

impl interp::World for Nothing {
    fn havoc(&mut self, _: Loc) -> u128 {
        0
    }

    fn call(&mut self, _: u64, _: &mut interp::State) -> bool {
        false
    }
}

/// `push rbx; call g; pop rbx; ret` is how a function of Linux looks. On Windows the return address is in the space of
/// the callee then, so nobody knows where `ret` goes.
#[test]
fn the_return_address_in_the_space_of_the_callee() {
    let make = |room: i32| {
        move |a: &mut CodeAssembler| {
            let mut g = a.create_label();
            a.push(rbx)?;
            a.sub(rsp, room)?;
            a.call(g)?;
            a.add(rsp, room)?;
            a.pop(rbx)?;
            a.ret()?;
            a.set_label(&mut g)?;
            a.mov(eax, 1)?;
            a.ret()
        }
    };
    same(&under(Abi::SysV, &make(0)));
    for room in [0, 8, 0x10] {
        refused(&under(Abi::Windows, &make(room)), "returns to an address");
    }
    same(&under(Abi::Windows, &make(0x20)));
}

/// The jump at the end is a tail call only if the saved registers are back. Where the callee may have overwritten one
/// they are not.
#[test]
fn a_tail_call_needs_the_saved_registers() {
    let make = |at: i32| {
        move |a: &mut CodeAssembler| {
            let mut g = a.create_label();
            a.sub(rsp, 0x38)?;
            a.mov(qword_ptr(rsp + at), rbx)?;
            a.mov(rbx, rcx)?;
            a.call(g)?;
            a.mov(rbx, qword_ptr(rsp + at))?;
            a.add(rsp, 0x38)?;
            a.jmp(rax)?;
            a.set_label(&mut g)?;
            a.mov(rax, rdx)?;
            a.ret()
        }
    };
    let tail = |abi, at| lifted(&under(abi, &make(at))).calls.iter().any(|c| c.tail);
    for at in [0, 8, 0x18, 0x1c, 0x20, 0x30] {
        assert!(tail(Abi::SysV, at));
        if at < 0x20 {
            refused(&under(Abi::Windows, &make(at)), "jumps to an address");
        } else {
            assert!(tail(Abi::Windows, at));
        }
    }
}

/// The same where the stack was aligned: how far it is from the entry is not known exactly, but what is above the
/// space of the callee is.
#[test]
fn the_space_of_the_callee_on_an_aligned_stack() {
    let make = |at: i32| {
        move |a: &mut CodeAssembler| {
            let mut g = a.create_label();
            a.push(rbp)?;
            a.mov(rbp, rsp)?;
            a.and(rsp, -32)?;
            a.sub(rsp, 0x40)?;
            a.mov(qword_ptr(rsp + at), rbx)?;
            a.mov(rbx, rcx)?;
            a.call(g)?;
            a.mov(rbx, qword_ptr(rsp + at))?;
            a.leave()?;
            a.jmp(rax)?;
            a.set_label(&mut g)?;
            a.mov(rax, rdx)?;
            a.ret()
        }
    };
    for at in [0x20, 0x28, 0x38] {
        assert!(lifted(&under(Abi::Windows, &make(at))).calls.iter().any(|c| c.tail), "{at:#x}");
    }
    for at in [0, 0x18, 0x1f] {
        refused(&under(Abi::Windows, &make(at)), "jumps to an address");
    }
}

/// The target of a jump that lies on the stack while a function runs: not known, wherever it is.
#[test]
fn a_target_across_a_call() {
    for abi in [Abi::Windows, Abi::SysV] {
        for at in [0, 8, 0x20, 0x28] {
            refused(
                &under(abi, &|a| {
                    let (mut g, mut to) = (a.create_label(), a.create_label());
                    a.sub(rsp, 0x38)?;
                    a.lea(rax, ptr(to))?;
                    a.mov(qword_ptr(rsp + at), rax)?;
                    a.call(g)?;
                    a.jmp(qword_ptr(rsp + at))?;
                    a.set_label(&mut to)?;
                    a.add(rsp, 0x38)?;
                    a.ret()?;
                    a.set_label(&mut g)?;
                    a.mov(qword_ptr(rsp + 8 + at), rcx)?;
                    a.ret()
                }),
                "could not be found",
            );
        }
    }
}

/// The address of the second function.
const G: u64 = BASE + 0x100;

type Piece<'a> = &'a dyn Fn(&mut CodeAssembler) -> Result<(), IcedError>;
type Code = Piece<'static>;

/// Pieces of code, each at its distance from `BASE`.
fn parts(list: &[(usize, Piece)]) -> Image {
    let mut all = Vec::new();
    for (at, make) in list {
        assert!(all.len() <= *at, "{:#x} bytes before {at:#x}", all.len());
        all.resize(*at, 0xcc);
        let mut a = CodeAssembler::new(64).unwrap();
        make(&mut a).unwrap();
        all.extend(a.assemble(BASE + *at as u64).unwrap());
    }
    Image::raw(&all, BASE, Abi::SysV).unwrap()
}

/// Two functions, at `BASE` and at `G`.
fn two(f: Piece, g: Piece) -> Image {
    parts(&[(0, f), (0x100, g)])
}

/// Like [`same`], from states that are made ready first. All of them have to come back.
fn same_with(image: &Image, ready: impl Fn(&mut interp::State)) -> Lifted {
    let l = lifted(image);
    for (seed, havoc) in (0..100).zip([0, u128::MAX].into_iter().cycle()) {
        let mut s = start(image, seed);
        ready(&mut s);
        let got = both(&mut Emulator::new(image, havoc, 0), &l, &s, 5000);
        assert_eq!(got, Ok(Stop::Back), "state {seed}\n{}", l.function);
    }
    l
}

/// Stack probes as compilers bring them along, as text for the assembler above: of Microsoft, of LLVM and GCC for
/// Windows (which touch the pages in two ways), and of older Rust programs.
const PROBES: [Code; 4] = [
    &|a| {
        let (mut next, mut done) = (a.create_label(), a.create_label());
        a.sub(rsp, 0x10)?;
        a.mov(qword_ptr(rsp), r10)?;
        a.mov(qword_ptr(rsp + 8), r11)?;
        a.xor(r11, r11)?;
        a.lea(r10, ptr(rsp + 0x18))?;
        a.sub(r10, rax)?;
        a.cmovb(r10, r11)?;
        a.mov(r11, qword_ptr(0x10).gs())?;
        a.cmp(r10, r11)?;
        a.jae(done)?;
        a.and(r10w, 0xf000u32 as i32)?;
        a.set_label(&mut next)?;
        a.lea(r11, ptr(r11 - 0x1000))?;
        a.mov(byte_ptr(r11), 0)?;
        a.cmp(r10, r11)?;
        a.jne(next)?;
        a.set_label(&mut done)?;
        a.mov(r10, qword_ptr(rsp))?;
        a.mov(r11, qword_ptr(rsp + 8))?;
        a.add(rsp, 0x10)?;
        a.ret()
    },
    &|a| small(a, false),
    &|a| small(a, true),
    &|a| {
        let (mut next, mut done) = (a.create_label(), a.create_label());
        a.push(rbp)?;
        a.mov(rbp, rsp)?;
        a.mov(r11, rax)?;
        a.cmp(r11, 0x1000)?;
        a.jbe(done)?;
        a.set_label(&mut next)?;
        a.sub(rsp, 0x1000)?;
        a.test(qword_ptr(rsp + 8), rsp)?;
        a.sub(r11, 0x1000)?;
        a.cmp(r11, 0x1000)?;
        a.ja(next)?;
        a.set_label(&mut done)?;
        a.sub(rsp, r11)?;
        a.test(qword_ptr(rsp + 8), rsp)?;
        a.add(rsp, rax)?;
        a.leave()?;
        a.ret()
    },
];

fn small(a: &mut CodeAssembler, writes: bool) -> Result<(), IcedError> {
    let (mut next, mut done) = (a.create_label(), a.create_label());
    let touch = |a: &mut CodeAssembler| if writes { a.or(qword_ptr(rcx), 0) } else { a.test(qword_ptr(rcx), rcx) };
    a.push(rcx)?;
    a.push(rax)?;
    a.cmp(rax, 0x1000)?;
    a.lea(rcx, ptr(rsp + 0x18))?;
    a.jb(done)?;
    a.set_label(&mut next)?;
    a.sub(rcx, 0x1000)?;
    touch(a)?;
    a.sub(rax, 0x1000)?;
    a.cmp(rax, 0x1000)?;
    a.ja(next)?;
    a.set_label(&mut done)?;
    a.sub(rcx, rax)?;
    touch(a)?;
    a.pop(rax)?;
    a.pop(rcx)?;
    a.ret()
}

/// A function with a large frame goes on with values in registers behind the call of the probe, and may even look at
/// what the probe has left below the stack pointer.
#[test]
fn stack_probes() {
    for (n, probe) in PROBES.iter().enumerate() {
        // At `G` directly, or through a jump at another place.
        for (size, at) in [(0x3000, G), (0x1000, G), (0x800, G), (0x3000, BASE + 0xf0)] {
            let image = parts(&[
                (0, &|a| {
                    for k in 1..=4 {
                        a.mov(qword_ptr(rsp - 8 * k), rdi)?;
                    }
                    a.mov(r10, rsi)?;
                    a.mov(r11, rdx)?;
                    a.mov(eax, size)?;
                    a.call(at)?;
                    a.sub(rsp, rax)?;
                    a.imul_3(rax, r10, 3)?;
                    if n < 3 {
                        a.xor(rax, r11)?;
                    }
                    a.xor(r11d, r11d)?;
                    for k in 1..=4 {
                        a.imul_3(rax, rax, 5)?;
                        a.add(rax, qword_ptr(rsp + size - 8 * k))?;
                    }
                    a.add(rsp, size)?;
                    a.ret()
                }),
                (0xf0, &|a| a.jmp(G)),
                (0x100, *probe),
            ]);
            // Where the pages of the stack end that are in use.
            let l = same_with(&image, |s| s.store(0x10, 8, (emu::STACK & !0xfff).into()));
            assert!(l.calls.is_empty());
            let who = format!("The stack probe sub_{at:x} writes only to pages");
            let says = l.assumptions.iter().any(|a| a.contains(&who));
            assert_eq!(says, n == 0, "{:?}", l.assumptions);
        }
    }
}

/// Nobody knows the flags behind a probe, and of `r11` only what its code says.
#[test]
fn what_a_probe_changes() {
    for (n, probe) in PROBES.iter().enumerate() {
        let image = two(
            &|a| {
                a.xor(r11d, r11d)?;
                a.cmp(edi, edi)?;
                a.mov(eax, 0x1000)?;
                a.call(G)?;
                a.sete(al)?;
                a.movzx(eax, al)?;
                a.lea(rax, ptr(rax + r11 * 2))?;
                a.ret()
            },
            *probe,
        );
        let l = lifted(&image);
        let run = |havoc| {
            let mut s = start(&image, 1);
            interp::run(&l.function, &mut s, &mut Any(havoc), 100);
            s.get(Loc::Reg(0)) as u64
        };
        assert_eq!((run(0), run(u128::MAX)), (0, if n < 3 { 1 } else { u64::MAX }), "{}", l.function);
    }
}

struct Any(u128);

impl interp::World for Any {
    fn havoc(&mut self, _: Loc) -> u128 {
        self.0
    }

    fn call(&mut self, _: u64, _: &mut interp::State) -> bool {
        false
    }
}

/// One instruction is another one, or a jump goes to another line. If it still is a function like all others, `rax` is
/// lost, and with it the stack. If it takes its return address it is followed, and then it has to be exact.
#[test]
fn almost_a_probe() {
    let f: Code = &|a| {
        a.mov(eax, 0x1000)?;
        a.call(G)?;
        a.sub(rsp, rax)?;
        a.add(rsp, 0x1000)?;
        a.ret()
    };
    let bytes = |probe: Code| {
        let image = two(f, probe);
        image.data().to_vec()
    };
    let raw = |b: &[u8]| Image::raw(b, BASE, Abi::SysV).unwrap();
    let text = |b: &[u8]| {
        let d = iced_x86::Decoder::with_ip(64, &b[0x100..], G, 0);
        d.into_iter().map(|i| i.to_string()).collect::<Vec<_>>()
    };
    let (mut tried, mut followed) = (0, 0);
    for probe in PROBES {
        let good = bytes(probe);
        assert!(lifted(&raw(&good)).calls.is_empty());
        for at in 0x100..good.len() {
            for bit in 0..8 {
                let mut b = good.clone();
                b[at] ^= 1 << bit;
                // Some bits mean nothing, and some change how a line is written, not what it does.
                if text(&b) == text(&good) {
                    continue;
                }
                tried += 1;
                let image = raw(&b);
                let Ok(l) = lift(&image, BASE, &Limits::default()) else { continue };
                followed += 1;
                assert!(l.calls.is_empty(), "bit {bit} of {:#x}\n{}", at - 0x100, l.function);
                for seed in 0..20 {
                    let mut s = start(&image, seed);
                    s.store(0x10, 8, (emu::STACK & !0xfff).into());
                    if let Err(e) = both(&mut Emulator::new(&image, 0, 0), &l, &s, 5000) {
                        panic!("bit {bit} of {:#x}, state {seed}: {e}\n{}", at - 0x100, l.function);
                    }
                }
            }
        }
    }
    eprintln!("{tried} changed probes, {followed} of them followed");
    assert!(tried > 1000, "{tried}");
}

/// Compilers write such code in front of an indirect call, so that the processor does not guess its target.
const THUNKS: [Code; 3] = [
    &|a| {
        let (mut wait, mut set) = (a.create_label(), a.create_label());
        a.call(set)?;
        a.set_label(&mut wait)?;
        a.pause()?;
        a.lfence()?;
        a.jmp(wait)?;
        a.set_label(&mut set)?;
        a.mov(qword_ptr(rsp), r11)?;
        a.ret()
    },
    &|a| a.jmp(r11),
    &|a| {
        a.endbr64()?;
        a.lfence()?;
        a.jmp(r11)
    },
];

const SQUARE: Code = &|a| {
    a.imul_2(rsi, rsi)?;
    a.lea(rax, ptr(rsi + r11))?;
    a.ret()
};

/// The register that a thunk reads is no argument of the convention: it has to be seen that it is what is called.
#[test]
fn thunks_for_indirect_calls() {
    let at = BASE + 0x80;
    for thunk in THUNKS {
        for (jump, named) in [(false, false), (false, true), (true, false), (true, true)] {
            let first = |a: &mut CodeAssembler| {
                a.mov(r11, rdi)?;
                if jump {
                    return a.jmp(at);
                }
                a.push(rbx)?;
                a.call(at)?;
                a.pop(rbx)?;
                a.ret()
            };
            let mut image = parts(&[(0, &first), (0x80, thunk), (0x100, SQUARE)]);
            if named {
                image.begin(at);
            }
            let l = same_with(&image, |s| s.set(Loc::Reg(7), G.into()));
            assert_eq!(l.calls.iter().map(|c| (c.target, c.tail)).collect::<Vec<_>>(), [(None, jump)]);
            let to: Vec<String> =
                l.function.blocks.iter().filter_map(|b| b.term.as_ref()).map(|t| t.to_string()).collect();
            assert!(jump || to.iter().any(|t| t.starts_with("call r11 ")), "{}", l.function);
        }
    }
}

/// One kind of thunk leaves the address below the stack pointer, over what the function has put there. That is so for a
/// jump to one of its own places, and for a call that only pushes an address.
#[test]
fn a_thunk_leaves_the_address() {
    let keep = |a: &mut CodeAssembler| {
        a.mov(qword_ptr(rsp - 8), rdi)?;
        a.mov(qword_ptr(rsp - 16), rdi)
    };
    let jump = |a: &mut CodeAssembler| {
        keep(a)?;
        a.and(esi, 1)?;
        a.lea(rdx, ptr(BASE + 0xc0))?;
        a.mov(r11, qword_ptr(rdx + rsi * 8))?;
        a.jmp(BASE + 0x80)
    };
    let call = |a: &mut CodeAssembler| {
        keep(a)?;
        a.lea(r11, ptr(BASE + 0x40))?;
        a.call(BASE + 0x80)
    };
    let popped: Code = &|a| {
        a.pop(rcx)?;
        a.mov(rax, qword_ptr(rsp - 8))?;
        a.xor(rax, qword_ptr(rsp - 16))?;
        a.ret()
    };
    let near: Code = &|a| {
        a.mov(rax, qword_ptr(rsp - 8))?;
        a.ret()
    };
    let far: Code = &|a| {
        a.mov(rax, qword_ptr(rsp - 16))?;
        a.ret()
    };
    let table: Code = &|a| a.dq(&[BASE + 0x50, BASE + 0x60]);
    for thunk in THUNKS {
        for jumps in [false, true] {
            for named in [false, true] {
                let first: Piece = if jumps { &jump } else { &call };
                let mut image =
                    parts(&[(0, first), (0x40, popped), (0x50, near), (0x60, far), (0x80, thunk), (0xc0, table)]);
                if named {
                    image.begin(BASE + 0x80);
                }
                let l = same(&image);
                assert!(l.calls.is_empty() && l.tables.len() == usize::from(jumps), "{}", l.function);
            }
        }
    }
}

/// The address on top of the stack is changed byte by byte before `ret` takes it. If all bytes are known it is a jump
/// inside of the function, and never a call of something unknown.
#[test]
fn a_return_address_in_pieces() {
    let make = |change: Code| {
        let first = |a: &mut CodeAssembler| {
            let mut next = a.create_label();
            a.call(next)?;
            // This is 400005.
            a.set_label(&mut next)?;
            change(a)?;
            a.ret()
        };
        let second: Code = &|a| {
            a.lea(rax, ptr(rdi + rsi))?;
            a.ret()
        };
        parts(&[(0, &first), (0x40, second)])
    };
    let known: [Code; 6] = [
        &|a| a.mov(byte_ptr(rsp), 0x40),
        &|a| a.add(byte_ptr(rsp), 0x3b),
        &|a| a.xor(byte_ptr(rsp), 0x45),
        &|a| a.mov(word_ptr(rsp), 0x40),
        &|a| {
            a.mov(byte_ptr(rsp + 1), dil)?;
            a.mov(word_ptr(rsp), 0x40)
        },
        &|a| {
            a.mov(dword_ptr(rsp + 4), esi)?;
            a.mov(word_ptr(rsp + 2), 0x40)?;
            a.mov(byte_ptr(rsp + 1), 0)?;
            a.mov(dword_ptr(rsp + 4), 0)?;
            a.or(byte_ptr(rsp), 0x40)?;
            a.and(byte_ptr(rsp), 0xf0u32 as i32)
        },
    ];
    for change in known {
        let l = same(&make(change));
        assert!(l.calls.is_empty(), "{}", l.function);
    }
    let unknown: [Code; 4] =
        [&|a| a.mov(byte_ptr(rsp), dil), &|a| a.add(byte_ptr(rsp + 1), dil), &|a| a.mov(byte_ptr(rdi), 0x40), &|a| {
            a.mov(qword_ptr(rsp + rdi * 8), rsi)
        }];
    for change in unknown {
        refused(&make(change), "returns to an address");
    }
}

/// A fence, as compilers write it: the return address is written back as it is, on one of two paths. The same with a
/// part of a register that is saved. If only one bit may be another one the address is not known.
#[test]
fn what_is_there_is_written_again() {
    let make = |change: Code| {
        code(|a| {
            let mut out = a.create_label();
            a.push(rbx)?;
            a.test(rdi, rdi)?;
            a.je(out)?;
            change(a)?;
            a.set_label(&mut out)?;
            a.mov(rax, rbx)?;
            a.pop(rbx)?;
            a.ret()
        })
    };
    let same_value: [Code; 5] = [
        &|a| a.lock().or(dword_ptr(rsp + 8), 0),
        &|a| a.lock().or(dword_ptr(rsp), 0),
        &|a| a.add(byte_ptr(rsp + 11), 0),
        &|a| a.mov(word_ptr(rsp), bx),
        &|a| {
            a.mov(rcx, qword_ptr(rsp + 8))?;
            a.mov(qword_ptr(rsp + 8), rcx)
        },
    ];
    for change in same_value {
        let l = same(&make(change));
        assert!(l.calls.is_empty(), "{}", l.function);
    }
    let other_value: [Code; 3] = [&|a| a.lock().or(dword_ptr(rsp + 8), 1), &|a| a.mov(word_ptr(rsp + 8), bx), &|a| {
        a.mov(ecx, dword_ptr(rsp + 8))?;
        a.mov(dword_ptr(rsp + 9), ecx)
    }];
    for change in other_value {
        refused(&make(change), "returns to an address");
    }
}

/// Of a slot that is overwritten in the middle the other bytes stay as they are.
#[test]
fn a_slot_in_pieces() {
    for at in 0..8 {
        for (size, value) in [(1, 0x5a), (2, 0x1234), (4, 0x0765_4321)] {
            let l = same(&code(|a| {
                let mut out = a.create_label();
                a.mov(rax, 0x1122_3344_5566_7788u64)?;
                a.mov(qword_ptr(rsp - 0x20), rax)?;
                a.mov(qword_ptr(rsp - 0x18), rdi)?;
                match size {
                    1 => a.mov(byte_ptr(rsp - 0x20 + at), value)?,
                    2 => a.mov(word_ptr(rsp - 0x20 + at), value)?,
                    _ => a.mov(dword_ptr(rsp - 0x20 + at), value)?,
                }
                a.mov(rcx, qword_ptr(rsp - 0x20))?;
                let mut now = 0x1122_3344_5566_7788u64.to_le_bytes().to_vec();
                now.extend([0; 4]);
                now[at as usize..][..size].copy_from_slice(&(value as u32).to_le_bytes()[..size]);
                a.mov(rdx, u64::from_le_bytes(now[..8].try_into().unwrap()))?;
                a.mov(eax, 1)?;
                a.cmp(rcx, rdx)?;
                a.je(out)?;
                a.mov(rax, qword_ptr(rsp - 0x1c))?;
                a.set_label(&mut out)?;
                a.ret()
            }));
            // It is known what is there, so that the other way is not open.
            let open = l.function.blocks.iter().any(|b| matches!(b.term, Some(Term::If(..))));
            assert!(!open, "{size} at {at}:\n{}", l.function);
        }
    }
}

/// Writes and reads of all sizes that overlap, and branches on single bits of what is read. A wrong idea of what is on
/// the stack would leave out a way that is open.
#[test]
fn random_stack() {
    let mut decided = 0;
    for seed in 0..400u64 {
        let mut n = seed << 32;
        let mut rnd = |k: i32| {
            n += 1;
            (interp::mix(n) % k as u64) as i32
        };
        let mut plan: Vec<[i32; 5]> = Vec::new();
        for _ in 0..8 + rnd(20) {
            plan.push([rnd(9), 1 << rnd(4), rnd(0x19), rnd(7), rnd(1 << 30) - (1 << 29)]);
        }
        let image = code(|a| {
            let q = [rax, rcx, rdx, rsi, rdi, r8, r9];
            let d = [eax, ecx, edx, esi, edi, r8d, r9d];
            let w = [ax, cx, dx, si, di, r8w, r9w];
            let b = [al, cl, dl, sil, dil, r8b, r9b];
            // The return address is out of reach.
            a.sub(rsp, 0x30)?;
            for [op, size, at, reg, k] in &plan {
                let (at, r) = (rsp + *at, *reg as usize);
                // A number that fits.
                let k = match size {
                    1 => i32::from(*k as i8),
                    2 => i32::from(*k as i16),
                    _ => *k,
                };
                match (op, size) {
                    (0 | 1, 1) => a.mov(byte_ptr(at), k)?,
                    (0 | 1, 2) => a.mov(word_ptr(at), k)?,
                    (0 | 1, 4) => a.mov(dword_ptr(at), k)?,
                    (0 | 1, _) => a.mov(qword_ptr(at), k)?,
                    (2, 1) => a.mov(byte_ptr(at), b[r])?,
                    (2, 2) => a.mov(word_ptr(at), w[r])?,
                    (2, 4) => a.mov(dword_ptr(at), d[r])?,
                    (2, _) => a.mov(qword_ptr(at), q[r])?,
                    (3, 1) => a.movzx(d[r], byte_ptr(at))?,
                    (3, 2) => a.movsx(q[r], word_ptr(at))?,
                    (3, 4) => a.mov(d[r], dword_ptr(at))?,
                    (3, _) => a.mov(q[r], qword_ptr(at))?,
                    (4, 1) => a.add(byte_ptr(at), k)?,
                    (4, 2) => a.xor(word_ptr(at), k)?,
                    (4, 4) => a.or(dword_ptr(at), k)?,
                    (4, _) => a.and(qword_ptr(at), k)?,
                    (5, 1..=2) => a.movups(xmmword_ptr(at), xmm0)?,
                    (5, _) => a.mov(q[r], i64::from(k) << 7)?,
                    // A way around the next write.
                    _ => {
                        let mut over = a.create_label();
                        a.test(byte_ptr(at), 1 << (k & 5))?;
                        a.je(over)?;
                        a.imul_3(q[r], q[r], 0x35)?;
                        a.xor(byte_ptr(at + *size), k & 0x7f)?;
                        a.set_label(&mut over)?;
                    }
                }
            }
            a.add(rsp, 0x30)?;
            a.ret()
        });
        let l = lifted(&image);
        let asked = plan.iter().filter(|p| p[0] > 5).count();
        decided += asked - l.function.blocks.iter().filter(|b| matches!(b.term, Some(Term::If(..)))).count();
        for state in 0..12 {
            let got = both(&mut Emulator::new(&image, 0, 0), &l, &start(&image, state), 5000);
            assert_eq!(got, Ok(Stop::Back), "function {seed}, state {state}\n{}", l.function);
        }
    }
    eprintln!("{decided} branches were decided");
    assert!(decided > 300, "{decided}");
}

/// The bound is one for the whole register, which is as it was at the entry.
#[test]
fn table_with_a_bound_on_an_argument() {
    let table: Code = &|a| a.dq(&[BASE + 0x40, BASE + 0x50, BASE + 0x40]);
    let l = same(&parts(&[
        (0, &|a| {
            a.lea(rdx, ptr(BASE + 0x80))?;
            a.cmp(rsi, 2)?;
            a.ja(BASE + 0x50)?;
            a.jmp(qword_ptr(rdx + rsi * 8))
        }),
        (0x40, &|a| {
            a.lea(rax, ptr(rsi + rdi))?;
            a.ret()
        }),
        (0x50, &|a| {
            a.mov(eax, 7)?;
            a.ret()
        }),
        (0x80, table),
    ]));
    assert_eq!(switches(&l)[0].1, [0, 1, 2], "{}", l.function);
}

/// The address of a function comes from one of two places. Both are fine by themselves; one that is calculated or taken
/// from a table in the file is not, whichever way is looked at first.
#[test]
fn one_of_two_pointers() {
    let given: Code = &|a| a.mov(rax, rdx);
    let loaded: Code = &|a| a.mov(rax, qword_ptr(rsi));
    let chosen: Code = &|a| {
        a.mov(rax, rdx)?;
        a.cmp(rsi, rdi)?;
        a.cmovb(rax, qword_ptr(rsi))
    };
    let calculated: Code = &|a| a.lea(rax, ptr(rdx + 1));
    let from_a_table: Code = &|a| {
        a.lea(rax, ptr(BASE))?;
        a.mov(rax, qword_ptr(rax + rdx * 8))
    };
    let lost: Code = &|a| {
        a.mov(qword_ptr(rsp - 8), rdx)?;
        a.mov(byte_ptr(rsi), 1)?;
        a.mov(rax, qword_ptr(rsp - 8))
    };
    let make = |x: Code, y: Code| {
        let first = |a: &mut CodeAssembler| {
            a.test(rdi, rdi)?;
            a.je(BASE + 0x40)?;
            x(a)?;
            a.jmp(BASE + 0x80)
        };
        let second = |a: &mut CodeAssembler| {
            y(a)?;
            a.jmp(BASE + 0x80)
        };
        parts(&[(0, &first), (0x40, &second), (0x80, &|a| a.jmp(rax)), (0x100, SQUARE)])
    };
    let good = [given, loaded, chosen];
    for x in good {
        for y in good {
            let l = same_with(&make(x, y), |s| {
                s.set(Loc::Reg(2), G.into());
                s.set(Loc::Reg(6), emu::ARENA.into());
                s.store(emu::ARENA, 8, G.into());
            });
            assert!(l.calls.len() == 1 && l.calls[0].tail && l.calls[0].target.is_none());
        }
        for y in [calculated, from_a_table, lost] {
            refused(&make(x, y), "could not be found");
            refused(&make(y, x), "could not be found");
        }
    }
    // Of three places the last is seen when the first two have already met.
    let three = |z: Code| {
        let first = |a: &mut CodeAssembler| {
            a.test(rdi, rdi)?;
            a.je(BASE + 0x20)?;
            a.mov(rax, rdx)?;
            a.jmp(BASE + 0x80)
        };
        let second = |a: &mut CodeAssembler| {
            a.test(rsi, rsi)?;
            a.je(BASE + 0x40)?;
            a.mov(rax, rcx)?;
            a.jmp(BASE + 0x80)
        };
        let third = |a: &mut CodeAssembler| {
            z(a)?;
            a.jmp(BASE + 0x80)
        };
        parts(&[(0, &first), (0x20, &second), (0x40, &third), (0x80, &|a| a.jmp(rax)), (0x100, SQUARE)])
    };
    assert_eq!(lifted(&three(given)).calls.len(), 1);
    for z in [calculated, from_a_table, lost] {
        refused(&three(z), "could not be found");
    }
}

/// A write to the memory of the file leaves the stack alone. Nobody says so of bytes behind its end.
#[test]
fn a_write_over_the_end_of_the_file() {
    let make = |at: u64| {
        let first = move |a: &mut CodeAssembler| {
            a.lea(rax, ptr(BASE + 0x40))?;
            a.mov(qword_ptr(rsp - 8), rax)?;
            a.mov(qword_ptr(at), rdi)?;
            a.mov(rcx, qword_ptr(rsp - 8))?;
            a.jmp(rcx)
        };
        let second: Code = &|a| {
            a.mov(eax, 1)?;
            a.ret()
        };
        parts(&[(0, &first), (0x40, second), (0xff, &|a| a.nop())])
    };
    let l = lifted(&make(BASE + 0x100 - 8));
    assert!(l.assumptions.iter().any(|a| a.contains("not in the memory of the file")), "{:?}", l.assumptions);
    for beyond in [1, 4, 7, 8] {
        refused(&make(BASE + 0x100 - 8 + beyond), "could not be found");
    }
}

/// Code that the program has put there is not in the file.
#[test]
fn code_on_the_stack() {
    let all: [Code; 6] = [
        &|a| a.jmp(rsp),
        &|a| a.call(rsp),
        &|a| {
            a.push(rsp)?;
            a.ret()
        },
        &|a| {
            a.mov(rax, 0xc3c0_ffc3_4890i64)?;
            a.mov(qword_ptr(rsp - 0x20), rax)?;
            a.lea(rdx, ptr(rsp - 0x20))?;
            a.call(rdx)?;
            a.ret()
        },
        &|a| {
            a.mov(r11, rsp)?;
            a.call(G)?;
            a.ret()
        },
        &|a| {
            a.mov(rbx, rsp)?;
            a.and(rbx, -0x40)?;
            a.jmp(rbx)
        },
    ];
    for make in all {
        refused(&two(make, &|a| a.jmp(r11)), "on the stack");
    }
}

/// `push back; jmp rdi` and `push back; push rdi; ret` are calls.
#[test]
fn calls_by_hand() {
    for ret in [false, true] {
        let image = two(
            &|a| {
                let mut back = a.create_label();
                a.push(rbx)?;
                a.mov(rbx, rsi)?;
                a.lea(rax, ptr(back))?;
                a.push(rax)?;
                if ret {
                    a.push(rdi)?;
                    a.ret()?;
                } else {
                    a.jmp(rdi)?;
                }
                a.ud2()?;
                a.set_label(&mut back)?;
                a.add(rax, rbx)?;
                a.pop(rbx)?;
                a.ret()
            },
            SQUARE,
        );
        let l = same_with(&image, |s| s.set(Loc::Reg(7), G.into()));
        assert_eq!(l.calls.iter().map(|c| (c.target, c.tail)).collect::<Vec<_>>(), [(None, false)]);
        // The result of the function that is called is used, and the register that it preserves.
        assert!(l.function.to_string().contains("rax + rbx"), "{}", l.function);
    }
}

/// `ret` or a jump takes something from the frame that the function has not put there, above an address that it would
/// come back to. That is no call of a function somewhere, however the frame was made. What the caller hands over is one.
#[test]
fn unknown_bytes_of_the_frame() {
    let frames: [Code; 3] = [&|_| Ok(()), &|a| a.and(rsp, -0x10), &|a| {
        a.sub(rsp, 0x20)?;
        a.and(rsp, -0x40)
    }];
    for frame in frames {
        let first = |a: &mut CodeAssembler| {
            frame(a)?;
            a.lea(rax, ptr(G))?;
            a.push(rax)?;
            a.sub(rsp, 8)?;
            a.ret()
        };
        refused(&two(&first, &|a| a.ret()), "returns to an address");
        for direct in [false, true] {
            let first = |a: &mut CodeAssembler| {
                frame(a)?;
                a.lea(rax, ptr(G))?;
                a.push(rax)?;
                if direct {
                    return a.jmp(qword_ptr(rsp - 8));
                }
                a.mov(rcx, qword_ptr(rsp - 8))?;
                a.jmp(rcx)
            };
            refused(&two(&first, &|a| a.ret()), "could not be found");
        }
    }
    // So far away that nobody keeps account of what is there.
    refused(
        &code(|a| {
            let mut back = a.create_label();
            a.mov(r8, 1i64 << 50)?;
            a.lea(rax, ptr(back))?;
            a.mov(qword_ptr(rsp + r8), rax)?;
            a.mov(rcx, qword_ptr(rsp + r8))?;
            a.jmp(rcx)?;
            a.set_label(&mut back)?;
            a.mov(eax, 1)?;
            a.ret()
        }),
        "could not be found",
    );
    // The first and the fifth argument, which on Windows has 32 bytes of the function before it.
    for (abi, at) in [(Abi::SysV, 8), (Abi::Windows, 0x28), (Abi::Windows, 8)] {
        let image = under(abi, &|a| {
            let mut back = a.create_label();
            // Room for the callee: without it the return address of this function would be the callee's on Windows.
            a.sub(rsp, 0x20)?;
            a.lea(rax, ptr(back))?;
            a.push(rax)?;
            a.push(qword_ptr(rsp + 0x28 + at))?;
            a.ret()?;
            a.ud2()?;
            a.set_label(&mut back)?;
            a.add(rax, 1)?;
            a.add(rsp, 0x20)?;
            a.ret()
        });
        if (abi, at) == (Abi::Windows, 8) {
            refused(&image, "returns to an address");
        } else {
            let l = same_with(&image, |s| s.store(emu::STACK + at as u64, 8, 0x7000_0000));
            assert_eq!(l.calls.iter().map(|c| (c.target, c.tail)).collect::<Vec<_>>(), [(None, false)]);
        }
    }
}

/// Large frames are taken page by page. The loop ends when `rsp` is what another register says, and then it is known.
#[test]
fn a_loop_over_the_pages_of_a_frame() {
    let make = |other: bool| {
        code(move |a| {
            let mut next = a.create_label();
            a.push(rbx)?;
            a.lea(r11, ptr(rsp - 0x9000))?;
            if other {
                a.sub(r11, rdi)?;
            }
            a.set_label(&mut next)?;
            a.sub(rsp, 0x1000)?;
            a.or(qword_ptr(rsp), 0)?;
            a.cmp(rsp, r11)?;
            a.jne(next)?;
            a.sub(rsp, 0x230)?;
            a.mov(qword_ptr(rsp + 8), rdi)?;
            a.mov(rax, qword_ptr(rsp + 8))?;
            a.add(rsp, 0x9230)?;
            a.pop(rbx)?;
            a.ret()
        })
    };
    same(&make(false));
    refused(&make(true), "returns to an address");
}

/// Half of the address space away from the stack pointer the distance changes its sign. The two writes meet there.
#[test]
fn far_from_the_stack_pointer() {
    same(&code(|a| {
        let mut out = a.create_label();
        a.mov(r8, i64::MAX - 3)?;
        a.mov(r9, i64::MIN)?;
        a.mov(qword_ptr(rsp + r8), rdi)?;
        a.mov(dword_ptr(rsp + r9), esi)?;
        a.mov(rax, qword_ptr(rsp + r8))?;
        a.cmp(rax, rdi)?;
        a.jne(out)?;
        a.mov(eax, 1)?;
        a.set_label(&mut out)?;
        a.ret()
    }));
}

/// Where a pointer is the stack pointer the function writes over its return address, and that is known then.
#[test]
fn a_pointer_that_is_the_stack_pointer() {
    for r in [rdi, rbx] {
        refused(
            &code(|a| {
                let mut out = a.create_label();
                a.cmp(r, rsp)?;
                a.jne(out)?;
                a.mov(qword_ptr(r), rsi)?;
                a.set_label(&mut out)?;
                a.ret()
            }),
            "returns to an address",
        );
    }
}

/// Everything that the result relies on is said, and nothing that it does not need.
#[test]
fn assumptions_are_named() {
    let says = |make: Code| {
        let l = lifted(&code(make));
        let words = ["direction flag", "not in the memory of the file", "no handler", "usual system flags", "called"];
        words.map(|w| l.assumptions.iter().any(|a| a.contains(w)))
    };
    let none = [false; 5];
    let with = |n: usize| {
        let mut w = none;
        w[n] = true;
        w
    };
    assert_eq!(says(&|a| a.ret()), none);
    assert_eq!(
        says(&|a| {
            a.rep().movsb()?;
            a.ret()
        }),
        with(0)
    );
    assert_eq!(
        says(&|a| {
            a.mov(dword_ptr(BASE), edi)?;
            a.ret()
        }),
        with(1)
    );
    assert_eq!(
        says(&|a| {
            a.div(rsi)?;
            a.ret()
        }),
        with(2)
    );
    assert_eq!(says(&|a| { a.ud2() }), with(2));
    // The pushed flags have the direction flag in them.
    assert_eq!(
        says(&|a| {
            a.pushfq()?;
            a.pop(rax)?;
            a.ret()
        }),
        [true, false, false, true, false]
    );
    assert_eq!(says(&|a| { a.jmp(rdi) }), with(4));
}
