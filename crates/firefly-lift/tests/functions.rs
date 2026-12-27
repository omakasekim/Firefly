//! Whole functions: what the lifter makes of them does the same as their instructions one by one.

mod emu;

use emu::{Emulator, Stop, both, start};
use firefly_ir::{Abi, Term};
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

/// Four cases and a table of 64-bit addresses.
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

#[test]
fn stack_not_balanced() {
    refused(
        &code(|a| {
            a.push(rdi)?;
            a.ret()?;
            Ok(())
        }),
        "returns to an address",
    );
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
