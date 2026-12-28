//! The samples in `corpus/`: every function of ours in every build is lifted, does what its instructions do, and the
//! self test of the program still passes.

mod emu;

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

use emu::{BACK, Emulator, STACK, Stop, bare, both};
use firefly_ir::Loc;
use firefly_lift::{Image, Limits, functions, lift};
use serde::Deserialize;

#[derive(Deserialize)]
struct Manifest {
    samples: Vec<Sample>,
}

#[derive(Deserialize)]
struct Sample {
    file: String,
    source: String,
    functions: BTreeMap<String, BTreeMap<String, u32>>,
}

fn corpus() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../corpus")
}

fn samples() -> Vec<(Sample, Image)> {
    let m: Manifest = serde_json::from_slice(&std::fs::read(corpus().join("manifest.json")).unwrap()).unwrap();
    let load = |s: Sample| {
        let data = std::fs::read(corpus().join("bin").join(&s.file)).unwrap();
        let image = Image::parse(&data).unwrap();
        (s, image)
    };
    m.samples.into_iter().map(load).collect()
}

/// The addresses of the functions of a sample. A PE file has no names; there they are found by their order.
fn addresses(s: &Sample, image: &Image) -> Vec<(String, u64)> {
    let all = functions(image);
    let named = |n: &String| all.iter().find(|f| f.name == *n).map(|f| (n.clone(), f.addr));
    if s.functions.keys().filter_map(named).count() > 1 {
        return s.functions.keys().map(|n| named(n).unwrap_or_else(|| panic!("{}: no {n}", s.file))).collect();
    }
    all.iter().filter(|f| !f.stub).map(|f| (f.name.clone(), f.addr)).collect()
}

#[test]
fn self_tests_pass() {
    for (s, image) in samples() {
        if s.source.contains("suspect") {
            continue;
        }
        let at = functions(&image).iter().find(|f| f.name == "self_test").unwrap().addr;
        let mut emu = Emulator::new(&image, 0, 3_000_000);
        let mut state = bare(5);
        let end = emu.run(at, BACK, &mut state);
        assert_eq!((end, state.get(Loc::Reg(0)) as u32), (Stop::Back, 0), "{}", s.file);
    }
}

#[test]
fn every_function() {
    let mut wrong = Vec::new();
    let (mut ends, mut strange) = (BTreeMap::<String, usize>::new(), 0);
    for (s, image) in samples() {
        for (name, at) in addresses(&s, &image) {
            let l = match lift(&image, at, &Limits::default()) {
                Ok(l) => l,
                // The start of a program leaves through the system.
                Err(r) if r.instruction == "syscall" => continue,
                Err(r) => {
                    wrong.push(format!("{} {name}: {:#x} {}: {}", s.file, r.addr, r.instruction, r.reason));
                    continue;
                }
            };
            for seed in 0..6 {
                let mut emu = Emulator::new(&image, if seed % 2 == 0 { 0 } else { u128::MAX }, 0);
                match both(&mut emu, &l, &bare(seed), 20_000) {
                    Ok(e) => {
                        *ends.entry(format!("{e:?}")).or_default() += 1;
                        strange += usize::from(emu.second == Some(Stop::Back));
                    }
                    Err(e) => {
                        wrong.push(format!("{} {name}, state {seed}: {e}", s.file));
                        break;
                    }
                }
            }
        }
    }
    println!("{ends:?}, {strange} with strangers in place of the callees");
    assert!(wrong.is_empty(), "{}\n{}", wrong.len(), wrong.join("\n"));
    assert!(strange > 100, "{strange}");
}

/// Every function that can be lifted of the programs that `FIREFLY_FILES` names, separated by colons. For libraries of
/// a compiler and the like: with `--release` some thousand functions take a few minutes.
#[test]
fn other_files() {
    let Some(list) = std::env::var_os("FIREFLY_FILES") else { return };
    let mut wrong = Vec::new();
    for path in std::env::split_paths(&list) {
        let name = path.file_name().unwrap().to_string_lossy().into_owned();
        let image = Image::parse(&std::fs::read(&path).unwrap()).unwrap();
        let states: Vec<_> = (0..6)
            .map(|seed| {
                let mut s = bare(seed);
                // Where a thread of Windows finds the end of the pages of its stack that are in use. The next ones are new,
                // and new pages are full of zeros: a stack probe writes one to the start of each.
                let used = STACK & !0xfff;
                s.store(0x10, 8, used.into());
                (1..=64).for_each(|page| s.store(used - page * 0x1000, 1, 0));
                s
            })
            .collect();
        let mut emu = Emulator::new(&image, 0, 0);
        let mut ends: BTreeMap<String, usize> = BTreeMap::new();
        let (mut lifted, mut open, mut compared, mut strange) = (0, 0, 0, 0);
        let all: Vec<_> = functions(&image).into_iter().filter(|f| !f.stub).collect();
        for f in &all {
            // Also those with places that are not modelled: whatever does not come there has to be right.
            let Ok(l) = lift(&image, f.addr, &Limits { holes: true, ..Limits::default() }) else { continue };
            lifted += usize::from(l.holes.is_empty());
            open += usize::from(!l.holes.is_empty());
            let (mut done, mut second) = (false, false);
            let whole = |e: Stop| matches!(e, Stop::Back | Stop::Trap(_));
            for (n, s) in states.iter().enumerate() {
                emu.havoc = if n % 2 == 0 { 0 } else { u128::MAX };
                match both(&mut emu, &l, s, 20_000) {
                    Ok(e) => {
                        done |= whole(e);
                        second |= emu.second.is_some_and(whole);
                        *ends.entry(format!("{e:?}")).or_default() += 1;
                    }
                    Err(e) => {
                        wrong.push(format!("{name} {} at {:#x}, state {n}: {e}", f.name, f.addr));
                        break;
                    }
                }
            }
            compared += usize::from(done || second);
            strange += usize::from(second);
        }
        println!(
            "{name}: {} functions, {lifted} lifted, {open} with places that are not modelled, {compared} compared up to the \
             end, {strange} with strangers in place of the callees; {ends:?}",
            all.len()
        );
        assert!(compared > 0);
    }
    assert!(wrong.is_empty(), "{}\n{}", wrong.len(), wrong.join("\n"));
}
