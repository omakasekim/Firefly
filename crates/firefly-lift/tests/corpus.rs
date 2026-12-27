//! The samples in `corpus/`: every function of ours in every build is lifted, does what its instructions do, and the
//! self test of the program still passes.

mod emu;

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

use emu::{BACK, Emulator, Stop, both, start};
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
        let mut state = start(&image, 5);
        let end = emu.run(at, BACK, &mut state);
        assert_eq!((end, state.get(Loc::Reg(0)) as u32), (Stop::Back, 0), "{}", s.file);
    }
}

#[test]
fn every_function() {
    let mut wrong = Vec::new();
    let mut ends: BTreeMap<String, usize> = BTreeMap::new();
    for (s, image) in samples() {
        for (name, at) in addresses(&s, &image) {
            // They leave through the system.
            if matches!(&name[..], "_start" | "start") {
                continue;
            }
            let l = match lift(&image, at, &Limits::default()) {
                Ok(l) => l,
                Err(r) => {
                    wrong.push(format!("{} {name}: {:#x} {}: {}", s.file, r.addr, r.instruction, r.reason));
                    continue;
                }
            };
            for seed in 0..6 {
                let mut emu = Emulator::new(&image, if seed % 2 == 0 { 0 } else { u128::MAX }, 0);
                match both(&mut emu, &l, &start(&image, seed), 20_000) {
                    Ok(e) => *ends.entry(format!("{e:?}")).or_default() += 1,
                    Err(e) => {
                        wrong.push(format!("{} {name}, state {seed}: {e}", s.file));
                        break;
                    }
                }
            }
        }
    }
    println!("{ends:?}");
    assert!(wrong.is_empty(), "{}\n{}", wrong.len(), wrong.join("\n"));
}
