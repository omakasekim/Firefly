# The triage

`firefly-triage` says what a file is, what it holds and what it hides. Nothing is run, unpacked or sent anywhere.

```sh
firefly triage sample.exe                      # what stands out, and what to look at first
firefly triage sample.exe --rules my.yar       # with YARA rules
firefly triage sample.exe --json               # everything, for programs
```

`firefly run` does it too and puts it into the report. What it knows about a function (strings, constants, names behind hashes)
stands beside that function, and an agent is told. Over MCP the tools are `triage_binary` and `list_strings`.

| Part | What it finds |
| --- | --- |
| hashes | MD5, SHA-1, SHA-256, CRC-32, the usual hash of a PE file's imports |
| headers | time stamp, protections, compiler, build id, debug file, whether there is a signature, data behind the end |
| sections | place, size, rights, entropy, MD5 |
| strings | ASCII, UTF-8, UTF-16; strings that code builds on the stack; behind Base64, ROT13, or one key by xor or add |
| indicators | URLs, domains, addresses, e-mail, paths, registry, mutexes, pipes, commands, wallets, each also defanged |
| constants | tables of ciphers, hashes and checks, and the same numbers inside the instructions of a function |
| API hashes | 15 algorithms over some 650 names of Windows functions |
| packers | names of sections, marks, entropy, missing imports, programs inside the file |
| YARA | rules through YARA-X, if built with `--features yara` |

All of it ends in one list of findings, each with a weight from 0 to 100 that says what to look at first. A finding is
marked `sure` if it states what is in the file. The others are signs, which harmless programs show, too. No finding says
that a file is malicious, and an empty list does not say that it is harmless.

## Limits

- Strings behind one key are found only if they contain one of a list of telling words (`http://`, `kernel32`, ...).
  Longer keys and real ciphers are not broken.
- Instructions are read in a row from the start of each function, so junk between them can hide or invent a constant.
- An API hash is `sure` if at least two different ones of the same algorithm are there. One alone may be chance.
- The check of a Monero address is not computed; its form has to do.
- A signature is only seen, not checked.
- 32-bit x86 files get the triage, too, but functions are found and lifted only in 64-bit ones.

## YARA

YARA-X (BSD-3-Clause) brings a WebAssembly compiler and with it a few hundred crates and minutes of building, and needs Rust 1.95, so it is an
option: `cargo build --release --features yara`. Without it, rules that are given end in an error that says so. `include`
is switched off, so that rules of strangers cannot read other files.
