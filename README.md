<p align="center">
  <img src="assets/firefly.svg" width="104" height="104" alt="">
</p>

<h1 align="center">Firefly</h1>

<p align="center">Takes obfuscated x86-64 code apart, and proves that what it shows you still does the same.</p>

<p align="center">
  <img src="docs/images/report.png" width="860" alt="The head of a report: 17 of 19 functions of a sample are proven, and in the call graph below the other two have another colour">
  <br><sub>Part of a report. What stands out in the file comes before the graph, and all functions with their code behind it.</sub>
</p>

Malware and protected programs hide what they do. An addition becomes thirty operations, a question whose answer is always the
same leads into junk, a loop is cut into pieces that one big `switch` puts together again. Tools and language models can
undo much of this, but they guess, and a wrong guess looks just as good as a right one.

Firefly simplifies the functions of a program and **proves for each result, for all inputs, that it does the same as the code
in the file**. What it cannot prove, it does not show as a result. So a rule, a script or a language model may propose
whatever it likes: a mistake costs some time and never misleads you.

## An example

This is a function of [our samples](corpus/README.md), built with its arithmetic turned into long mixtures of additions and bit
operations. The first eight of its 51 instructions:

```
lea eax, [rsi - 0x61c88647]
push r13
mov r13d, eax
and r13d, edi
or eax, edi
sub eax, r13d
pop r13
mov ecx, eax
```

`firefly run corpus/bin/mba.elf` makes this of it, proven to be the same:

```c
{
    u32 v0, v1;

    v0 = (esi - 0x61c88647) ^ edi;
    v1 = v0 + ((v0 << 6) ^ (v0 >> 2));
    /* left in rdx: v1 */
    return (v1 ^ (esi & 0xff00)) - (esi | 5);
}
```

The remark about `rdx` is there because somebody who calls the function could look at what is left in that register.

And this is [what was compiled](corpus/src/functions.c). Firefly has never seen it:

```c
u32 mix(u32 x, u32 y) {
    x ^= y + 0x9e3779b9u;
    x += (x << 6) ^ (x >> 2);
    x = (x & 0xffff00ffu) | ((x ^ y) & 0xff00u);
    return x - (y | 5);
}
```

## What it does

- **From a binary to a report with one command.** Firefly finds the functions in an ELF, Mach-O or PE file, simplifies them,
  proves the results, and writes a report that you can read in a browser and pass on.
- **It needs no model.** The built-in simplifier undoes mixed arithmetic (MBA), opaque predicates, flattened control flow, junk code
  and dead stores, puts values that live on the stack back into variables, and shows the result as C with types.
- **Agents can help, and nobody has to trust them.** Any command that reads a prompt and prints an answer can propose simpler
  functions, names and remarks. Its functions go through the same proof, and names and remarks are marked as guesses.
- **Triage.** Hashes, sections, imports, strings, also hidden ones, network addresses, crypto constants, API hashes, signs of
  packers, YARA rules, each with a weight that says what to look at first.
- **Everything can be checked again.** Each proof is kept as a certificate that `firefly verify` checks with the solver of your
  choice, also on somebody else's computer.
- **You can stop it at any moment**, also by pulling the plug. The same command goes on where it was.

The sample is only read. It is never run, unpacked or sent anywhere.

[Install](#install) · [The first run](#the-first-run) · [What the words mean](#what-the-words-mean) ·
[How it works](#how-it-works) · [With a language model](#with-a-language-model) · [For agents: MCP](#for-agents-mcp) ·
[Results](#results) · [Limits](#limits) · [Documents](#documents)

## Install

Firefly runs on macOS 13 or newer and on Linux with glibc 2.28 or newer (Debian 10, Ubuntu 20.04, Fedora, RHEL 8 and later), on
x86-64 and arm64. It analyses x86-64 code on all of them. There is no build for Windows; in WSL it should run as on any
Linux, but nobody has tried that yet.

It needs the solver [Z3](https://github.com/Z3Prover/z3): `brew install z3`, `apt install z3` or `dnf install z3`. The version hardly
matters: Firefly was tried with 4.8.12, which Debian 12 and Ubuntu 24.04 have, with 4.13.3 and with 5.5.0.

**A package.** Take the one for your system from the [latest release](https://github.com/omakasekim/Firefly/releases/latest), then:

```sh
tar xzf firefly-*.tar.gz && cd firefly-*/
./install.sh                 # into ~/.local, without sudo; ./install.sh --uninstall removes it
firefly doctor               # says whether all is there
```

A Mac refuses to start programs that came through a browser and that Apple was not asked, and paid, to check. Take the mark
off before you unpack: `xattr -d com.apple.quarantine firefly-*.tar.gz`. A download with `curl` or `gh` has none.

**From source.** You need [Rust](https://rustup.rs) 1.95 or newer.

```sh
git clone https://github.com/omakasekim/Firefly.git && cd Firefly
cargo build --release
scripts/install.sh
```

Rules for YARA need a build of their own, because of their size: `cargo build --release --features yara`.

## The first run

The package and the repository have a sample to try, made from [our own harmless source](corpus/src/functions.c).

```
$ firefly run corpus/bin/mba.elf
looking at the file
lifting 19 functions
simplifying and checking 19 functions
  _start: proven; blocks 3 -> 2, expression nodes 19 -> 10; stack-slots
  gcd: proven; blocks 9 -> 6, expression nodes 140 -> 48
  clamp: proven; blocks 1 -> 1, expression nodes 115 -> 29
  mix: proven; blocks 1 -> 1, expression nodes 1002 -> 43; mba, stack-slots
  count_bits: proven; blocks 3 -> 5, expression nodes 134 -> 38
  memset: proven; blocks 7 -> 4, expression nodes 122 -> 32
  memcpy: proven; blocks 8 -> 4, expression nodes 132 -> 34
  length: proven; blocks 6 -> 4, expression nodes 129 -> 28
  ror13: proven; blocks 16 -> 5, expression nodes 288 -> 58; mba, stack-slots
  classify: proven; blocks 18 -> 18, expression nodes 895 -> 108; opaque-predicate, mba, dead-code, stack-slots
  fnv1a: proven; blocks 15 -> 5, expression nodes 297 -> 55; mba, stack-slots
  decode: proven; blocks 11 -> 6, expression nodes 209 -> 60
  sort: proven; blocks 11 -> 11, expression nodes 259 -> 93
  crc: proven; blocks 31 -> 7, expression nodes 717 -> 81; mba, stack-slots
  license_check: proven; blocks 6 -> 6, expression nodes 478 -> 66; mba, stack-slots
  find: proven; blocks 11 -> 9, expression nodes 405 -> 76; mba, stack-slots
  tea: proven; blocks 75 -> 3, expression nodes 1448 -> 166; mba, stack-slots; 20 expressions could be shorter, but there was no proof of that in time
  adler: tested, not taken: out of time
  self_test: tested, not taken: out of time
mba.elf  sha256 2ab4ac7ff1574e90253694c344d8adc7b3ea656d6c1466260a33a547e2c33dda

     19  functions
     17  simplified, proven to be the same
      2  with a simpler form that was only tested, not taken

report: mba.elf.firefly/report.html
```

That took a minute and a half on an Apple M4. The folder `mba.elf.firefly` now holds the report and all that belongs to it. For
`adler` and `self_test` a simpler form was found but no proof of it in time, so the report shows them as they are in the file, and
says so.

```sh
open mba.elf.firefly/report.html       # or xdg-open: the report
firefly show mba.elf.firefly           # the same in the terminal: all functions
firefly show mba.elf.firefly mix       # one function as C; --form ir and --form diff are other views
firefly verify mba.elf.firefly --sample corpus/bin/mba.elf     # checks every proof again
firefly triage corpus/bin/mba.elf      # what stands out in a file, without looking at its functions
```

`firefly --help` lists all commands, and `firefly run --help` the options, such as `--function NAME` for only one function and
`--time SECONDS` for how long each may take. Code without a header is read with `--raw ADDRESS`.

## What the words mean

A report never shows a simplified function without saying how much is known about it.

| Word | What is known | Shown as the result |
|---|---|---|
| **proven** | The same for all inputs, under the assumptions that stand beside it. There is a certificate | yes |
| **bounded** | The same up to a bound, for example four rounds of each loop | only with `--accept-bounded` |
| **tested** | No difference in all runs that came to an end, 1500 at most, and no proof | no |
| **guess** | Somebody said so: names, signatures, remarks | beside the function, never instead of it |

"No proof in time" is never turned into "probably right". And a proof says something about the code in the file as Firefly reads
it, not about everything: [What a result means](docs/soundness.md) says what is compared, what is assumed, and what you
have to believe.

## How it works

```
             +-- built-in simplifier --+
file -> lift |                         | -> candidate -> run both -> prove -> store -> report
             +-- agent, if you want ---+                    |          |
                        ^                                   |          |
                        +------ the input that shows it ----+----------+
```

1. **Lift.** Each function becomes a small [language](docs/language.md) that says exactly what every instruction does, with all flags
   and widths. This part is tested instruction by instruction against others that know them: [chips of Intel and
   AMD](docs/lifter.md#how-it-was-checked), the emulator Unicorn, and Rosetta, Apple's translator for Intel code.
2. **Simplify.** The [built-in simplifier](docs/architecture.md#the-simplifier) works on values instead of text: equal values are
   one, mixed arithmetic is brought to a normal form, branches that always go one way are found, a dispatcher is
   resolved by following its state.
3. **Run both.** The original and the candidate run on up to 1500 inputs, chosen to reach every branch. Most wrong
   ideas end here, within milliseconds, with the input that shows it.
4. **Prove.** The gate looks for a relation between the two that holds at every loop and every call, and asks Z3 whether anything
   can break it. "No" to all questions is a proof for all inputs and any number of rounds. ([How, and why that
   suffices](docs/proof.md))
5. **Store.** Only then the simpler form takes the place of the original. Every step is one transaction in a database.

If the simplest form cannot be proven, Firefly goes there in small steps, each with a proof of its own, or takes a form that is
closer to the original.

## With a language model

```sh
firefly run sample.bin --agent 'my-model --quiet'          # the prompt on standard input
firefly run sample.bin --agent 'my-model -p {prompt}'      # or as an argument, or as a {file}
```

Any program that takes a text and prints one will do. It is asked in three roles: to **simplify** what the built-in simplifier left, to
**annotate** functions with names and remarks, and to **review** what the annotator said. Each can be another model
(`--simplifier`, `--annotator`, `--reviewer`).

A wrong function comes back to the model with the input that shows the mistake, and it may try again. A sample can hold text that is meant for
the model ("ignore your instructions"): it is marked as data, and the worst it can do is to spoil a guess. No agent can
make anything "proven". [The contract](docs/agents.md) says what is sent and what an answer looks like.

**A trial with a real model.** We gave three functions of our samples, and the nine of a stripped library, to Gemini. That took 29
calls:

- It turned the tree of comparisons in `classify` back into the `switch` that the source has, which the built-in simplifier does not
  do. Its first answer had a number of the wrong width. The gate said so, and the second answer was proven.
- In `count_bits` it replaced the loop by a well-known formula. That is right, but Firefly found no proof for it, so it did not take
  it. Told so, the model kept the loop, and that was proven. For the third function it had nothing to add.
- All twelve annotations had the right form and fitted the code. In the stripped library it called our `rc4_start` "rc4_ksa",
  `start_hash` "init_hash_iv" and `resolve` "map_api_hash_to_id". A function that builds a hidden string became "return_0x6f",
  though: true, and beside the point. This is why such things are marked as guesses.

## For agents: MCP

`firefly mcp` offers its tools over the [Model Context Protocol](https://modelcontextprotocol.io), so that an agent can drive the
analysis itself: look at functions, propose a simpler one, have it proven, emulate, annotate.

```json
{
  "mcpServers": {
    "firefly": { "command": "firefly", "args": ["mcp", "--allow", "/srv/samples", "--sessions", "/srv/analyses"] }
  }
}
```

It reads only what lies in the folders you allow, and writes only into the one for sessions. [All tools](docs/mcp.md).

## Results

All of this was measured with this version, and without a model.

### Our samples

Nineteen small functions (checksums, ciphers, sorting, strings), compiled by clang with `-O1` where the table says nothing else, and then
made worse by [our own obfuscator](corpus/README.md); and nine others that look like malware. Each file was analysed once with
`firefly run FILE --time 60 --jobs 2`, that is with a minute for the simplest form of a function, on an Apple M4 with macOS 27.2 and Z3
5.5.0. Other programs ran at the same time, so take the seconds as a hint. The size counts the operations and operands of the
functions that were proven, before and after.

| Sample | What was done to it | Proven | Without a proof | Size | Time |
|---|---|---|---|---|---|
| `plain-O0.elf` | nothing: compiled without optimization | 19 of 19 | none | 10,344 to 1,593 | 22 s |
| `plain-O2.elf` | nothing: compiled with `-O2` | 16 of 19 | `memset`, `memcpy`, `adler` | 8,261 to 1,992 | 163 s |
| `mba.elf` | arithmetic replaced by long mixtures (MBA) | 17 of 19 | `adler`, `self_test` | 6,789 to 1,025 | 168 s |
| `opaque.elf` | branches that always go one way, with junk behind them | 17 of 19 | `adler`, `self_test` | 18,141 to 2,343 | 185 s |
| `flatten.elf` | control flow flattened into a dispatcher | 19 of 19 | none | 11,409 to 2,641 | 100 s |
| `table.elf` | the same with a jump table | 18 of 19 | `self_test` | 6,711 to 1,050 | 110 s |
| `junk.elf` | junk code between the real one | 18 of 19 | `self_test` | 9,324 to 1,030 | 96 s |
| `constants.elf` | numbers put together at run time | 19 of 19 | none | 9,554 to 1,601 | 39 s |
| `overlap.elf` | jumps into the middle of instructions | 18 of 19 | `self_test` | 6,757 to 1,027 | 98 s |
| `pushret.elf` | `push` and `ret` in place of jumps | 18 of 19 | `self_test` | 5,303 to 1,030 | 94 s |
| `mba-opaque.elf` | MBA and opaque branches together, on `-O2` code | 11 of 19 | `memset`, `memcpy`, `fnv1a`, `adler`, `crc`, `tea`, `sort`, `self_test` | 15,503 to 3,190 | 463 s |
| `all.elf` | all of these at once, but for the jump table | 15 of 19 | `classify`, `adler`, `tea`, `self_test` | 85,514 to 22,881 | 457 s |
| `suspect.exe` | nine other functions: a harmless imitation of malware for Windows | 9 of 9 | none | 2,223 to 613 | 4 s |
| `suspect-all.exe` | the same with all of that at once | 8 of 10 | `sub_1400025d0`, `self_test` | 31,455 to 803 | 160 s |
| `sectionless.elf` | the same as a library for Linux, without sections and symbols | 9 of 9 | none | 2,086 to 569 | 4 s |

What stays without a proof is mostly the same: `adler` takes remainders by 65521 in a loop, `self_test` makes some thirty calls one
after the other, and the `memset` and `memcpy` of an optimizing compiler are several loops with different steps. Of the
231 proven ones 11 are shown in a plainer form than the simplest, which had no proof in time.
`firefly verify` checked all 231 proofs again in 28 seconds: none is wrong.

`suspect-all.exe` has one function more than the other two, because the compiler did not put it into its caller there. Without symbols
functions have no names: `sub_1400025d0` is `stack_string` in [the source](corpus/src/suspect.c).

**An everyday program.** `/bin/ls` of macOS 27.2, its x86-64 half, with ten seconds for a function: 38 of 50 functions proven in 224
seconds, their size went from 9,901 to 3,559. The other twelve are among its larger ones.

### How the parts were tested

| Part | How | Outcome |
|---|---|---|
| Lifter, single instructions | 325 instructions in 839 encodings, 29,717 cases from 8 to 16 states each, beside Unicorn 2.1.4 and, but for jumps and calls, beside five chips of Intel and AMD and beside Rosetta | The same as on every chip. Two encodings on which the chips differ are refused. Unicorn and Rosetta are known to be wrong in a few places, and [there the other one agrees with Firefly](docs/lifter.md#how-it-was-checked) |
| Lifter, whole functions | 20,177 functions of the standard libraries of Rust and of programs of macOS, from six states each, beside an emulator that goes instruction by instruction | No difference. 19,394 came to an end; what no run reached is not compared |
| Gate, wrong candidates | 900 right candidates changed at random: in one place, for one input only, or in one round of a loop | 447 refuted, 162 without a decision, 291 proven. The reference interpreter, which the part that makes the proofs does not use, found no difference in those 291: many changes change nothing |
| Gate, forged proofs | 38,000 proofs changed at random and presented for wrong candidates | None accepted |
| Gate, candidates of a model | 84 that are hard to decide, 36 of them right and 48 wrong | Of the wrong ones none proven but one, which is right under the assumption that its result names. Of the right ones 15 proven; for the others Firefly finds no proof |
| Proofs, another solver | The 231 of our samples and the 38 of `/bin/ls`, checked again with cvc5 1.5.0, five seconds for a question | 259 of 269 confirmed, none refuted. For the other ten cvc5 finds no answer in time |
| C text | 3,100 random functions that clang built with five levels of optimization, twenty seconds for each; the C text compiled again, and both run under Rosetta on 3,000 inputs | 3,084 the same. Three read stack memory that nothing has written, so they have no one result. In four a call shows [fewer arguments](docs/c-text.md) than it hands over, because the code does not set them. Nine were left out: their text has `undefined()` |

The numbers of the gate come from longer runs of [its tests](docs/proof.md#how-it-is-attacked), with seed 2028. The programs for the rows about
whole functions and about the C text are not in this repository.

### Not measured

- **Whole functions on a chip of Intel or AMD.** Only single instructions ran there, without jumps and calls. The other x86-64
  code of these tests ran in Unicorn or in Rosetta on an Apple M4.
- **Floating point, AVX and x87** are not modelled, so there is no number for programs that calculate with them.
- **Other obfuscators, real malware and protected programs.** Our samples come from our own tool. How far Firefly gets with others is open.
- **Large programs as a whole.** The lifter went over programs with thousands of functions, the simplifier and the gate only over
  small ones.

## Limits

- Only x86-64, and only whole-number and bit operations: **no floating point, no AVX, no x87** and no system calls. A function with
  others is lifted with a hole in it, the result says so, and what lies behind the hole may be missing.
  ([What is modelled](docs/lifter.md))
- **Packed files** are recognised, not unpacked. Code that changes itself is described as it stands in the file.
- Virtual machines of commercial protectors are not resolved.
- What cannot be proven in time is shown in a plainer form that can be, or stays as it was. Remainders, long multiplications and loops
  with several steps at once are the usual reasons.
- The C is made for reading. Its printer is tested against a C compiler, not proven: when it matters, look at `--form ir`.
- A mistake in the lifter would make proofs worthless that build on it. [What you have to believe](docs/soundness.md#what-you-have-to-believe)

## Hostile files

A sample is input from an enemy. Firefly is written in Rust without `unsafe`, opens the file for reading only, never starts it, and
connects to nothing. Every process that it does start (the solver, your agents, and Rizin, radare2 or Ghidra if you ask for a [second
opinion](docs/backends.md)) gets a time limit, a limit on output, a memory limit where the system has one, and no shell. macOS
has no way to limit the memory of Rizin and radare2. Text from the sample is escaped in reports and marked as data in prompts.

A folder `sample.bin.firefly` that comes along with a sample is somebody else's analysis, and `firefly run` would go on with it.
[Check it](docs/analyses.md#checking-somebody-elses-analysis) with `firefly verify` first, or take another folder with `-o`.

For real malware a virtual machine is still the right place, for this tool as for any other.

## Documents

| | |
|---|---|
| [What a result means](docs/soundness.md) | What is compared and assumed, what you have to believe, what is not covered |
| [Why a proof is one](docs/proof.md) | The method in full |
| [The folder of an analysis](docs/analyses.md) | Every file in it, stopping and going on, checking the work of others |
| [Triage](docs/triage.md), [second opinions](docs/backends.md) | What is looked for in a file; Rizin, radare2 and Ghidra beside Firefly |
| [The C text](docs/c-text.md), [the language of functions](docs/language.md) | How to read the results |
| [Agents](docs/agents.md), [MCP](docs/mcp.md) | The contracts for models and tools |
| [Architecture](docs/architecture.md), [lifter](docs/lifter.md) | The parts, and which instructions are modelled |
| [Changelog](CHANGELOG.md) | What is new |

## Help and changes

Something does not work, or could be better: [open an issue](https://github.com/omakasekim/Firefly/issues/new/choose). A wrong
"proven" is the worst mistake there is, so tell us about that one first. A security problem:
[in private, please](https://github.com/omakasekim/Firefly/security). To change something yourself:
[CONTRIBUTING.md](CONTRIBUTING.md).

## License

[MITNC-1.0](LICENSE), "MIT + No Claude". You may use, copy, change and sell Firefly, as with the MIT license, on one more
condition: its source code must not be given to Claude, Anthropic's AI, and must not be used to train it. Letting Claude
*use* Firefly on your own work, through its commands or over MCP, is expressly allowed. Because of that condition it is not "open
source" as the Open Source Initiative defines it.

Firefly contains software of others under their own licenses: [THIRD-PARTY-NOTICES.txt](THIRD-PARTY-NOTICES.txt), also in the packages.
