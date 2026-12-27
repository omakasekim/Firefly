# The lifter

`firefly-lift` reads ELF, Mach-O (also one part of a universal file) and PE files, raw code and hexadecimal text, finds
functions, and translates x86-64 functions into the language of `firefly-ir`. A proof is about the translation, so a
translation that is quietly wrong would make every proof worthless. The rule is: exact, or refused with the address, the
instruction and the reason.

## What a lifted function claims

For every state at the entry for which the listed assumptions hold, the IR function does what the code does: the same
registers, flags, memory, calls and ends. What the processor leaves undefined is `Havoc`: any value. The assumptions come
with each result (`Lifted::assumptions`):

- no access to memory faults, also not a misaligned `movaps`, and no other thread changes memory;
- the program does not change its code, and is loaded where it is linked for;
- functions that are called follow the calling convention, return, and leave saved registers and the return address alone;
- read-only memory has the bytes of the file (only where a table or a constant was read);
- some functions do not return: those known by name, and those behind whose call another function begins at once;
- rarer ones: the direction flag, the system flags, the stack probe of Windows.

`Limits::holes` lifts a function although parts are not modelled. Such a place is `trap 255` and is listed; what is shown
of the function then holds only for runs that do not come there. This is off by default.

## How control flow is found

The function is explored with sets of possible values for registers and stack, not by patterns. So jump tables of any
form, `push`/`ret` pairs, jumps into the middle of an instruction, and dispatchers that jump through a table are followed
if the values show all targets. A switch is over the index of its table. If the targets cannot be shown to be all, the
function is refused: "returns to an address that is computed", "the targets are not known".

The graph for reading (`cfg`) exists for refused functions, too. Then it is only a part: `holes` names the places where it
ends, and ways that are open only after such a place, like those of the second round of a loop, are missing elsewhere.

## What is supported

The integer instructions with all flags (AF included), string instructions with their prefixes, BMI1 and BMI2, ADX,
`cmpxchg`, `cmpxchg16b`, `xadd`, and moves, logic, shuffles and integer arithmetic of SSE. Refused are floating point,
AVX, x87, `cpuid`, `rdtsc`, `syscall`, privileged instructions, and code for other processors. Refused are also a few
encodings on which processors or emulators differ, such as a 32-bit `cmpxchg` between registers, or prefixes that
contradict each other.

## How it was checked

- `tests/semantics.rs` goes through every encoding that the decoder knows. Each one the lifter takes is run from random
  and from special states, and registers, flags and memory are compared with Unicorn and with a processor (Rosetta on
  macOS). A golden file keeps the results, so that the test also runs where neither is there: `FIREFLY_TOOLS=1` asks them
  again. The places where one of the two is known to be wrong are listed in the test, each with its reason, and the other
  one has to agree with us there. A second test decodes random bytes and fails if the lifter takes an encoding that the
  first one has not covered.
- `tests/corpus.rs` lifts every function of every sample and compares it with an emulator that goes instruction by
  instruction, from several states.
- `tests/loaders.rs` compares the loaders with the crate `object` and feeds them damaged files.

## Limits

- Only 64-bit x86 code is lifted. Of 32-bit and ARM files the headers are read.
- Rosetta is Apple's translation, not a chip of Intel or AMD. It was not compared with one.
- Object files (`.o`) are not lifted: their addresses mean nothing before linking.
- Functions of a stripped file are found from unwind tables, exports, calls and initialisers. One that is only reached
  through a pointer and has no unwind entry is not found, but can be lifted by giving its address.
