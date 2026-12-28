# The lifter

`firefly-lift` reads ELF, Mach-O (also one part of a universal file) and PE files, raw code and hexadecimal text, finds
functions, and translates x86-64 functions into the language of `firefly-ir`. A proof is about the translation, so a
translation that is quietly wrong would make every proof worthless. The rule is: exact, or refused with the address, the
instruction and the reason.

## What a lifted function claims

For every state at the entry for which the listed assumptions hold, the IR function does what the code does: the same
registers, flags, memory, calls and ends. What the processor leaves undefined is `Havoc`: any value. The assumptions
come with each result (`Lifted::assumptions`):

- no access to memory faults, also not a misaligned `movaps`, and nothing else changes memory while the function runs:
  no other thread, no signal handler, no debugger;
- the program does not change its code, and is loaded where it is linked for;
- functions that are called follow the calling convention and return once, to the place behind the call;
- nothing overwrites the return address and the saved registers on the stack, so the function ends where it returns.
  Nothing else follows from this: once anybody else may have written to the stack, a saved register that is loaded back
  is any value;
- read-only memory has the bytes of the file (only where a table or a constant was read);
- some functions do not return: those known by name, and those behind whose call another function begins at once, or a
  table of which the file says so. If the callee is in the file and its code comes back, or goes where nobody looked,
  neither counts;
- rarer ones: the direction flag, the system flags, exceptions that a handler of the program could go on from, that a
  write to a variable of the file does not hit the stack, and that a stack probe writes only to pages of the stack that
  are new. It writes zeros, and new pages hold nothing else, so its call can be left out.

After a call the lifter knows nothing about the stack but where the function's own frame is. The callee may use what is
below the stack pointer, its arguments on the stack, and on Windows the 32 bytes from the stack pointer on.

`Limits::holes` lifts a function although parts are not modelled. Such a place is `trap 255` and is listed; what is
shown of the function then holds only for runs that do not come there. This is off by default.

## How control flow is found

The function is explored with sets of possible values for registers and stack, not by patterns. So jump tables of any
form, `push`/`ret` pairs, jumps into the middle of an instruction, and dispatchers that jump through a table are
followed if the values show all targets. A switch is over the index of its table. If the targets cannot be shown to be
all, the function is refused: "returns to an address that is computed", "its targets could not be found".

Sometimes the code does not show how far the index of a table goes. A check looks at `al` and the index is `rax`,
because the compiler relies on the caller to have extended the argument; there is no check, because the compiler knows
that `x % 9` is less than 9; or the index is a byte from memory, and only its type in Rust says that it is never more
than 4. Then the size is read from the table itself: one row after the other, as long as they lead to instructions of
this function, up to the next table that a jump goes through or that the file names, and at most 1,024. That is no guess
about what the function does. With each index that was read the processor goes to that place, so nothing is wrong if
there is a row too many, or one too few: every other index leads to a place that is not modelled. The result says so,
and how many rows were read. Without `Limits::holes` such a function is refused, unless each value that the index may
have leads to code.

Names are not believed where the code is there to look at. The stack probes of Microsoft, LLVM, GCC and Rust, which a
function with a large frame calls in the middle of its own work, are known by their instructions, and so are the thunks
through which compilers make indirect calls. For an import there is only the name, and then the assumptions say so.

A jump to an address that is not known is a tail call if the stack and the saved registers are as at the entry and the
address was loaded or handed over. If it was calculated, comes from a table in the file, or lay in the function's own
frame where something may have changed it, it may lead back into the function, and that is refused. Refused are also
calls of `setjmp`, `vfork` and others that may return twice, and code that the program has put on its stack.

A constant is read from the file only if nobody writes to its place before the function runs. That leaves out more than
one would think:

- PE: what the load configuration names, such as the stack cookie and the functions that check indirect calls, and the
  number of the thread-local storage;
- ELF: what the dynamic linker fills in, the last page of a sealed range (RELRO) that ends in the middle of it, all of
  that range in programs that start themselves or have functions which choose an address at the start (IFUNC), and pages
  that two segments share;
- Mach-O: what dyld binds, sealed segments of files that dyld does not load, and the lists of the Objective-C runtime;
- everywhere: what lies behind the bytes of the file.

The graph for reading (`cfg`) exists for refused functions, too. Then it is only a part: `holes` names the places where
it ends, and ways that are open only after such a place, like those of the second round of a loop, are missing
elsewhere.

## What is supported

The integer instructions with all flags (AF included), string instructions with their prefixes, BMI1 and BMI2, ADX,
`cmpxchg`, `cmpxchg16b`, `xadd`, and moves, logic, shuffles and integer arithmetic of SSE. Refused are floating point,
AVX, x87, `cpuid`, `rdtsc`, `syscall`, privileged instructions, and code for other processors. Refused are also a few
encodings on which processors or emulators differ, such as a 32-bit `cmpxchg` between registers, prefixes that
contradict each other, or `f3 41 90`, which does nothing on a processor of Intel and exchanges two registers on one of AMD.

## How it was checked

- `tests/semantics.rs` goes through every encoding that the decoder knows. Each one the lifter takes is run from random
  and from special states, and registers, flags and memory are compared with Unicorn and with a processor (Rosetta on a
  Mac with a chip of Apple). A golden file keeps the results, so that the test also runs where neither is there:
  `FIREFLY_TOOLS=1` asks them again. The places where Unicorn or Rosetta is known to be wrong are listed in the test, each
  with its reason, and the other one has to agree with us there. A second test decodes random bytes and fails if the
  lifter takes an encoding that the first one has not covered.
- With every change that test also runs on a chip of Intel or AMD, on a computer of GitHub and from other states each time.
  Nothing is excused there. Jumps, calls and addresses with `fs` or `gs` are left out, so these were compared with Unicorn
  only. A chip has to refuse an operand of 16 bytes that is not aligned: that is the first of the assumptions above.
- Before the first release five chips were asked: Intel Core i7-8700B and Xeon 6975P-C, AMD EPYC 7763, 9V45 and 9V74. All but
  the 9V45 also ran 3.4 million cases with odd prefixes and random changes, which `FIREFLY_ODD` makes. Two encodings that no
  compiler writes were not the same on all of them: `f3 41 90`, and a 64-bit `movbe` with the prefix `66`, which the i7
  does not know. Firefly had taken both without a word. Now they are refused.
- `tests/corpus.rs` lifts every function of every sample and compares it with an emulator that goes instruction by
  instruction, from several states. What a single instruction means the emulator has from the lifter, so this test is
  about what the lifter concludes from the function as a whole. Each function runs twice: with the functions that it
  calls, and with strangers in their place. These change everything that the calling convention lets them: registers,
  flags, the stack below the return address, what a callee owns above it, and a byte where each argument points to.
- The same test goes over any other program: `FIREFLY_FILES=a:b cargo test --release --test corpus other_files`. It is
  not part of the usual run. It went over the standard libraries of Rust 1.100 for Windows (GNU and Microsoft) and Linux
  and over eleven programs of macOS, 20,177 functions. 19,627 of them were lifted completely, and 550 with places that
  are not modelled. From at least one of six states 19,394 of them came to an end, 16,884 also with strangers, and there
  was no difference. A way that none of these runs took has not been compared.
- The tests in `src/value.rs` compare expressions that the lifter has shortened with the long ones on random values, and
  check that no operator on sets of values loses one that is possible.
- `tests/functions.rs` has the hard cases: values that a callee may change, code that is almost a stack probe (every bit
  of the real ones is turned once), thunks, calls written by hand, jumps that leave the function.
- `tests/tables.rs` has tables whose size the code does not show, as clang made them and in a file of each kind: two of
  them one behind the other, rows that are none, tables of functions, and tables that would take too much time or
  memory. Besides, 448 small functions with a `switch` over all integer types, built by Apple clang 21 with six levels
  of optimization, ran on a processor (Rosetta) and lifted, with 400 inputs each. All 1,075,200 results were the same.
  That comparison is not part of the repository.
- `tests/loaders.rs` compares the loaders with the crate `object`, checks for each place that a loader writes to that
  its value is not believed, and feeds them damaged files.

## Limits

- Only 64-bit x86 code is lifted. Of 32-bit and ARM files the headers are read.
- Whole functions were not compared with a chip of Intel or AMD, only single instructions.
- Object files (`.o`) are not lifted: their addresses mean nothing before linking.
- A function that was made to take long is given up after 5,000,000 steps or 1,000,000 values to remember. That is about
  ten seconds and less than 500 MB. Of 13,000 functions of real programs none came to a quarter of it.
- Functions of a stripped file are found from unwind tables, exports, calls and initialisers. One that is only reached
  through a pointer and has no unwind entry is not found, but can be lifted by giving its address.
