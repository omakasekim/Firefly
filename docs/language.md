# The language of functions

Firefly lifts machine code to a small language. The prover compares functions in it, agents read and write it, and
`firefly show --form ir` prints it. A file with one function in it usually has the ending `.ffir`; `firefly prove`,
`simplify` and `emulate` read such files.

```firefly
fn add_if @ 0x401000 sysv {
bb0:
  t0:32 = mem32[rdi + 4]
  if t0:32 <s 0 goto bb1 else bb2
bb1:
  trap 3
bb2:
  rax = zx64(t0:32 + rsi[31:0])
  rsp = rsp + 8
  ret mem64[rsp - 8]
}
```

## Functions and blocks

- `fn NAME @ ADDRESS CONVENTION {` begins a function. The convention is `sysv` (Linux, macOS) or `windows`.
- The blocks are named `bb0`, `bb1` and so on, in this order. `bb0` is the entry. A block that begins an address of the
  original can say so: `bb3 @ 0x401020:`.
- A block is a list of statements and ends with exactly one of these:

| End | Meaning |
|---|---|
| `goto bb1` | go on there |
| `if c goto bb1 else bb2` | `c` has one bit |
| `switch e { 0: bb1, 7: bb2, else: bb3 }` | choose by value; `e` has 64 bits |
| `call e then bb1` | call the function at `e`, then go on there |
| `ret e` | return to the address `e` |
| `trap 3` | the processor stops with this exception |

The numbers below 32 are the exceptions of the processor: `trap 0` is a division fault, 1 and 3 are breakpoints, 6 is an
undefined instruction, 13 a protection fault. `trap 41` is `int 0x29`, with which Windows programs end themselves, `trap 254`
stands behind a call that does not come back, and `trap 255` is a place that Firefly has no model for.

## Statements

- `LOCATION = EXPRESSION`
- `mem32[ADDRESS] = EXPRESSION` writes memory, with 8, 16, 32, 64 or 128 bits.
- `havoc LOCATION` puts an unknown value there. It stands for what a processor leaves undefined.

## Locations

- the registers `rax`, `rcx`, `rdx`, `rbx`, `rsp`, `rbp`, `rsi`, `rdi`, `r8` to `r15`, with 64 bits. There are no names for
  parts of them: `eax` is `rax[31:0]`, and an instruction that writes `eax` becomes `rax = zx64(...)`.
- the flags `cf`, `zf`, `sf`, `of`, `pf`, with 1 bit
- `xmm0` to `xmm15`, with 128 bits
- temporaries, `t0:32` for example, with the width behind the colon
- `fsbase` and `gsbase`, which can only be read

## Expressions

Every value is a number of 1 to 128 bits, and arithmetic wraps around. Both sides of an operator have the same width.
From the weakest to the strongest:

| | |
|---|---|
| `==` `!=` `<u` `<=u` `<s` `<=s` `>u` `>=u` `>s` `>=s` | comparison, gives 1 bit; `u` is unsigned, `s` signed |
| `\|` | or |
| `^` | exclusive or |
| `&` | and |
| `<<` `>>u` `>>s` | shifts, with zeros or with the sign |
| `+` `-` | |
| `*` `/u` `%u` `/s` `%s` | |
| `~a` `-a` | in front |
| `a[7:0]` | bits 7 to 0, behind |

`zx64(e)` and `sx64(e)` widen a value with zeros or with its sign, to any width. `ite(c, a, b)` is `a` if `c` is 1, else `b`.
`cat(high, low)` puts two values side by side. `mem32[a]` reads memory, with the lowest byte first.

An expression has at most 1,000 operators one inside of the other. `a + b + c` has two: the first sum is a part of the second.

A constant takes the width of what stands beside it. Where that is not clear it is written with one: `0x5a:32`.

Nothing is undefined. A division by zero gives all ones and its remainder is the dividend, and a shift by the width or more
gives zero (or copies of the sign), as in SMT-LIB. Where a processor would stop instead, the lifted function has a branch to
a `trap`.

## The stack

At the entry `rsp` points to the return address. So a function returns with

```
  rsp = rsp + 8
  ret mem64[rsp - 8]
```

A call is lifted without the return address that it pushes: at `call`, `rsp` is what it was before the instruction, and it
is the same after the call.
