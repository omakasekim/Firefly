# The C text

Firefly shows every function as C. This text is there for reading: the checks work on the intermediate representation
([language.md](language.md)), and the text is made from the form that passed them. The part that writes it is tested, not
proven: a test compiles the text of random functions with a C compiler and compares what they do with the interpreter.

What it leaves out, because no caller and no callee can use it:

- where a register of the caller is stored at the start and loaded again before the return. Between that the register is a
  variable of the function;
- changes of `rsp`, if it is known at every place how far it is from where it was at the entry, and `rbp` or another register that
  gets an address in the function's own memory at the start and keeps it: the address stands where the register is used;
- flags and registers that a callee may change, at the end of a function;
- what stays in `rax`, `rdx` or `xmm0`, if on some way to the end it is what the caller had there. A function whose `rax`
  is left out is a `void` one;
- what is in registers for arguments, `rax` or `r10` at a call, if the function that is called does not read it;
- what is stored on the stack and never read there;
- steps of the processor in between: a value that is read once is written where it is read.

What it adds, because the code shows it:

- A function goes by its name in the file. If that is no name in C, such as `foo.cold`, if it means something else there or in
  this text, such as `int` or `edi`, or if several functions have it, the address comes behind it: `foo_cold_6e9`. That also
  goes for names with two underscores in front, or with one and a capital letter: C leaves them to compilers, and every
  compiler has its own. What many programs have stays as it is, such as `__stack_chk_fail`, `__cxa_throw` and the names of
  C++ and Rust. A function without a name is `sub_6e9`.
- A parameter is a number with as many bits as are read of it. `ecx` and `cl` are the names of the lower 32 and 8 bits of
  `rcx`, as in assembly.
- A parameter is a pointer such as `u32 *rdi` if the function only reads and writes values of one size with it.
- A variable that holds nothing but addresses of values of one size is a pointer too: `u32 *v0`, and `v0++` is the next value.
- An argument that the function keeps over a call goes by its own name before and after it.
- The memory of a function on the stack is one array of bytes, `frame`. The code does not say where one variable ends and the
  next one begins. What lies above it is told from `rsp` at the entry: `*(u64 *)rsp` is the return address.
- An address that is a number and something small is a table: `((u64 *)0x2b20)[i]`.
- A comment behind a number says what it stands for: the text at that address, or the function with that hash.
- The result has the smallest type that holds what is returned, `bool` if it is always 0 or 1.
- A comment before the end, such as `/* left in rdx: edi & esi */`, names a new value in `rdx` or `xmm0`, and `rdx` itself if it
  was set further above. It can be a second result, or only what a computation left behind.
- Values that only hold small numbers have a small type.
- A loop whose first block does nothing but test is a `while`, one that only its last test repeats a `do ... while`, and any
  other a `for (;;)` with its `break`s. Conditions stay where the code has them.

These types come from the code, which does not say everything that the source said. An `int` is a `u32` here, with a cast to
`i32` where the sign matters. A parameter that is never read is missing if no other one follows it, and a structure is a
number to which offsets are added.

A call of a function in the same file has the arguments that this function reads. For the functions of the C library, of POSIX
and of Windows that programs use most, about 850, Firefly knows how many arguments they take and which of them are addresses: a
`void *` in a declaration is such an address. For any other function the arguments are the registers that are set right before
the call, in the code itself or in its simplified form, which can be too many. Behind them, in a comment, are those that still
hold something from before: `ext(5 /*, rsi, dl */)` may hand on `rsi` and `dl` as well. That cannot be told, and neither can
it of a register that the function itself never looks at: such a one is not named, and what lies on the stack is not either.
`undefined()` stands for a value that nobody knows, such as what another call has left in a register.

A call through a slot of the import table goes by the name of the import.

## Definitions

With these lines in front, and a declaration for each function that is called, a C compiler takes the text, whatever names the
file has. It has to be told that `main` and the names of the C library mean nothing special, that signed numbers and addresses
wrap around, and that memory can be read as another type than it was written as:
`-std=gnu11 -ffreestanding -fno-strict-overflow -fno-strict-aliasing`.

C leaves open what a shift by the width of a number or more gives, and a division by 0. Firefly means 0 for the first, with the
sign in all bits for `>>` of a signed number, and all ones for the second. In compiled code neither happens: the processor
cuts off the count of a shift, and stops at a division by 0.

```c
#include <stdbool.h>
#include <stdint.h>

typedef uint8_t u8;
typedef uint16_t u16;
typedef uint32_t u32;
typedef uint64_t u64;
typedef unsigned __int128 u128;
typedef int8_t i8;
typedef int16_t i16;
typedef int32_t i32;
typedef int64_t i64;
typedef __int128 i128;

/* Registers and flags of which a function reads what the caller left there. */
u64 rax, rcx, rdx, rbx, rsp, rbp, rsi, rdi, r8, r9, r10, r11, r12, r13, r14, r15, fsbase, gsbase;
u128 xmm0, xmm1, xmm2, xmm3, xmm4, xmm5, xmm6, xmm7, xmm8, xmm9, xmm10, xmm11, xmm12, xmm13, xmm14, xmm15;
bool cf, zf, sf, of, pf;

static inline u8 rotl8(u8 x, int n) { return x << n | x >> (8 - n); }
static inline u8 rotr8(u8 x, int n) { return x >> n | x << (8 - n); }
static inline u16 rotl16(u16 x, int n) { return x << n | x >> (16 - n); }
static inline u16 rotr16(u16 x, int n) { return x >> n | x << (16 - n); }
static inline u32 rotl32(u32 x, int n) { return x << n | x >> (32 - n); }
static inline u32 rotr32(u32 x, int n) { return x >> n | x << (32 - n); }
static inline u64 rotl64(u64 x, int n) { return x << n | x >> (64 - n); }
static inline u64 rotr64(u64 x, int n) { return x >> n | x << (64 - n); }

/* A value that the processor leaves open, or that is not modelled. */
u64 undefined(void);

/* What a computed address is taken for where it is called. */
typedef u64 fn();
```
