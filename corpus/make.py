#!/usr/bin/env python3
"""Builds the samples: our own C functions, plain and obfuscated in the ways that Firefly undoes.

    python3 corpus/make.py            build all into corpus/bin and write corpus/manifest.json
    python3 corpus/make.py --check    build into a temporary folder and compare with what is there

Needs clang and the LLVM linkers (ld.lld, lld-link, ld64.lld, llvm-dlltool); CLANG and LLD_BIN name others than those on
the path. The same tools give the same files. The obfuscations work on the assembly text of the compiler:

    mba         arithmetic written as mixed boolean arithmetic
    opaque      branches whose condition is always the same, with junk behind the dead side
    junk        instructions without effect
    flatten     blocks behind a dispatcher that compares a state
    table       blocks behind a dispatcher that jumps through a table
    pushret     jumps written as push and ret
    overlap     jumps into the middle of instructions, bytes that hide the next instruction
    constants   immediate values computed from others
"""

import argparse
import filecmp
import json
import os
import random
import re
import shutil
import struct
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
TARGETS = {
    "elf": "x86_64-unknown-linux-gnu",
    "macho": "x86_64-apple-macos11",
    "pe": "x86_64-pc-windows-msvc",
}
FLAGS = ["-ffreestanding", "-fno-builtin", "-fno-stack-protector", "-mno-red-zone", "-fcf-protection=none",
         "-fno-ident", "-fno-addrsig", "-nostdinc", "-Wall", "-Werror", "-mno-stack-arg-probe"]

R64 = "rax rcx rdx rbx rsp rbp rsi rdi r8 r9 r10 r11 r12 r13 r14 r15".split()
R32 = "eax ecx edx ebx esp ebp esi edi".split() + [f"r{i}d" for i in range(8, 16)]
R16 = "ax cx dx bx sp bp si di".split() + [f"r{i}w" for i in range(8, 16)]
R8 = "al cl dl bl spl bpl sil dil".split() + [f"r{i}b" for i in range(8, 16)]
NUMBER = {name: n for names in (R64, R32, R16, R8) for n, name in enumerate(names)}
NUMBER |= {"ah": 0, "ch": 1, "dh": 2, "bh": 3}
SCRATCH = [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]
WRITES_FLAGS = re.compile(r"^(add|sub|and|or|xor|cmp|test|neg|imul|mul|popcnt|ucomis|comis)[bwlqsd]*$")
READS_FLAGS = re.compile(r"^(j(?!mp)|set|cmov|adc|sbb|pushf|lahf|rc[lr])")


class Function:
    def __init__(self, name, lines, local):
        self.name = name
        self.lines = lines
        self.local = local
        self.count = 0
        self.done = {}

    def label(self):
        self.count += 1
        return f"{self.local}fx_{self.name.lstrip('_')}_{self.count}"

    def note(self, what):
        self.done[what] = self.done.get(what, 0) + 1

    def flags_free(self):
        """For each line whether no later instruction reads the flags that are there before it."""
        lines = self.lines
        where = {l[:-1]: i for i, l in enumerate(lines) if is_label(l)}
        live = [False] * (len(lines) + 1)
        for _ in range(len(lines)):
            old = live[:]
            for i in range(len(lines) - 1, -1, -1):
                after = live[i + 1]
                if is_code(lines[i]):
                    op, args = split(lines[i])
                    if op.startswith("j"):
                        after = live[where[args]] if args in where else False
                        after = after or (op != "jmp" and live[i + 1])
                    elif op.startswith("ret"):
                        after = False
                    if READS_FLAGS.match(op):
                        after = True
                    elif WRITES_FLAGS.match(op) or op.startswith("call"):
                        after = False
                live[i] = after
            if live == old:
                break
        return [not l for l in live]


def is_label(line):
    return re.match(r"^[\w.$]+:$", line) is not None


def is_code(line):
    return line.startswith("\t") and not line.startswith("\t.")


def split(line):
    parts = line.split(None, 1)
    return parts[0], parts[1].strip() if len(parts) > 1 else ""


def operands(args):
    """`8(%rax,%rcx,2), %edx` to its two parts."""
    out, depth, at = [], 0, 0
    for i, c in enumerate(args):
        depth += (c == "(") - (c == ")")
        if c == "," and depth == 0:
            out.append(args[at:i].strip())
            at = i + 1
    return out + [args[at:].strip()] if args else []


def used(line):
    return {NUMBER[r] for r in re.findall(r"%(\w+)", line) if r in NUMBER}


def code(text):
    """Lines as the compiler writes them."""
    return [l if l.endswith(":") else "\t" + l for l in (x.strip() for x in text.strip().split("\n"))]


def mba(f, rng):
    free = f.flags_free()
    out = []
    for i, line in enumerate(f.lines):
        out.append(line)
        if not is_code(line) or not free[i + 1]:
            continue
        op, args = split(line)
        m = re.match(r"^(add|sub|xor|and|or)([lq])$", op)
        ops = operands(args)
        if not m or len(ops) != 2 or "(" in args or not ops[1].startswith("%"):
            continue
        src, dst = ops
        regs = used(line)
        if 4 in regs or src == dst or src.startswith("$") and not re.match(r"^\$-?\d+$", src):
            continue
        s = rng.choice([r for r in SCRATCH if r not in regs])
        w = m[2]
        t = "%" + (R64 if w == "q" else R32)[s]
        dst64, t64 = f"%{R64[NUMBER[dst[1:]]]}", f"%{R64[s]}"
        body = {
            "xor": f"mov{w} {dst}, {t}\nand{w} {src}, {t}\nor{w} {src}, {dst}\nsub{w} {t}, {dst}",
            "add": f"mov{w} {dst}, {t}\nand{w} {src}, {t}\nxor{w} {src}, {dst}\nlea{w} ({dst64},{t64},2), {dst}",
            "sub": f"mov{w} {dst}, {t}\nnot{w} {t}\nand{w} {src}, {t}\nxor{w} {src}, {dst}\nadd{w} {t}, {t}\n"
                   f"sub{w} {t}, {dst}",
            "and": f"mov{w} {dst}, {t}\nor{w} {src}, {t}\nadd{w} {src}, {dst}\nsub{w} {t}, {dst}",
            "or": f"mov{w} {dst}, {t}\nand{w} {src}, {t}\nadd{w} {src}, {dst}\nsub{w} {t}, {dst}",
        }[m[1]]
        out.pop()
        out += code(f"pushq {t64}\n{body}\npopq {t64}")
        f.note("mba")
    f.lines = out


def constants(f, rng):
    free = f.flags_free()
    out = []
    for i, line in enumerate(f.lines):
        m = re.match(r"^\tmovl\s+\$(-?\d+), %(\w+)$", line)
        if m and free[i + 1]:
            k = rng.getrandbits(32)
            v = int(m[1]) & 0xffffffff
            kind = rng.randrange(3)
            first = [f"movl ${v ^ k}, %{m[2]}\nxorl ${k}, %{m[2]}",
                     f"movl ${(v - k) & 0xffffffff}, %{m[2]}\naddl ${k}, %{m[2]}",
                     f"movl ${~(v ^ k) & 0xffffffff}, %{m[2]}\nxorl ${k}, %{m[2]}\nnotl %{m[2]}"][kind]
            out += code(first)
            f.note("constants")
        else:
            out.append(line)
    f.lines = out


def places(f, rng, share):
    """Line numbers before which something may be inserted that changes the flags."""
    free = f.flags_free()
    return {i for i, l in enumerate(f.lines) if is_code(l) and free[i] and rng.random() < share}


def dead_code(rng, n):
    out = []
    for _ in range(n):
        a, b = rng.choice(SCRATCH), rng.choice(SCRATCH)
        out.append("\t" + rng.choice([
            f"xorl %{R32[a]}, %{R32[b]}", f"addq ${rng.randrange(1, 999)}, %{R64[a]}", f"notl %{R32[a]}",
            f"leaq {rng.randrange(99)}(%{R64[a]},%{R64[b]},4), %{R64[b]}", f"imull ${rng.randrange(3, 99)}, "
            f"%{R32[a]}, %{R32[b]}", f"rolq ${rng.randrange(1, 60)}, %{R64[a]}", f"movl ${rng.getrandbits(31)}, "
            f"%{R32[a]}", f"bswapq %{R64[a]}", f"sarl $3, %{R32[b]}"]))
    return out


def opaque(f, rng):
    at = places(f, rng, 0.25)
    out, behind = [], []
    for i, line in enumerate(f.lines):
        if i in at:
            x, y, s, t = (rng.choice(SCRATCH) for _ in range(4))
            while s in (x, y):
                s = rng.choice(SCRATCH)
            while t in (x, y, s):
                t = rng.choice(SCRATCH)
            x, y, s4, t4, s, t = R32[x], R32[y], R32[s], R32[t], R64[s], R64[t]
            test, jump = rng.choice([
                # x * (x + 1) is even
                (f"leal 1(%{x}), %{s4}\nimull %{x}, %{s4}\ntestb $1, %{R8[NUMBER[s4]]}", "jne"),
                # a square is 0 or 1 modulo 4
                (f"movl %{x}, %{s4}\nimull %{s4}, %{s4}\ntestb $2, %{R8[NUMBER[s4]]}", "jne"),
                # x | ~x has all bits
                (f"movl %{x}, %{s4}\nnotl %{s4}\norl %{x}, %{s4}\ncmpl $-1, %{s4}", "jne"),
                # 7 * y * y - 1 is no square
                (f"movl %{y}, %{s4}\nimull %{s4}, %{s4}\nimull $7, %{s4}, %{s4}\ndecl %{s4}\nmovl %{x}, %{t4}\n"
                 f"imull %{t4}, %{t4}\ncmpl %{t4}, %{s4}", "je"),
                # (x & y) + (x | y) = x + y
                (f"movl %{x}, %{s4}\nandl %{y}, %{s4}\nmovl %{x}, %{t4}\norl %{y}, %{t4}\naddl %{t4}, %{s4}\n"
                 f"subl %{x}, %{s4}\ncmpl %{y}, %{s4}", "jne"),
            ])
            bogus, on = f.label(), f.label()
            out += code(f"pushq %{s}\npushq %{t}\n{test}\npopq %{t}\npopq %{s}\n{jump} {bogus}\n{on}:")
            behind += [bogus + ":"] + dead_code(rng, rng.randrange(2, 6)) + [f"\tjmp\t{on}"]
            f.note("opaque")
        out.append(line)
    f.lines = out + behind


def junk(f, rng):
    at = places(f, rng, 0.3)
    out = []
    for i, line in enumerate(f.lines):
        if i in at:
            a, b = rng.choice(SCRATCH), rng.choice(SCRATCH)
            r, q = R64[a], R64[b]
            n = rng.randrange(1, 1 << 30)
            out += code(rng.choice([
                f"pushq %{r}\nmovl ${n}, %{R32[a]}\nrolq $7, %{r}\nsubq ${n}, %{r}\npopq %{r}",
                f"addq ${n}, %{r}\nsubq ${n}, %{r}",
                f"notq %{r}\nnegq %{r}\ndecq %{r}",
                f"xorq ${n}, %{r}\nxorq ${n}, %{r}",
                f"rolq $13, %{r}\nrorq $13, %{r}",
                f"bswapq %{r}\nbswapq %{r}",
                f"xchgq %{r}, %{q}\nxchgq %{r}, %{q}",
                f"pushfq\ntestq %{r}, %{q}\npopfq",
                f"leaq {n}(%{r}), %{r}\nleaq {-n}(%{r}), %{r}",
                f"cmpq %{r}, %{q}\nmovq %{r}, %{r}\nnop",
            ]))
            f.note("junk")
        out.append(line)
    f.lines = out


def overlap(f, rng):
    at = places(f, rng, 0.2)
    out = []
    for i, line in enumerate(f.lines):
        if i in at:
            on = f.label()
            out += code(rng.choice([
                # jmp into its own second byte: inc eax; then dec eax
                "pushq %rax\n.byte 0xeb, 0xff, 0xc0, 0xff, 0xc8\npopq %rax",
                # mov ax, 0x05eb; xor eax, eax; je back into the constant, which is jmp over the e8
                "pushq %rax\n.byte 0x66, 0xb8, 0xeb, 0x05, 0x31, 0xc0, 0x74, 0xfa, 0xe8\npopq %rax",
                f"je {on}\njne {on}\n.byte 0xe8\n{on}:",
                f"jmp {on}\n.byte 0x48, 0xb8, 0xff\n{on}:",
                f"pushq %rcx\nxorl %ecx, %ecx\njrcxz {on}\n.byte 0xe9, 0xc3\n{on}:\npopq %rcx",
            ]))
            f.note("overlap")
        out.append(line)
    f.lines = out


def pushret(f, rng):
    labels = {l[:-1] for l in f.lines if is_label(l)}
    free = f.flags_free()
    out = []
    for i, line in enumerate(f.lines):
        op, args = split(line) if is_code(line) else ("", "")
        if op == "jmp" and args in labels and rng.random() < 0.8:
            r = R64[rng.choice(SCRATCH)]
            if rng.random() < 0.5:
                out += code(f"pushq %{r}\nleaq {args}(%rip), %{r}\nxchgq %{r}, (%rsp)\nretq")
            elif free[i]:
                k = rng.randrange(1, 1 << 20)
                out += code(f"pushq %{r}\nleaq {args}+{k}(%rip), %{r}\nsubq ${k}, %{r}\nxchgq %{r}, (%rsp)\nretq")
            else:
                r = R64[rng.choice(SCRATCH)]
                out += code(f"pushq %{r}\nleaq {args}(%rip), %{r}\npushq %{r}\nmovq 8(%rsp), %{r}\nretq $8")
            f.note("pushret")
        else:
            out.append(line)
    f.lines = out


def depths(f):
    """How far the stack pointer is below its value at the entry, before each line; None if that is not known."""
    where = {l[:-1]: i for i, l in enumerate(f.lines) if is_label(l)}
    depth = [None] * (len(f.lines) + 1)
    todo = [(0, 0)]
    while todo:
        i, d = todo.pop()
        while i < len(f.lines) and depth[i] is None:
            depth[i] = d
            line = f.lines[i]
            i += 1
            if not is_code(line):
                continue
            op, args = split(line)
            m = re.match(r"^\$(-?\d+), %rsp$", args)
            if op in ("pushq", "pushfq"):
                d += 8
            elif op in ("popq", "popfq"):
                d -= 8
            elif op == "subq" and m:
                d += int(m[1])
            elif op == "addq" and m:
                d -= int(m[1])
            elif op.startswith("ret"):
                break
            elif op.startswith("j"):
                if args in where:
                    todo.append((where[args], d))
                elif args.startswith("*"):
                    return None
                if op == "jmp":
                    break
            elif re.search(r"%[re]?sp$", args) and not op.startswith(("cmp", "test")):
                return None
    return depth


def flatten(f, rng, table):
    if any("%rsp" in l and "(" in l and re.search(r"\(%rsp,|,%rsp", l) for l in f.lines if is_code(l)):
        return
    if depths(f) is None:
        return
    # Room for the state below the return address. Nobody here has arguments on the stack.
    out = code("leaq -16(%rsp), %rsp")
    for line in f.lines:
        op, args = split(line) if is_code(line) else ("", "")
        if op.startswith("ret") or op == "jmp" and not args.startswith((f.local, "*")):
            out += code("leaq 16(%rsp), %rsp")
        out.append(line)
    old, f.lines = f.lines, out
    depth, free = measured(f), f.flags_free()
    where = {l[:-1]: i for i, l in enumerate(f.lines) if is_label(l)}

    # Blocks: from a label or from behind a branch to the next one.
    starts = []
    for i, line in enumerate(f.lines):
        previous = next((l for l in reversed(f.lines[:i]) if is_code(l) or is_label(l)), None)
        after = previous is not None and is_code(previous) and split(previous)[0].startswith(("j", "ret"))
        if i == 0 or is_label(line) or is_code(line) and after:
            starts.append(i)
    starts = [i for n, i in enumerate(starts) if depth[i] is not None]
    counts = {}
    for i in starts[1:]:
        if free[i]:
            counts[depth[i]] = counts.get(depth[i], 0) + 1
    if not counts or max(counts.values()) < 3:
        f.lines = old
        return
    level = max(counts, key=lambda d: (counts[d], d))
    flat = [i for i in starts[1:] if depth[i] == level and free[i]]
    states = dict(zip(flat, rng.sample(range(len(flat)) if table else range(1 << 31), len(flat))))
    names = {i: f.label() for i in flat}
    dispatcher = f.label()
    slot = level - 16
    out = []

    def go(target):
        return code(f"movl ${states[target]}, {slot}(%rsp)\njmp {dispatcher}")

    ends = set(starts)
    bodies = {}
    for n, i in enumerate(starts):
        stop = starts[n + 1] if n + 1 < len(starts) else len(f.lines)
        # Lines that cannot be reached, as alignment, stay where they are.
        body, line = [names[i] + ":"] if i in names else [], None
        for j in range(i, stop):
            line = f.lines[j]
            op, args = split(line) if is_code(line) else ("", "")
            to = where.get(args) if op.startswith("j") else None
            if to in states:
                if op == "jmp":
                    body += go(to)
                else:
                    skip = f.label()
                    turn = f.label()
                    body += code(f"{op} {turn}\njmp {skip}\n{turn}:") + go(to) + [skip + ":"]
            else:
                body.append(line)
        last = next((l for l in reversed(f.lines[i:stop]) if is_code(l)), "\tnop")
        op, _ = split(last)
        if not op.startswith("ret") and op != "jmp" and stop < len(f.lines):
            if stop in states:
                body += go(stop)
            elif stop in ends:
                name = next((l[:-1] for l in f.lines[stop:stop + 1] if is_label(l)), None)
                if name is None:
                    name = f.label()
                    names[stop] = name
                body += code(f"jmp {name}")
        bodies[i] = body
    for i in starts[1:]:
        if i in names and not (bodies[i] and bodies[i][0] == names[i] + ":"):
            bodies[i].insert(0, names[i] + ":")
    order = flat[:]
    rng.shuffle(order)
    rest = [i for i in starts if i not in states]
    out = bodies[rest[0]] + [dispatcher + ":"]
    if table:
        name, stop = f.label(), f.label()
        by_state = sorted(flat, key=lambda i: states[i])
        out += code(f"pushq %rax\npushq %rcx\nmovl {slot + 16}(%rsp), %eax\nleaq {name}(%rip), %rcx\n"
                    f"cmpl ${len(flat) - 1}, %eax\nja {stop}\nmovslq (%rcx,%rax,4), %rax\naddq %rcx, %rax\n"
                    "popq %rcx\nxchgq %rax, (%rsp)\nretq")
        out += [stop + ":", "\tud2"]
        tail = [name + ":"] + [f"\t.long\t{names[i]}-{name}" for i in by_state]
    else:
        for i in order:
            out += code(f"cmpl ${states[i]}, {slot}(%rsp)\nje {names[i]}")
        out += code("ud2")
        tail = []
    for i in order + rest[1:]:
        out += bodies[i]
    f.lines = out + tail
    f.note("table" if table else "flatten")
    f.done["table" if table else "flatten"] = len(flat)


def measured(f):
    """The depths with the `lea` that make the room for the state."""
    plain = Function(f.name, [re.sub(r"^\tleaq -16\(%rsp\), %rsp$", "\tsubq $16, %rsp",
                                     re.sub(r"^\tleaq 16\(%rsp\), %rsp$", "\taddq $16, %rsp", l)) for l in f.lines],
                     f.local)
    return depths(plain)


PASSES = {
    "mba": mba,
    "opaque": opaque,
    "junk": junk,
    "flatten": lambda f, rng: flatten(f, rng, False),
    "table": lambda f, rng: flatten(f, rng, True),
    "pushret": pushret,
    "overlap": overlap,
    "constants": constants,
}


def obfuscate(text, names, passes, seed, form):
    """Runs the passes over the functions with these names in an assembly file."""
    local = "L" if form == "macho" else ".L"
    lines = [re.sub(r"\s*##.*$|\s+#.*$", "", l).rstrip() for l in text.split("\n")]
    out, notes, i = [], {}, 0
    while i < len(lines):
        line = lines[i]
        out.append(line)
        i += 1
        name = line[:-1] if is_label(line) else ""
        c_name = name[1:] if form == "macho" else name
        if c_name not in names:
            continue
        body = []
        while i < len(lines):
            l = lines[i]
            if l.startswith("\t.") and not re.match(r"^\t\.p2align", l) or is_label(l) and not l.startswith(
                    local) or re.match(r"^\.?L?func_end|^\.?Lfunc_end", l):
                break
            if l and not l.startswith("\t.p2align"):
                body.append(l)
            i += 1
        f = Function(name, body, local)
        # Every function has numbers of its own, so that a change in one leaves the others alone.
        for p in passes:
            PASSES[p](f, random.Random(f"{seed} {p} {c_name}"))
        out += f.lines
        notes[c_name] = f.done
    return "\n".join(out) + "\n", notes


FUNCTIONS = ("gcd mix clamp classify count_bits length fnv1a ror13 adler crc decode tea sort find license_check "
             "self_test").split()
SUSPECT = ("start_hash quarter start_chacha rc4_start stack_string wide_stack_string resolve unhide self_test").split()

ALL = ["mba", "opaque", "constants", "flatten", "junk", "pushret", "overlap"]


def samples():
    for form in TARGETS:
        for level in "0123":
            yield f"plain-O{level}", form, level, "functions", []
    for p in PASSES:
        yield p, "elf", "1", "functions", [p]
    yield "mba-opaque", "elf", "2", "functions", ["mba", "opaque"]
    for form in TARGETS:
        yield "all", form, "1", "functions", ALL
        yield "suspect", form, "1", "suspect", []
    yield "suspect-all", "pe", "1", "suspect", ALL
    # Other ways in which linkers write the same thing.
    for name, form in [("relr", "elf"), ("sectionless", "elf"), ("chained", "macho"), ("fat", "macho"), ("delay", "pe")]:
        yield name, form, "1", "suspect", []


# More arguments for the linker of these samples.
LINK = {
    "relr": ["-z", "pack-relative-relocs"],
    "chained": ["-fixup_chains"],
    "delay": ["/delayload:kernel32.dll", "delay.o"],
}


STUBS = {
    # Names the linkers need. The files are not part of the samples.
    "kernel32.def": "LIBRARY kernel32.dll\nEXPORTS\nExitProcess\nGetModuleHandleA\nGetProcAddress\nVirtualProtect\n"
                    "IsDebuggerPresent\n",
    # What the linker calls for a function that is loaded when it is first used.
    "delay.c": "void *__delayLoadHelper2(const void *d, void **slot) { return *slot; }\n",
    "libc.c": "int puts(const char *s) { return !s; }\nint getpid(void) { return 1; }\n"
              "int mprotect(void *p, unsigned long n, int f) { return !p; }\n",
    "libSystem.tbd": """--- !tapi-tbd
tbd-version:     4
targets:         [ x86_64-macos, arm64-macos ]
install-name:    '/usr/lib/libSystem.B.dylib'
current-version: 1311
exports:
  - targets:     [ x86_64-macos, arm64-macos ]
    symbols:     [ _puts, _getpid, _mprotect, _exit, dyld_stub_binder ]
""" + "...\n",
}


def fat(parts):
    """A file for several processors: (type, subtype, file) of each."""
    head, body, at = struct.pack(">II", 0xcafebabe, len(parts)), b"", 0x4000
    for cpu, sub, path in parts:
        data = path.read_bytes()
        head += struct.pack(">5I", cpu, sub, at, len(data), 14)
        body = body.ljust(at - 0x4000, b"\0") + data
        at = 0x4000 + (len(body) + 0x3fff & ~0x3fff)
    return head.ljust(0x4000, b"\0") + body


class Tools:
    def __init__(self):
        self.clang = os.environ.get("CLANG", "clang")
        self.lld = os.environ.get("LLD_BIN")

    def path(self, name):
        path = str(Path(self.lld) / name) if self.lld else shutil.which(name)
        if not path or not Path(path).exists():
            sys.exit(f"{name} not found: it belongs to LLVM's lld; LLD_BIN is the folder it is in")
        return path

    def run(self, *command, cwd):
        done = subprocess.run(command, cwd=cwd, capture_output=True, text=True)
        if done.returncode:
            sys.exit(f"{' '.join(command)}\n{done.stderr}")


def build(target, tools):
    target.mkdir(parents=True, exist_ok=True)
    manifest = []
    with tempfile.TemporaryDirectory() as folder:
        work = Path(folder)
        for name, text in STUBS.items():
            (work / name).write_text(text)
        for source in (HERE / "src").iterdir():
            shutil.copy(source, work)
        tools.run(tools.path("llvm-dlltool"), "-m", "i386:x86-64", "-d", "kernel32.def", "-l", "kernel32.lib", cwd=work)
        tools.run(tools.clang, "-target", TARGETS["elf"], "-O1", "-fPIC", "-nostdinc", "-c", "libc.c", "-o", "libc.o",
                  "-fno-builtin", cwd=work)
        tools.run(tools.path("ld.lld"), "-shared", "-soname", "libc.so.6", "libc.o", "-o", "libc.so", cwd=work)
        tools.run(tools.clang, "-target", TARGETS["pe"], "-O1", "-c", "delay.c", "-o", "delay.o", *FLAGS, cwd=work)
        for name, form, level, source, passes in samples():
            names = FUNCTIONS if source == "functions" else SUSPECT
            flags = ["-target", TARGETS[form], f"-O{level}", *FLAGS]
            if form != "pe":
                flags.append("-fPIC")
            if passes:
                flags += ["-fno-asynchronous-unwind-tables", "-fno-unwind-tables", "-fno-jump-tables",
                          "-fno-optimize-sibling-calls"]
            tools.run(tools.clang, *flags, "-S", f"{source}.c", "-o", "a.s", cwd=work)
            notes = {n: {} for n in names}
            if passes:
                text, notes = obfuscate((work / "a.s").read_text(), names, passes, f"{name} {form}", form)
                (work / "a.s").write_text(text)
                missing = set(names) - set(notes)
                if missing:
                    sys.exit(f"{name}: not found in the assembly: {missing}")
            tools.run(tools.clang, *flags[:2], "-c", "a.s", "-o", "a.o", cwd=work)
            tools.run(tools.clang, *flags, "-c", "main.c", "-o", "main.o", cwd=work)
            ending = {"elf": "elf", "macho": "macho", "pe": "exe"}[form]
            file = f"{name}.{ending}"
            if form == "elf":
                dynamic = ["-pie", "-dynamic-linker", "/lib64/ld-linux-x86-64.so.2", "libc.so"]
                extra = dynamic if source == "suspect" else ["-static"]
                tools.run(tools.path("ld.lld"), "main.o", "a.o", *extra, "-o", file, "--build-id=none", "-z",
                          "max-page-size=4096", *LINK.get(name, []), cwd=work)
            elif form == "macho":
                tools.run(tools.path("ld64.lld"), "-arch", "x86_64", "-platform_version", "macos", "11.0", "11.0",
                          "main.o", "a.o", "libSystem.tbd", "-o", file, "-no_uuid", "-no_adhoc_codesign", *LINK.get(name, []), cwd=work)
            else:
                tools.run(tools.path("lld-link"), "/entry:start", "/subsystem:console", "/nodefaultlib", "/Brepro",
                          "/export:self_test", "main.o", "a.o", "kernel32.lib", f"/out:{file}", *LINK.get(name, []), cwd=work)
            if name == "sectionless":
                tools.run(tools.path("llvm-objcopy"), "--strip-sections", file, cwd=work)
            if name == "fat":
                # Beside code for another processor, which comes first.
                arm = ["-target", "arm64-apple-macos11"]
                tools.run(tools.clang, *arm, "-O1", "-c", "main.c", "-o", "arm.o", "-Dself_test=other", "-nostdinc",
                          "-ffreestanding", cwd=work)
                (work / "other.c").write_text("unsigned other(void) { return 0; }\n")
                tools.run(tools.clang, *arm, "-O1", "-c", "other.c", "-o", "other.o", cwd=work)
                tools.run(tools.path("ld64.lld"), "-arch", "arm64", "-platform_version", "macos", "11.0", "11.0", "arm.o",
                          "other.o", "libSystem.tbd", "-o", "arm.macho", "-no_uuid", "-no_adhoc_codesign", cwd=work)
                (work / file).write_bytes(fat([(0x100000c, 0, work / "arm.macho"), (0x1000007, 3, work / file)]))
            shutil.copy(work / file, target / file)
            os.chmod(target / file, 0o644)
            manifest.append({"file": file, "format": form, "source": f"src/{source}.c", "optimisation": f"O{level}",
                             "passes": passes, "functions": notes})
    return {"samples": manifest}


def main():
    parser = argparse.ArgumentParser(description="Builds the samples.")
    parser.add_argument("--check", action="store_true", help="only compare with the files that are there")
    check = parser.parse_args().check
    tools = Tools()
    if not check:
        shutil.rmtree(HERE / "bin", ignore_errors=True)
        manifest = build(HERE / "bin", tools)
        (HERE / "manifest.json").write_text(json.dumps(manifest, indent=1) + "\n")
        print(f"{len(manifest['samples'])} samples")
        return
    with tempfile.TemporaryDirectory() as folder:
        manifest = build(Path(folder), tools)
        files = [s["file"] for s in manifest["samples"]]
        _, wrong, errors = filecmp.cmpfiles(folder, HERE / "bin", files, shallow=False)
        if wrong or errors or json.loads((HERE / "manifest.json").read_text()) != manifest:
            sys.exit(f"different from what is there (another version of the tools?): {wrong + errors}")
        print(f"{len(files)} samples are the same")


main()
