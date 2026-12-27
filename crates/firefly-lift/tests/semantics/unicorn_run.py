"""Runs single instructions in Unicorn. Reads the cases of tests/semantics.rs from a file, writes the results to
another. The formats are described there."""

import struct
import sys

from unicorn import UC_ARCH_X86, UC_MODE_64, UC_HOOK_INTR, UC_PROT_ALL, Uc, UcError
from unicorn import unicorn_const as uc_const
from unicorn import x86_const as x

GPR = [getattr(x, "UC_X86_REG_" + n) for n in
       "RAX RCX RDX RBX RSP RBP RSI RDI R8 R9 R10 R11 R12 R13 R14 R15".split()]
XMM = [getattr(x, f"UC_X86_REG_XMM{i}") for i in range(16)]
CODE = 0x10000000
MEM = 0x20000000
SIZE = 256
STATE = 128 + 8 + 256 + SIZE


def main(source, target):
    data = open(source, "rb").read()
    out = open(target, "wb")
    trap = [None]

    def interrupt(uc, number, _):
        trap[0] = number
        uc.emu_stop()

    def machine():
        uc = Uc(UC_ARCH_X86, UC_MODE_64)
        uc.ctl_set_cpu_model(x.UC_CPU_X86_EPYC_ROME)
        uc.mem_map(CODE, 0x2000, UC_PROT_ALL)
        uc.mem_map(MEM - 0x10000, 0x20000)
        uc.hook_add(UC_HOOK_INTR, interrupt)
        return uc

    uc = machine()
    regs = GPR + [x.UC_X86_REG_EFLAGS] + XMM
    at = 0
    while at < len(data):
        length, branch, count = struct.unpack_from("<BBH", data, at)
        code = data[at + 4:at + 4 + length]
        at += 20
        # New code at an address that ran before has to be translated again.
        uc.mem_write(CODE, code + b"\xf4" * (32 - length))
        uc.ctl_remove_cache(CODE, CODE + 32)
        for _ in range(count):
            gpr = struct.unpack_from("<17Q", data, at)
            xmm = [int.from_bytes(data[at + 136 + 16 * i:at + 152 + 16 * i], "little") for i in range(16)]
            uc.mem_write(MEM, data[at + 392:at + STATE])
            at += STATE
            for reg, value in zip(regs, list(gpr) + xmm):
                uc.reg_write(reg, value)
            uc.reg_write(x.UC_X86_REG_FS_BASE, MEM + 64)
            uc.reg_write(x.UC_X86_REG_GS_BASE, MEM + 96)
            trap[0] = None
            status = 256
            try:
                uc.emu_start(CODE, CODE + length, 0, 1 if branch else 0)
            except UcError as e:
                if trap[0] is None:
                    status = 6 if e.errno == uc_const.UC_ERR_INSN_INVALID else 1000 + e.errno
            if trap[0] is not None:
                status = trap[0]
            out.write(struct.pack("<QQ", status, uc.reg_read(x.UC_X86_REG_RIP)))
            values = [uc.reg_read(r) for r in regs]
            out.write(struct.pack("<17Q", *values[:17]))
            for v in values[17:]:
                out.write(v.to_bytes(16, "little"))
            out.write(uc.mem_read(MEM, SIZE))
            if status != 256:
                # It would take the next exception for one inside the handler of this one.
                uc = machine()
                uc.mem_write(CODE, code + b"\xf4" * (32 - length))


main(sys.argv[1], sys.argv[2])
