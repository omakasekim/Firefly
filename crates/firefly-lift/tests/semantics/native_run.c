/* Runs single instructions on an x86-64 processor (or under Rosetta). Only instructions that go on to the next one:
 * the cases come from tests/semantics.rs, which describes the formats. Built and started by that test. */
#include <setjmp.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>

#define MEM 0x20000000ull
#define SIZE 256
#define CODE (8u << 20)
#define ROOM 64

struct state {
    uint64_t gpr[16], flags;
    uint8_t xmm[256], mem[SIZE];
};

/* The code reaches these relative to rip, so that no register is needed for it. */
uint64_t in_gpr[16], in_flags, out_gpr[16], out_flags, host_rsp, target;
_Alignas(16) uint8_t in_xmm[256], out_xmm[256];

void enter(void);
void leave_(void);

#ifdef __APPLE__
#define S(x) "_" #x
#else
#define S(x) #x
#endif
#define G(n, r) "movq " S(in_gpr) "+8*" #n "(%rip), %" #r "\n"
#define P(n, r) "movq %" #r ", " S(out_gpr) "+8*" #n "(%rip)\n"
#define X(n) "movdqa " S(in_xmm) "+16*" #n "(%rip), %xmm" #n "\n"
#define Y(n) "movdqa %xmm" #n ", " S(out_xmm) "+16*" #n "(%rip)\n"

__asm__(".text\n.globl " S(enter) "\n" S(enter) ":\n"
        "pushq %rbx\npushq %rbp\npushq %r12\npushq %r13\npushq %r14\npushq %r15\n"
        "movq %rsp, " S(host_rsp) "(%rip)\n"
        X(0) X(1) X(2) X(3) X(4) X(5) X(6) X(7) X(8) X(9) X(10) X(11) X(12) X(13) X(14) X(15)
        "pushq " S(in_flags) "(%rip)\npopfq\n"
        G(0, rax) G(1, rcx) G(2, rdx) G(3, rbx) G(4, rsp) G(5, rbp) G(6, rsi) G(7, rdi)
        G(8, r8) G(9, r9) G(10, r10) G(11, r11) G(12, r12) G(13, r13) G(14, r14) G(15, r15)
        "jmpq *" S(target) "(%rip)\n"
        ".globl " S(leave_) "\n" S(leave_) ":\n"
        P(0, rax) P(1, rcx) P(2, rdx) P(3, rbx) P(4, rsp) P(5, rbp) P(6, rsi) P(7, rdi)
        P(8, r8) P(9, r9) P(10, r10) P(11, r11) P(12, r12) P(13, r13) P(14, r14) P(15, r15)
        "movq " S(host_rsp) "(%rip), %rsp\n"
        "pushfq\npopq " S(out_flags) "(%rip)\ncld\n"
        Y(0) Y(1) Y(2) Y(3) Y(4) Y(5) Y(6) Y(7) Y(8) Y(9) Y(10) Y(11) Y(12) Y(13) Y(14) Y(15)
        "popq %r15\npopq %r14\npopq %r13\npopq %r12\npopq %rbp\npopq %rbx\nretq\n");

static sigjmp_buf back;

static void caught(int sig) {
    siglongjmp(back, sig);
}

int main(int argc, char **argv) {
    if (argc != 3) return 2;
    FILE *in = fopen(argv[1], "rb"), *out = fopen(argv[2], "wb");
    uint8_t *mem = mmap((void *)(MEM - 0x10000), 0x20000, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANON | MAP_FIXED, -1, 0);
    uint8_t *code = mmap(NULL, CODE, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANON, -1, 0);
    if (!in || !out || mem == MAP_FAILED || code == MAP_FAILED) return 3;
    stack_t alt = {.ss_sp = malloc(1 << 17), .ss_size = 1 << 17};
    sigaltstack(&alt, NULL);
    struct sigaction sa = {.sa_handler = caught, .sa_flags = SA_ONSTACK | SA_NODEFER};
    int signals[] = {SIGFPE, SIGILL, SIGTRAP, SIGSEGV, SIGBUS};
    for (int i = 0; i < 5; i++) sigaction(signals[i], &sa, NULL);
    /* All code first, each piece at a place of its own: code that is written over is not always seen. */
    uint8_t head[20];
    size_t used = 0;
    while (fread(head, 1, 20, in) == 20) {
        uint16_t count;
        memcpy(&count, head + 2, 2);
        uint8_t *at = code + used;
        used += ROOM;
        if (used > CODE) return 5;
        memcpy(at, head + 4, head[0]);
        /* jmp [rip] and the address behind it */
        memcpy(at + head[0], "\xff\x25\0\0\0\0", 6);
        void *to = (void *)leave_;
        memcpy(at + head[0] + 6, &to, 8);
        fseek(in, (long)count * (long)sizeof(struct state), SEEK_CUR);
    }
    mprotect(code, CODE, PROT_READ | PROT_EXEC);
    rewind(in);
    for (used = 0; fread(head, 1, 20, in) == 20; used += ROOM) {
        size_t len = head[0];
        uint16_t count;
        memcpy(&count, head + 2, 2);
        for (int i = 0; i < count; i++) {
            struct state s;
            if (fread(&s, 1, sizeof s, in) != sizeof s) return 4;
            memcpy(in_gpr, s.gpr, sizeof in_gpr);
            in_flags = s.flags;
            memcpy(in_xmm, s.xmm, 256);
            memcpy(mem + 0x10000, s.mem, SIZE);
            target = (uint64_t)(code + used);
            uint64_t head_out[2] = {256, 0x10000000 + len};
            int sig = sigsetjmp(back, 1);
            if (sig == 0) enter();
            else {
                __asm__("cld");
                head_out[0] = sig == SIGFPE ? 0 : sig == SIGILL ? 6 : sig == SIGTRAP ? 3 : 1000 + sig;
                memcpy(out_gpr, in_gpr, sizeof out_gpr);
                memcpy(out_xmm, in_xmm, 256);
            }
            memcpy(s.gpr, out_gpr, sizeof out_gpr);
            s.flags = out_flags;
            memcpy(s.xmm, out_xmm, 256);
            memcpy(s.mem, mem + 0x10000, SIZE);
            fwrite(head_out, 8, 2, out);
            fwrite(&s, 1, sizeof s, out);
        }
    }
    fclose(out);
    return 0;
}
