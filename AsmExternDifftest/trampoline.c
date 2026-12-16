/*
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison

The difftest's trampoline and probe (`AsmExternDifftest.Runtime`).

`difftest_call` calls a routine with the System V register state that Lean's C backend
may leave around a call: the argument registers hold the arguments in their low bits and garbage
above them (above bit 31 or 63 of an xmm register too), the unused argument registers, `rax` and
`r10` hold garbage, and the callee-saved registers `rbx`, `rbp` and `r12`-`r15` hold random
canaries. A stack argument narrower than 64 bits has garbage in the rest of its word. After the
call it reports `rax`, `rdx` and `xmm0`, and which of these rules the routine broke: a changed
callee-saved register, `rsp` not restored, the direction flag set, the MXCSR or x87 control bits
changed, the x87 status word's stack top changed.

`difftest_probe` writes `int3` over a routine's first byte, or restores it. While the
compiled prototype runs, the probe is on, so a prototype whose compiled code reaches the routine
(through a `@[csimp]` lemma or `@[implemented_by]` added after the attribute, say) stops the
process with a message instead of comparing the routine with itself.

The file is compiled by the toolchain's C compiler, whose sysroot has no C library headers, so the
probe makes its system calls (`mprotect`, `rt_sigaction`, `write`, `exit_group`) directly, with
the kernel's x86-64 structures.
*/
#include <lean/lean.h>
#include <stdint.h>

/* The trampoline's state, word by word. The trampoline addresses it with `%rip`-relative
   operands, so that every general-purpose register is free around the call. */
#define S_FN 0          /* the routine's address */
#define S_GPR 1         /* rdi, rsi, rdx, rcx, r8, r9: 1..6 */
#define S_XMM 7         /* xmm0..xmm7, two words each: 7..22 */
#define S_RAX 23        /* garbage for rax */
#define S_R10 24        /* garbage for r10 */
#define S_CANARY 25     /* rbx, rbp, r12, r13, r14, r15: 25..30 */
#define S_NSTACK 31     /* the number of stack words */
#define S_BASE 32       /* rsp after the trampoline's own pushes */
#define S_CALL_RSP 33   /* rsp at the call instruction */
#define S_OUT_RAX 34
#define S_OUT_RDX 35
#define S_OUT_XMM0 36   /* two words: 36, 37 */
#define S_OUT_CALLEE 38 /* rbx, rbp, r12..r15 after the call: 38..43 */
#define S_OUT_RSP 44
#define S_OUT_RFLAGS 45
#define S_MXCSR_IN 46
#define S_MXCSR_OUT 47
#define S_FCW_IN 48
#define S_FCW_OUT 49
#define S_FSW_IN 50
#define S_FSW_OUT 51
#define S_STACK 64      /* the stack words, in argument order: 64..95 */
#define S_MAX_STACK 32
#define S_SIZE (S_STACK + S_MAX_STACK)

__attribute__((visibility("hidden"))) uint64_t difftest_state[S_SIZE];

#define STR_(x) #x
#define STR(x) STR_(x)
#define AT(k) "difftest_state+8*" STR(k) "(%rip)"

void difftest_trampoline(void);

__asm__(
  "\t.text\n"
  "\t.p2align 4\n"
  "\t.type difftest_trampoline,@function\n"
  "difftest_trampoline:\n"
  "\tpush %rbp\n\tpush %rbx\n\tpush %r12\n\tpush %r13\n\tpush %r14\n\tpush %r15\n"
  "\tmov %rsp, " AT(S_BASE) "\n"
  /* rsp is 8 mod 16 here; with an even number of stack words, pad by one word so that rsp is
     16-byte aligned at the call. */
  "\tmov " AT(S_NSTACK) ", %rcx\n"
  "\ttest $1, %rcx\n\tjnz 1f\n\tsub $8, %rsp\n"
  "1:\tlea " AT(S_STACK) ", %rsi\n"
  "2:\ttest %rcx, %rcx\n\tjz 3f\n\tdec %rcx\n\tpushq (%rsi,%rcx,8)\n\tjmp 2b\n"
  "3:\tmov %rsp, " AT(S_CALL_RSP) "\n"
  "\tstmxcsr " AT(S_MXCSR_IN) "\n\tfnstcw " AT(S_FCW_IN) "\n\tfnstsw " AT(S_FSW_IN) "\n"
  "\tmovdqu " AT(7) ", %xmm0\n\tmovdqu " AT(9) ", %xmm1\n"
  "\tmovdqu " AT(11) ", %xmm2\n\tmovdqu " AT(13) ", %xmm3\n"
  "\tmovdqu " AT(15) ", %xmm4\n\tmovdqu " AT(17) ", %xmm5\n"
  "\tmovdqu " AT(19) ", %xmm6\n\tmovdqu " AT(21) ", %xmm7\n"
  "\tmov " AT(1) ", %rdi\n\tmov " AT(2) ", %rsi\n\tmov " AT(3) ", %rdx\n"
  "\tmov " AT(4) ", %rcx\n\tmov " AT(5) ", %r8\n\tmov " AT(6) ", %r9\n"
  "\tmov " AT(S_RAX) ", %rax\n\tmov " AT(S_R10) ", %r10\n"
  "\tmov " AT(25) ", %rbx\n\tmov " AT(26) ", %rbp\n\tmov " AT(27) ", %r12\n"
  "\tmov " AT(28) ", %r13\n\tmov " AT(29) ", %r14\n\tmov " AT(30) ", %r15\n"
  "\tmov " AT(S_FN) ", %r11\n"
  "\tcall *%r11\n"
  "\tmov %rax, " AT(S_OUT_RAX) "\n\tmov %rdx, " AT(S_OUT_RDX) "\n"
  "\tmovdqu %xmm0, " AT(S_OUT_XMM0) "\n"
  "\tmov %rbx, " AT(38) "\n\tmov %rbp, " AT(39) "\n\tmov %r12, " AT(40) "\n"
  "\tmov %r13, " AT(41) "\n\tmov %r14, " AT(42) "\n\tmov %r15, " AT(43) "\n"
  "\tmov %rsp, " AT(S_OUT_RSP) "\n"
  "\tpushfq\n\tpopq " AT(S_OUT_RFLAGS) "\n"
  "\tstmxcsr " AT(S_MXCSR_OUT) "\n\tfnstcw " AT(S_FCW_OUT) "\n\tfnstsw " AT(S_FSW_OUT) "\n"
  /* Restore what a faulty routine may have changed, for the calls that follow. */
  "\tcld\n\tfninit\n\tfldcw " AT(S_FCW_IN) "\n\tldmxcsr " AT(S_MXCSR_IN) "\n"
  "\tmov " AT(S_BASE) ", %rsp\n"
  "\tpop %r15\n\tpop %r14\n\tpop %r13\n\tpop %r12\n\tpop %rbx\n\tpop %rbp\n"
  "\tret\n"
  "\t.size difftest_trampoline, .-difftest_trampoline\n");

static uint64_t splitmix64(uint64_t *s) {
  uint64_t z = (*s += 0x9e3779b97f4a7c15ull);
  z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ull;
  z = (z ^ (z >> 27)) * 0x94d049bb133111ebull;
  return z ^ (z >> 31);
}

static uint64_t with_garbage(uint64_t v, uint64_t width, uint64_t g) {
  if (width >= 64) return v;
  uint64_t mask = (1ull << width) - 1;
  return (v & mask) | (g & ~mask);
}

/* The violation bits of the result's last word. */
enum {
  V_CALLEE = 0,  /* bits 0..5: rbx, rbp, r12..r15 */
  V_RSP = 6,
  V_DF = 7,
  V_MXCSR = 8,
  V_FCW = 9,
  V_FSW_TOP = 10,
  V_TOO_MANY = 11 /* more stack words than the trampoline holds */
};

/* `args` is an `Array UInt64` of triples (class, width, value): class 0 is an INTEGER argument,
   1 an SSE one, 2 an object, whose value is its index in `objs` (an `Array Obj`, each a
   constructor with the object as its one field). The result is the `Array UInt64`
   `#[rax, rdx, xmm0 low, xmm0 high, violations]`. */
LEAN_EXPORT lean_obj_res difftest_call(size_t fn, b_lean_obj_arg args,
                                                  b_lean_obj_arg objs, uint64_t seed) {
  uint64_t *S = difftest_state;
  uint64_t rng = seed;
  for (int i = 0; i < S_SIZE; i++) S[i] = 0;
  S[S_FN] = fn;
  for (int i = 0; i < 6; i++) S[S_GPR + i] = splitmix64(&rng);
  for (int i = 0; i < 16; i++) S[S_XMM + i] = splitmix64(&rng);
  S[S_RAX] = splitmix64(&rng);
  S[S_R10] = splitmix64(&rng);
  for (int i = 0; i < 6; i++) S[S_CANARY + i] = splitmix64(&rng);
  uint64_t canary[6];
  for (int i = 0; i < 6; i++) canary[i] = S[S_CANARY + i];
  size_t n = lean_array_size(args) / 3;
  int ngpr = 0, nxmm = 0, nstack = 0;
  uint64_t violations = 0;
  for (size_t i = 0; i < n; i++) {
    uint64_t cls = lean_unbox_uint64(lean_array_get_core(args, 3 * i));
    uint64_t width = lean_unbox_uint64(lean_array_get_core(args, 3 * i + 1));
    uint64_t v = lean_unbox_uint64(lean_array_get_core(args, 3 * i + 2));
    uint64_t g = splitmix64(&rng);
    if (cls == 2) {
      lean_object *o = lean_ctor_get(lean_array_get_core(objs, (size_t)v), 0);
      v = (uint64_t)(uintptr_t)o;
      width = 64;
    }
    uint64_t word = with_garbage(v, width, g);
    if (cls == 1 && nxmm < 8) {
      S[S_XMM + 2 * nxmm] = word;
      nxmm++;
    } else if (cls != 1 && ngpr < 6) {
      S[S_GPR + ngpr] = word;
      ngpr++;
    } else if (nstack < S_MAX_STACK) {
      S[S_STACK + nstack] = word;
      nstack++;
    } else {
      violations |= 1ull << V_TOO_MANY;
    }
  }
  S[S_NSTACK] = (uint64_t)nstack;
  if (violations == 0) {
    difftest_trampoline();
    for (int i = 0; i < 6; i++)
      if (S[S_OUT_CALLEE + i] != canary[i]) violations |= 1ull << (V_CALLEE + i);
    if (S[S_OUT_RSP] != S[S_CALL_RSP]) violations |= 1ull << V_RSP;
    if (S[S_OUT_RFLAGS] & (1ull << 10)) violations |= 1ull << V_DF;
    if ((S[S_MXCSR_IN] & 0xffc0) != (S[S_MXCSR_OUT] & 0xffc0)) violations |= 1ull << V_MXCSR;
    if ((S[S_FCW_IN] & 0xffff) != (S[S_FCW_OUT] & 0xffff)) violations |= 1ull << V_FCW;
    if ((S[S_FSW_IN] & 0x3800) != (S[S_FSW_OUT] & 0x3800)) violations |= 1ull << V_FSW_TOP;
  }
  uint64_t out[5] = {S[S_OUT_RAX], S[S_OUT_RDX], S[S_OUT_XMM0], S[S_OUT_XMM0 + 1], violations};
  lean_object *r = lean_alloc_array(5, 5);
  for (int i = 0; i < 5; i++) lean_array_set_core(r, i, lean_box_uint64(out[i]));
  return r;
}

/* The self-test (`asm_extern_difftest --self-test`): functions that break one rule each, or
   return what the trampoline passed them. */
void difftest_bad_rbx(void);
void difftest_bad_rbp(void);
void difftest_bad_r12(void);
void difftest_bad_r15(void);
void difftest_bad_rsp(void);
void difftest_bad_df(void);
void difftest_bad_mxcsr(void);
void difftest_bad_fcw(void);
void difftest_bad_x87(void);
void difftest_echo_rdi(void);
void difftest_echo_xmm0(void);
void difftest_echo_stack(void);
void difftest_echo_rsp(void);
__asm__(
  "\t.text\n"
  "difftest_bad_rbx:\n\tmov $1, %rbx\n\tret\n"
  "difftest_bad_rbp:\n\tmov $1, %rbp\n\tret\n"
  "difftest_bad_r12:\n\tmov $1, %r12\n\tret\n"
  "difftest_bad_r15:\n\tmov $1, %r15\n\tret\n"
  "difftest_bad_rsp:\n\tpop %rcx\n\tpush %rcx\n\tpush %rcx\n\tret\n"
  "difftest_bad_df:\n\tstd\n\tret\n"
  "difftest_bad_mxcsr:\n\tstmxcsr -4(%rsp)\n\txorl $0x6000, -4(%rsp)\n"
  "\tldmxcsr -4(%rsp)\n\tret\n"
  "difftest_bad_fcw:\n\tfnstcw -2(%rsp)\n\txorw $0x0c00, -2(%rsp)\n"
  "\tfldcw -2(%rsp)\n\tret\n"
  "difftest_bad_x87:\n\tfld1\n\tret\n"
  "difftest_echo_rdi:\n\tmov %rdi, %rax\n\tret\n"
  "difftest_echo_xmm0:\n\tret\n"
  "difftest_echo_stack:\n\tmov 8(%rsp), %rax\n\tret\n"
  "difftest_echo_rsp:\n\tmov %rsp, %rax\n\tret\n");

/* The address of self-test function `i`, or 0. */
LEAN_EXPORT size_t difftest_selftest_fn(uint32_t i) {
  static void (*const fns[])(void) = {
    difftest_bad_rbx, difftest_bad_rbp, difftest_bad_r12,
    difftest_bad_r15, difftest_bad_rsp, difftest_bad_df,
    difftest_bad_mxcsr, difftest_bad_fcw, difftest_bad_x87,
    difftest_echo_rdi, difftest_echo_xmm0, difftest_echo_stack,
    difftest_echo_rsp};
  return i < sizeof fns / sizeof fns[0] ? (size_t)fns[i] : 0;
}

/* The probe. */

static long sys4(long n, long a, long b, long c, long d) {
  long r;
  register long r10 __asm__("r10") = d;
  __asm__ volatile("syscall"
                   : "=a"(r)
                   : "a"(n), "D"(a), "S"(b), "d"(c), "r"(r10)
                   : "rcx", "r11", "memory");
  return r;
}

#define SYS_WRITE 1
#define SYS_MPROTECT 10
#define SYS_RT_SIGACTION 13
#define SYS_EXIT_GROUP 231
#define SIGTRAP_ 5
#define SA_SIGINFO_ 4
#define SA_RESTORER_ 0x04000000
#define PAGE 4096ul

/* The kernel's `struct sigaction` on x86-64. */
struct ksigaction {
  void (*handler)(int, void *, void *);
  unsigned long flags;
  void (*restorer)(void);
  unsigned long mask;
};

/* `rt_sigreturn`, which the kernel requires as the restorer; the handler never returns. */
void difftest_restorer(void);
__asm__(
  "\t.text\n"
  "\t.type difftest_restorer,@function\n"
  "difftest_restorer:\n"
  "\tmov $15, %eax\n\tsyscall\n\tud2\n"
  "\t.size difftest_restorer, .-difftest_restorer\n");

static uintptr_t probe_addr;
static uint8_t probe_saved;
static char probe_msg[4096];

static size_t cstrlen(const char *s) {
  size_t n = 0;
  while (s[n]) n++;
  return n;
}

static void put(const char *s) { sys4(SYS_WRITE, 2, (long)s, (long)cstrlen(s), 0); }

/* The kernel's `ucontext` on x86-64: `rip` is the 17th word of `uc_mcontext`, which starts at
   offset 40. */
static void probe_trap(int sig, void *si, void *ctx) {
  (void)sig;
  (void)si;
  uintptr_t rip = *(uintptr_t *)((char *)ctx + 40 + 16 * 8);
  put(rip - 1 == probe_addr ? probe_msg
      : "asm_extern_difftest: SIGTRAP outside the probed routine\n");
  sys4(SYS_EXIT_GROUP, 3, 0, 0, 0);
}

static lean_obj_res io_error(const char *what, long err) {
  char buf[128];
  size_t n = 0;
  const char *pre = "asm_extern_difftest: ";
  for (size_t i = 0; pre[i]; i++) buf[n++] = pre[i];
  for (size_t i = 0; what[i] && n < 100; i++) buf[n++] = what[i];
  const char *mid = " failed with errno ";
  for (size_t i = 0; mid[i]; i++) buf[n++] = mid[i];
  char digits[24];
  size_t d = 0;
  unsigned long e = (unsigned long)(-err);
  do { digits[d++] = (char)('0' + e % 10); e /= 10; } while (e && d < sizeof digits);
  while (d) buf[n++] = digits[--d];
  buf[n] = 0;
  return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string(buf)));
}

static long set_entry(uintptr_t addr, uint8_t byte) {
  long page = (long)(addr & ~(PAGE - 1));
  long r = sys4(SYS_MPROTECT, page, (long)PAGE, 1 | 2 | 4, 0);
  if (r != 0) return r;
  *(volatile uint8_t *)addr = byte;
  return sys4(SYS_MPROTECT, page, (long)PAGE, 1 | 4, 0);
}

/* `on = 1`: save the routine's first byte and write `int3` over it, so that reaching it prints
   `msg` and exits with code 3. `on = 0`: restore the byte. */
LEAN_EXPORT lean_obj_res difftest_probe(size_t fn, uint8_t on, b_lean_obj_arg msg) {
  long r;
  if (on) {
    struct ksigaction sa = {probe_trap, SA_SIGINFO_ | SA_RESTORER_, difftest_restorer,
                            0};
    r = sys4(SYS_RT_SIGACTION, SIGTRAP_, (long)&sa, 0, 8);
    if (r != 0) return io_error("rt_sigaction", r);
    const char *m = lean_string_cstr(msg);
    size_t n = 0;
    for (; m[n] && n + 2 < sizeof probe_msg; n++) probe_msg[n] = m[n];
    probe_msg[n] = '\n';
    probe_msg[n + 1] = 0;
    probe_addr = (uintptr_t)fn;
    probe_saved = *(volatile uint8_t *)fn;
    r = set_entry(probe_addr, 0xcc);
    if (r != 0) return io_error("mprotect", r);
  } else {
    r = set_entry(probe_addr, probe_saved);
    if (r != 0) return io_error("mprotect", r);
    probe_addr = 0;
  }
  return lean_io_result_mk_ok(lean_box(0));
}
