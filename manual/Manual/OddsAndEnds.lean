/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import VersoManual
import Manual.Imports

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option verso.code.warnLineLength 100

#doc (Manual) "Odds and ends" =>
%%%
tag := "odds-and-ends"
file := "odds-and-ends"
%%%

```lean -show
open Kraken.X64 Kraken.X64.Stack AsmExtern
namespace Manual.OddsAndEnds
```

This chapter collects details that the other chapters leave out: what the profile admits, the
float rules a proof has to meet, what the build accepts, and the exact assumptions behind the
guarantee.

# What the profile admits
%%%
tag := "profile-admits"
%%%

The profile is a leaf routine in x86-64-v1, with the integer instructions on registers,
immediates and memory sources, the SSE and SSE2 scalar instructions, the 16-byte moves
`movaps`, `movapd`, `movdqa` and `movdqu` and the packed SSE2 byte instructions `pcmpeqb` and
`pmovmskb` on `xmm0`–`xmm15`, and the bitwise
instructions `andps`, `andnps`, `orps`, `xorps` and their `pd` forms between those registers
({ref "specs"}[Writing specs and proofs]). An in-place routine may also use `mulx`, `adcx` and
`adox`, behind a CPU feature gate ({ref "cpu-gate"}[CPU feature gates]). Some exclusions are not implied by that summary:

:::table +header
*
  * Excluded
  * Why
*
  * `tzcnt`, `lzcnt`, `popcnt`, the BMI1 instructions, and the BMI2 instructions other than `mulx`
    (`rorx`, `shlx`, …)
  * They are outside x86-64-v1. On older CPUs the encoding of `tzcnt` runs as `bsf`, and that of
    `lzcnt` as `bsr`, with different results.
*
  * `mulx` (BMI2), `adcx` and `adox` (ADX), outside a gated in-place routine
  * They are outside x86-64-v1 too, and are admitted only in an {ref "in-place"}[in-place
    routine] that first reads the flag of its capability set and leaves through the fallback when
    the flag is 0 ({ref "cpu-gate"}[CPU feature gates]). The flag is set from `cpuid` when the image is initialized, and is 0 until then
    ({ref "what-you-trust"}[What you trust]).
*
  * `btc`
  * The SDM says ZF is unaffected and the AMD APM says it is undefined. Kraken follows the SDM, so
    a proof could rely on a ZF that AMD processors need not produce.
*
  * `xchg`
  * GNU `as` encodes both operand orders of `xchgl %eax, %ecx` identically, and
    `xchgq %rax, %rax` as `nop`, so the object check's exact comparison would fail.
*
  * `push` and `pop` other than of a 64-bit register, other writes of `rsp`, `call`, indirect
    `jmp`, `movs`, `stos`, `prefetch`, `std`
  * They move `rsp` outside the frame rules (below), leave the routine, access memory outside the
    routine's footprint, or set the direction flag.
*
  * `%ah`, `%bh`, `%ch`, `%dh`
  * Whether they can be encoded depends on the presence of a REX prefix.
*
  * a multi-byte `nop`, alignment directives inside the routine
  * GNU `as` fills an alignment with padding of its own choice, and Kraken's printer does not
    print a multi-byte `nop` as one.
*
  * an immediate shift or rotate count whose masked value is 0
  * Such an instruction leaves the flags alone and changes nothing but, at 32 bits, the upper
    half of the register. A count in `%cl` is admitted at every width.
*
  * packed SSE other than `movaps`, `movapd`, `movdqa`, `movdqu`, `pcmpeqb`, `pmovmskb` and the
    bitwise instructions, the VEX and EVEX forms, `xmm16`–`xmm31`
  * The profile is scalar SSE and SSE2, the 16-byte moves, the packed byte instructions of a byte
    scan, and the bitwise instructions; the VEX and EVEX encodings, which the upper registers
    need, are outside x86-64-v1.
*
  * `ldmxcsr`, `stmxcsr`, x87 and MMX instructions
  * The pinned Kraken has no semantics for them, so no admitted instruction changes the control
    bits of MXCSR or the x87 state ({ref "call-profile"}[B8]).
*
  * `roundss` and `roundsd`
  * The pinned Kraken has no semantics for them.
*
  * the memory forms of `movaps`, `movapd`, `movdqa` and `pcmpeqb`, except from a constant
    `L(%rip)`
  * They check 16-byte alignment, which the profile knows only for the constants.
*
  * `pmovmskb` into a 64-bit register
  * GNU `as` encodes `pmovmskb %xmm1, %rdx` as `pmovmskb %xmm1, %edx`, so the object check's exact
    comparison would fail. The 32-bit form clears the upper half, so it has the same effect.
*
  * `pand`, `pandn`, `por` and `pxor`
  * They are not admitted yet; `andps`, `andnps`, `orps` and `xorps` compute the same bits.
*
  * the memory forms of the bitwise instructions (`andps`, `andnps`, `orps`, `xorps` and the `pd`
    forms)
  * They are not admitted yet.
:::

Memory operands are restricted too. An integer instruction reads memory only as a source: a
`mov` into a register, `pop`, `add`, `adc`, `sub`, `sbb`, `and`, `or` and `xor` from memory into
a register, `cmp` with memory on either side, `test` with memory as its last operand
(`testq %rax, (%rdi)`, as compilers print it), and `imul` from memory, with two operands or with an
immediate; memory destinations (`addq %rax, (%rdi)`) are refused. The stores are
a `mov` from a general-purpose register or of an immediate, a `movss` or `movsd` from an xmm
register, into the stack reservation at `disp(%rsp)`, and `push`. A RIP-relative operand must name
a label of the routine's constants, and `lea` of a code label is refused.

*Stack frames.* With a stack budget `d`, `rsp` moves by `pushq` and `popq` of a register and by
`subq $c, %rsp` and `addq $c, %rsp`, and by nothing else but the final `ret`. Each instruction has
a frame: `rsp` is `depth` bytes below the entry `rsp`, the same along every path to it, with
`0 ≤ depth ≤ d`. `rsp` moves down only until it first moves up, never moves above the entry `rsp`,
and is back at the entry `rsp` at each `ret`. A stack operand `disp(%rsp)` is at the entry offset
`disp - depth`: a store must lie in the reservation `[-d, 0)` and have `disp ≥ -128`; a load must
lie in the reservation or the stack arguments, and have `disp ≥ -128`, or `disp ≥ 0` once `rsp`
has moved up. These rules keep every byte the routine reads at or above `rsp - 128` from the time
it was stored, or first readable, until it is read ({ref "call-profile"}[B4a]). Clang's usual
prologue and epilogue for callee-saved registers meet them:

```
  pushq %r14
  pushq %rbx
  movq 24(%rsp), %r10
  …
  popq %rbx
  popq %r14
  retq
```

(`tests/AsmExternTests/Det3.s`, clang 15 at `-O2`, a routine of nine arguments with a 16-byte
frame, `Implements (stack := 16) (stackArgs := 3)`).

*Constants.* A routine's constants are read-only data after its last instruction: a tail of
labels and `byteArray` directives only. `include_asm` builds the tail from the data directives
of a file ({ref "include-asm"}[`include_asm` versus inline assembly]). Inline assembly cannot
contain it, because Kraken parses `.short`, `.long` and `.quad` as a `word` directive, which the
profile refuses. So there the tail is written in Lean, with its type:

```lean
def oneProg : Program := ⸨prog|
one:
  movss .LC(%rip), %xmm0
  ret
⸩ ++ ([.label ".LC", .byteArray ⟨#[0, 0, 128, 63]⟩] : Program)
```

Without the type ascription, elaborating `++` unfolds the parsed program while it unifies the
types of the two lists, which costs memory in the file that defines it. A constant is read at
`L(%rip)`, which the profile checks lies inside the data, or by an indexed load
`disp(%base,%index,scale)` after a `leaq L(%rip)`, whose bounds are a goal of the proof (tagged
`bound`, closed by {tactic}`lia` when it can be).

`movaps`, `movapd`, `movdqa` and `pcmpeqb` read 16 bytes and fault unless their address is a
multiple of 16. Each may read a constant `L(%rip)` whose offset in the constants is a multiple of
16. The constants of a program with such a load must then start at a multiple of 16
({name}`constAlign` is 16), and its statement is about the layouts in which they do
({name}`ConstsAligned`), so that the proof can show that the load does not fault, as
{tactic}`asm_exec` does. The build makes this true of the image. The emitter puts zero bytes between the code and the constants, up to the next
multiple of 16 from the start of the routine (explicit bytes, not an alignment directive); the
object check requires exactly those bytes, and the routine's section to be 16-byte aligned; and
the image check requires the routine's address to be a multiple of 16. In the layout that the
object check compares with, the padding is counted in the size of the final `ret`, which never
falls through.

# Float results and the canonical NaN
%%%
tag := "canonical-nan"
%%%

A {name}`Float32` or {name}`Float` argument may hold any NaN encoding, of either sign and with
any payload: each denotes Lean's one NaN. A result is stricter. It must be exactly
`toBits` of the value, so a NaN result must be `0x7fc00000` for {name}`Float32` and
`0x7ff8000000000000` for {name}`Float`; every other result is bit-exact, including the sign of
zero.

The hardware does not produce these patterns by itself. The SSE default NaN, the result of an
invalid operation on numbers, is `0xffc00000`, with the sign bit set. Arithmetic on a NaN operand
returns that operand, quieted, so a NaN argument with a payload comes back with it. `minss` and
`maxss` return their source operand unchanged when either operand is a NaN, even a signalling
one. A routine whose result can be NaN therefore ends by replacing it with the canonical
pattern: a test on the bits and a move of the constant.

`AsmExtern.FloatCanon` turns the goal into two separate ones. For a result `r` that the routine
computes as `canon s`, from the bits `s` of the result before the replacement,
{name}`F32.eq_toBits_of_eq_canon` needs `r = canon s`, an encoding fact, and
`Float32.ofBits s = f x`, an equation between Lean values. {name}`F32.ite_eq_canon` proves the
first from the routine's test, and the bridge's {tactic}`simp` lemmas
({ref "float-bridge"}[Float instructions in Lean's terms]) prove the second for every NaN
encoding of the arguments. {name}`F32.eq_toBits_iff` is the general split, and the same lemmas
for {name}`Float` are in the namespace `AsmExtern.F64`. Addition:

```lean
def faddProg : Program := ⸨prog|
fadd:
  addss %xmm1, %xmm0
  movd %xmm0, %eax
  movl %eax, %ecx
  andl $0x7fffffff, %ecx
  cmpl $0x7f800000, %ecx
  jbe .Ldone
  movl $0x7fc00000, %eax
.Ldone:
  movd %eax, %xmm0
  ret
⸩

theorem below_iff (r c : BitVec 32) : ((decide (r < c) || r - c == 0#32) = true) ↔ r ≤ c := by
  simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
  bv_omega

theorem fadd.spec : Implements faddProg "fadd" (fun x y : Float32 => x + y) := by
  asm_exec
  subst hd hx hy
  simp (disch := decide) only [BitVec.setWidth_setWidth_of_le]
  exact F32.eq_toBits_of_eq_canon (F32.ite_eq_canon (below_iff _ _) (by decide)) (by simp)
```

The {tactic}`simp` in the last line proves the value with {name}`FloatBridge.F32.ofBits_add`:
`addss` on any two patterns denotes the sum of the values they denote.

# Float instructions in Lean's terms
%%%
tag := "float-bridge"
%%%

Kraken computes the SSE instructions with hardwarefloat's `X86Float.F32` and `X86Float.F64`, at
the level of bits. `AsmExtern.FloatBridge` relates them to Lean's {name}`Float32` and
{name}`Float` operations, without Mathlib:

 * `addss`, `subss`, `mulss`, `divss` and `sqrtss` are `+`, `-`, `*`, `/` and `sqrt`, up to the
   NaN encoding ({name}`FloatBridge.F32.ofBits_add`, {name}`FloatBridge.F32.toBits_add`, and so
   on);
 * `ucomiss` and `comiss` give `<`, `≤`, `==` and the unordered case in terms of `isNaN`
   ({name}`FloatBridge.F32.lt_iff`, {name}`FloatBridge.F32.cmp_unordered_iff`), and their flags
   as one value ({name}`FloatBridge.F32.cmpRflags_eq`);
 * `minss` and `maxss` are `if x < y then x else y` and `if y < x then x else y`, for the
   destination `x` and the source `y` ({name}`FloatBridge.F32.ofBits_min`,
   {name}`FloatBridge.F32.ofBits_max`);
 * `cvtsi2ss` is {name}`Int32.toFloat32` or {name}`Int64.toFloat32`, bit-exact;
 * `cvttss2si` is {name}`Float32.toInt32` or {name}`Float32.toInt64` in range
   ({name}`FloatBridge.F32.toInt32_ofBits`).

The `sd` instructions have the same theorems in `FloatBridge.F64`.

Three differences need care. {name}`Float32.minimum` is IEEE 754's `minimum`: a NaN if either
operand is one, and `-0 < +0`. `minss` returns its source operand when either operand is a NaN
or both are zeros, so it is not {name}`Float32.minimum`, and no theorem says when the two agree.
Out of range, or for a NaN, `cvttss2si` gives `0x80000000`, while {name}`Float32.toInt32` gives
`0` for a NaN and saturates otherwise, so the two agree only for negative inputs
({name}`FloatBridge.F32.toInt32_ofBits_of_none`). And `cvtss2sd` and `cvtsd2ss` are not
bridged, because {name}`Float32.toFloat` and {name}`Float.toFloat32` are `opaque` in core.

Over the reals, the package `mathlib/` (library `MathlibFloat`, which needs Mathlib) states the
same operations, for finite operands, as `Real.toNearestFloat32` of the exact result (round to
nearest, ties to even, overflowing to infinity), and the `Float` forms with
`Real.toNearestFloat`. For example `MathlibFloat.AsmExtern.Float32.add_eq_toNearestFloat32` says
`x + y = (x.toReal + y.toReal).toNearestFloat32` when the exact sum is not zero, and
`Real.toNearestFloat32_isFinite_iff` gives the threshold of overflow.

# Programs computed in Lean
%%%
tag := "computed-programs"
%%%

The program need not be written out. The attribute evaluates it with compiled code, and the
kernel must then unfold the definition to the same literal, so any definition that the kernel can
reduce is accepted, such as an unrolled loop or a table built by a function. In particular:

 * structural recursion works, and so does well-founded recursion on a {name}`Nat` measure
   (`termination_by n`);
 * a lexicographic or other general measure fails, since its `Acc` proofs do not reduce; the
   error suggests structural recursion or a {name}`Nat` measure;
 * an `opaque`, `partial` or `noncomputable` definition fails, and so does one whose
   computation reaches an `@[implemented_by]` or `@[extern]` function, whose compiled code may
   differ from its definition;
 * a program from another module needs the bodies of every definition its computation uses:
   mark them `@[expose]`, or `import all` their module. In a `module`, the evaluation also needs
   their compiled code, so the defining module must be imported with `meta import` as well;
 * a program has at most 16384 directives.

When the kernel cannot unfold a definition, the error names it and says how to expose it.

# The supported configuration
%%%
tag := "supported-configuration"
%%%

Every build checks the configuration of each library with the facet, and the image check checks
that of every library linked into the image. The check is an exact allowlist, not a parser of
options: a `-D` could rename the routine's symbol after its prototype has been checked, and a
`-Wl,--wrap` could redirect the references to it.

:::table +header
*
  * Setting
  * Allowed
*
  * `moreLeancArgs`
  * each one of `-O0`, `-O1`, `-O2`, `-O3`, `-Os`, `-g`, `-g0`, `-fomit-frame-pointer`,
    `-fno-omit-frame-pointer`
*
  * `weakLeancArgs`, `moreLinkArgs`, `weakLinkArgs`
  * empty
*
  * `backend`
  * the C backend
*
  * `bootstrap`
  * not `true`
*
  * the C compiler
  * the toolchain's own, targeting `x86_64-*-linux-gnu`, with 64-bit pointers and `size_t`
*
  * the environment
  * none of `LEAN_CC`, `CCC_OVERRIDE_OPTIONS`, `CPATH`, `C_INCLUDE_PATH`, `CPLUS_INCLUDE_PATH`,
    `OBJC_INCLUDE_PATH`, `OBJCPLUS_INCLUDE_PATH`, `COMPILER_PATH`, `GCC_EXEC_PREFIX`,
    `LIBRARY_PATH`, `LEAN_AR`, `LAKE_OVERRIDE_LEAN` set
:::

The settings are read from the library, from its package and every library and executable of
the package, and from the root package and all of its libraries and executables, since a
sibling's flags reach the objects linked with the routine. The tools of
{ref "quickstart"}[Quick start] are checked by path and version on every build.

# What a checked link may contain
%%%
tag := "link-inputs"
%%%

The image check performs the link with Lake's link command, and every object it links, besides
Lean's runtime and the system libraries that command adds, must be one of two kinds: the C object
of a Lean module linked into the target, which it recompiles and compares byte for byte, or the
`asm_extern.o` aggregate of such a module. Anything else is refused: extern libraries,
`moreLinkLibs`, `moreLinkObjs` (so no plain C objects), and the shared libraries of
`precompileModules`. Today, then, a program that links a C library cannot be image-checked.

Some images are refused for other reasons:

 * The check reads each routine's symbol in `.symtab`, so a stripped image cannot be checked,
   and stripping the checked image leaves a file that is no longer image-checked.
 * A checked `LIB:shared` links only the library's own modules, so a call to a routine of a
   library it imports is a reference to another component, and is refused.
 * An image marked for indirect-branch tracking (IBT) is refused: the routines have no `endbr64`.

Within one component, a routine's symbol is hidden, so every reference from the same link
resolves to the one checked definition. An indirect call through a function pointer from the
same component meets the call profile like a direct one and is covered. A call from another
component cannot resolve to the hidden symbol at all.

# The call profile
%%%
tag := "call-profile"
%%%

The guarantee ({ref "trust"}[What is checked, and what you trust]) is about calls that meet the
following conditions. Each is a fact about the caller, the runtime or the loader that no build
step can check, and Kraken's {name}`SysV.Call` and the spec's precondition assume them. Here
`ra` is the return address and `k` the number of stack argument words.

:::table +header
*
  * #
  * At every call
  * Source
*
  * B1
  * On entry, `(rsp + 8) % 16 = 0`.
  * psABI §3.2.2; Lean's C is compiled by a conforming C compiler, and the runtime's thread
    stacks are aligned.
*
  * B2
  * The 8 bytes at `rsp` hold `ra`, and transferring control to `ra` with `rsp + 8` and the
    registers of B8 resumes the caller, for a `call` and for a tail `jmp`. `ra` is outside the
    routine.
  * psABI §3.2; the routine has no `call` and is the whole of its section.
*
  * B3
  * The direction flag is clear on entry, and the caller expects it clear on return.
  * psABI §3.2.1.
*
  * B4a
  * Signal handlers and other asynchronous code of the thread write only below the current
    `rsp - 128`, and the caller keeps no live data below the entry `rsp` across the call.
  * psABI §3.2.2 (the red zone). Tools that write into a stopped thread's stack, such as a
    debugger calling a function in the inferior, are outside this assumption.
*
  * B4b
  * The `d` bytes below the entry `rsp` (`d` the stack budget, at most 4096) are mapped and
    writable and no other thread reads or writes them during the call, or the routine's first
    access below the mapped stack faults and the process stops.
  * The runtime's stacks, which no two threads share. Below each is a guard of at least 4096
    bytes: Lean creates its threads with glibc's default guard of one page
    (`src/runtime/thread.cpp`), and the kernel keeps a guard gap below the main thread's stack.
    Lean's runtime runs its stack-overflow handler on an alternate signal stack, and it reports
    a fault in the page below a stack as a stack overflow and aborts. A thread created by
    foreign code with a smaller guard is outside this assumption.
*
  * B5
  * The return slot is readable, and nothing else changes it before the routine's `ret`.
  * B2, B10, and no writes to another thread's stack.
*
  * B6
  * The routine's code and constants are mapped readable and executable, and are not modified
    during the call.
  * The loader; the image check requires a readable, executable, non-writable segment.
*
  * B7
  * Each integer argument is in the low bits of its register, as its C type, with nothing
    assumed about the other bits; `size_t` is 64 bits. A `float` is in the low 32 bits and a
    `double` in the low 64 bits of the next of `xmm0`–`xmm7`, counted separately from the
    integer registers. An object argument is a pointer.
  * Lean's C ABI and the psABI's classification. Clang's unwritten extension of narrow
    arguments to 32 bits is not assumed.
*
  * B8
  * The caller expects `rbx`, `rbp`, `r12`–`r15`, `rsp`, the direction flag, the control bits
    of MXCSR and the x87 control word preserved, and nothing else. No admitted instruction writes
    MXCSR or touches x87 or MMX state.
  * psABI §3.2.1, the register usage figure.
*
  * B9
  * A result is read from the low bits of `rax`, or for a `float` or `double` of `xmm0`, that
    its C type covers. A {name}`Bool` is 0 or 1.
  * psABI §3.2.3.
*
  * B10
  * No other agent changes the routine's registers; a signal handler restores every register
    and flag it changes.
  * The kernel's signal delivery and `sigreturn`.
*
  * B11
  * No exception, `longjmp` or asynchronous cancellation unwinds through the routine, which has
    no unwind tables.
  * Lean's C code uses no C++ exceptions or `longjmp` across externs.
*
  * B12
  * The caller was compiled by Lean's C backend and a C compiler for x86-64 Linux, in the
    {ref "supported-configuration"}[supported configuration].
  * Checked by the build.
*
  * B13
  * If a CET shadow stack is active, its top entry on entry is `ra`.
  * A `call` pushes both; a tail `jmp` leaves the caller's entry, which matches the slot.
*
  * B14
  * The control bits of MXCSR are the default: round to nearest even, all exceptions masked, no
    FTZ, no DAZ (`MXCSR & 0xffc0 = 0x1f80`).
  * The psABI's initial state, kept because the control bits are callee-saved. Lean's runtime
    and compiled code never change them, and `-ffast-math` is not in the allowlist. FFI that
    calls `fesetround` or `_mm_setcsr` voids the guarantee.
*
  * B15
  * Alignment checking is off (`RFLAGS.AC = 0`), so an unaligned load raises no `#AC`.
  * Linux starts processes with `AC` clear, and Lean's runtime never sets it. Constants need not
    be naturally aligned. The 16-byte check of `movaps`, `movapd`, `movdqa` and `pcmpeqb` does
    not depend on `AC`, and the image check ensures their constants are aligned
    ({ref "profile-admits"}[What the profile admits]).
*
  * B16
  * The words `[rsp + 8, rsp + 8 + 8k)` hold, in argument order, the arguments for which no
    register of their class is left, each in the low bits of its word as in B7; they are
    readable and unchanged during the call.
  * psABI §3.2.3. The signature tests check the placement from C and from compiled Lean code.
:::

The guarantee says nothing about the MXCSR status flags or the arithmetic flags on return, which
are caller-saved, exactly as for Lean's own float code.

Kraken's {name}`SysV.Call` gives the routine a reservation that keeps what is stored in it, but
under B4a a real stack keeps only what lies at or above the current `rsp - 128`. The frame rules
({ref "profile-admits"}[Stack frames]) close the gap. Along a run, `rsp` first only moves down and
then only moves up, so a byte at or above `rsp - 128` stays there while `rsp` moves down, and a
load after `rsp` has moved up is at or above the current `rsp`, which has been above it since.
Every byte the routine reads has therefore kept its value since it was stored, or since the
routine could first read it, so the real run is the run of the model whose reservation starts
with the values the real stack had at those times. A theorem proved for every certified routine
states the facts this uses: the frame of each step, `rsp` at its depth, the bounds of each access,
and the order of consecutive frames ({name}`AsmExtern.Certified.firstReturn`).

An {ref "in-place"}[in-place routine] stores into its stack budget like any other routine, and the
same argument applies to it up to its first `ret` or its jump to the fallback.
{name}`AsmExtern.CertifiedInPlace.firstReturn` states the facts for every certified in-place
routine, for the program with the fallback stub made a jump back to the entry: each step is at an
admitted instruction with `rsp` at the depth of its frame, writes only at or above the red zone of
that `rsp` (or into the array's data, when the count is 1), and is followed by a step whose frame
follows its own ({name}`AsmExtern.Profile.Advance`), so that `rsp` only moves down and then only moves up.
The spec states the red-zone bound too: every step after the guard may read or write the budget
only at or above the red zone of its own `rsp` ({name}`AsmExtern.AboveRed`). At the jump to the
fallback, `rsp` is back at its entry value, so the stores of the routine lie below it, where the
prototype's own frame may overwrite them, and the call it receives depends on none of them.

# Why the borrowed-object assumptions hold
%%%
tag := "borrowed-objects"
%%%

The trusted base assumes that a borrowed object is live, of the right layout, and unchanged
during the call. The reasons are short. Lean's compiler passes a borrowed argument only while the
caller holds a reference, so the object is not freed. An object is updated in place only when its
reference count is one, by the thread holding that reference, and that thread is busy with the
call. So the bytes the routine may read do not change; only the reference count can, as another
thread takes or drops a reference to a shared object, and the routine never reads it
({name}`AsmExtern.Certified.firstReturn_footprint`). The boxes
of an array's elements are referenced by the array, so they live as long as it does.

Two object arguments may be the same object. The spec still holds, because the facts about each
are read-only and are not separated from each other.

The {name}`String` invariant (well-formed UTF-8, with the right byte and character counts) is
kept by every constructor except `lean.h`'s unchecked ones: C code that calls
`lean_mk_string_unchecked`, `lean_mk_string_from_bytes_unchecked` or
`lean_mk_ascii_string_unchecked` with arguments that do not match breaks it.

The model also assumes that every object is at a non-null, 8-byte aligned address and that its
whole extent lies below `2 ^ 47`, the top of the address profile
{name}`LeanObjectModel.AddrProfile.x86_64_4level` (`lean_object_model`'s
{name}`LeanObjectModel.ObjAddrOK` and {name}`LeanObjectModel.LeanHeap`). Lean's allocators and its
compactor align every object to 8 bytes, and the object tests check this for each allocator and
for compacted objects.

# Why the in-place assumptions hold
%%%
tag := "in-place-objects"
%%%

An {ref "in-place"}[in-place routine] writes its owned argument's data when the count is 1, and
its spec separates that data from everything the caller's frame holds, including every borrowed
argument. Lean's compiler and runtime give that separation for every call that Lean code makes.

 * *An exclusive object has no other reference.* A count of 1, with the caller holding a
   reference, means the caller's reference is the only one: no other object refers to it
   (`lean_object_model`'s {name}`LeanObjectModel.Uniq.sole`), and no other thread can reach it.
   The count can change only by an increment from a holder of a reference, so it stays 1 during
   the call.
 * *A borrowed argument is never the owned one.* Lean's RC pass increments a variable that it
   passes as owned and also as borrowed, or uses after the call, before the call
   (`addIncBeforeAux`, `src/Lean/Compiler/LCNF/ExplicitRC.lean:454-472` at Lean `v4.38.0-rc2`).
   So when the same object is passed as the owned `r` and a borrowed `x`, its count is at least 2
   and the routine falls back. This is the premise {name}`LeanObjectModel.BorrowKept`
   of `lean_object_model`: an invariant of the RC pass, not a theorem about the compiler.
 * *The runtime relies on the same premise.* Every in-place primitive of Lean's runtime writes an
   exclusive argument while the caller may pass others borrowed. `lean_byte_array_copy_slice`
   (`src/runtime/object.cpp:2347-2350` at `v4.38.0-rc2`) makes its destination exclusive and
   copies into it from a borrowed source with `memcpy`, relying on the ranges being disjoint.
 * *A persistent or multi-threaded object.* Its count is 0 or negative, so the guard falls back.
   Another thread may change a negative count while the routine runs, which is why only the guard
   may read the count ({name}`AsmExtern.CertifiedInPlace.firstExit_frame`).

The tests compile the aliasing callers of the design, in which one array is the owned argument
and a borrowed one, or is used after the call, or comes from a projection, a `match` or a tail
call, run them, and check that the results are right and that an array still in use is unchanged
(`tests/AsmExternTests/Main.lean`). A C caller that passes one reference as both owned and
borrowed breaks Lean's calling convention, and is outside the guarantee, like any C caller
(B12).

# Extern and export names
%%%
tag := "extern-names"
%%%

Lean writes extern symbols, export names and inline extern patterns into the C files of the
image verbatim, so the reader checks them in every module it reads: the whole import closure
outside the toolchain, dependencies included.

 * Every extern symbol and every `@[export]` name is a plain C identifier.
 * An extern symbol with the prefix `asm_extern_` belongs to an `@[asm_extern]` routine with its
   certificate. No `@[export]` name and no inline pattern may contain the prefix.
 * An inline `@[extern]` pattern may not contain `{`, `}`, `;`, a string or character literal,
   a `#` other than `#N`, a backslash or line break, a digraph such as `%:` or a trigraph such as
   `??=`, `_Pragma` or `__pragma`, `asm`, `__attribute__`, `__declspec`, `__extension__`,
   `typeof`, or unbalanced parentheses.

A dependency with such a pattern fails the build. These rules keep a pattern a single C
expression: Lean source cannot use one to close the caller's function and add C at file scope, to
declare an alias of a routine, or to spell the prefix in pieces. This is why arbitrary Lean source
cannot add C that patches a routine.
The filter works on substrings and is not a C parser. An allowed expression can still call a
function with side effects, which is why "no other code in the image writes the routine's bytes
at run time" stays in the trusted base.

```lean -show
end Manual.OddsAndEnds
```
