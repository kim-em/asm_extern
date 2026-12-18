/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import VersoManual
import Manual.Imports

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

-- The longest lines are proofs copied from the tests.
set_option verso.code.warnLineLength 100

#doc (Manual) "Examples" =>
%%%
tag := "examples"
file := "examples"
%%%

```lean -show
open Kraken.X64 Kraken.X64.Stack AsmExtern
```

These examples go beyond the exclusive or of {ref "quickstart"}[Quick start]: a branch-free
comparison, narrow argument and result types, 86 instructions of compiler output, a loop over
a Lean object, and the sign bit of a {name}`Float`. Each is elaborated, proved and accepted by
`@[asm_extern]` when this manual is built. The short ones are written with {ref "asm-extern-def"}[the command form], `asm_extern def`;
SipHash-1-3 and FNV-1a are written out as separate declarations, each explained in turn.
{ref "specs"}[Writing specs and proofs] explains the spec and the proof tactic {tactic}`asm_exec`
in detail.
The first two are also among the repository's tests
([`tests/AsmExternTests`](https://github.com/kim-em/asm_extern/tree/main/tests/AsmExternTests)),
where the test executable calls the linked assembly and checks its results; SipHash-1-3 and
FNV-1a have their own demo executables, and the last example's routines are in the tests too.

# `umax`: a branch-free maximum

```lean -show
namespace Manual.Examples.Max
```

This routine takes two arguments and has no branch.
It copies `a` into `rax`, compares it with `b`, and conditionally moves `b` into `rax`.
It is written with `asm_extern def`:

```lean -keep
asm_extern def umax (a b : UInt64) : UInt64 := if a < b then b else a
  implemented_by ⸨prog|
umax:
  movq %rdi, %rax
  cmpq %rsi, %rax
  cmovbq %rsi, %rax
  ret⸩ at "umax"
  proof by asm_exec
```

In the repository the assembly lives in a file,
[`Max.S`](https://github.com/kim-em/asm_extern/blob/main/tests/AsmExternTests/Max.S), read with
`implemented_by include_asm "Max.S" at "umax"`; here it is inline, with the same instructions.

After `cmpq`, the carry flag records whether `a - b` borrowed, that is whether `a < b` as
unsigned numbers, and `cmovb` moves `b` exactly then. {tactic}`asm_exec` runs the program
symbolically, proves the calling convention, and rewrites Kraken's carry flag to that comparison,
so the functional goal is
`(if a.toBitVec < b.toBitVec then b.toBitVec else a.toBitVec) = (umax.prototype a b).toBitVec`,
and {tactic}`asm_exec` closes it with {tactic}`simp`.

```lean -show
end Manual.Examples.Max
```

# `isZero`: narrow types

```lean -show
namespace Manual.Examples.IsZero
```

This example takes a {name}`UInt32` and returns a {name}`Bool`, so only part of each register
matters. Lean passes the {name}`UInt32` in the low 32 bits of `rdi`, with the upper half left as
garbage, and expects the {name}`Bool` as a byte, 0 or 1, in the low 8 bits of `rax`.

```lean -keep
asm_extern def isZero (x : UInt32) : Bool := x == 0
  implemented_by ⸨prog|
is_zero:
  testl %edi, %edi
  sete %al
  ret⸩ at "is_zero"
  proof by asm_exec
```

`testl %edi, %edi` sets the zero flag from the low 32 bits only, and `sete %al` writes that flag
to the low byte of `rax`, leaving the rest of `rax` alone.
This meets the spec, because the spec statement {name}`Implements` does not constrain the upper bits of
a narrow result ({ref "specs"}[Writing specs and proofs] lists the signatures and how each type is
passed).
The argument hypothesis says only that the low 32 bits of `rdi` are `x`, and {tactic}`asm_exec` rewrites
those bits to `x.toBitVec`. Reading the low byte back after `sete` gives the byte `sete` wrote. The
functional goal is `(x.toBitVec == 0#32) = isZero.prototype x`, which {tactic}`asm_exec` closes
with {tactic}`simp`.

```lean -show
end Manual.Examples.IsZero
```

# SipHash-1-3: 86 instructions of compiler output
%%%
tag := "siphash"
%%%

```lean -show
namespace Manual.Examples.SipHash
```

The first two examples are written by hand.
This one is the unedited assembly output of a C compiler.

[SipHash](https://www.aumasson.jp/siphash/siphash.pdf) is a keyed hash by Aumasson and Bernstein.
It is a pseudorandom function from short messages to 64-bit values, so someone who does not know
the key cannot construct collisions, which lets a hash table resist flooding.
SipHash-1-3, with one round per message block and three to finish, is the variant Rust's standard
library uses for its hash maps.
The example's files are in
[`examples/SipHash`](https://github.com/kim-em/asm_extern/tree/main/examples/SipHash).

## The prototype

The prototype is the algorithm as the paper describes it, for an 8-byte message, in plain Lean.
A SipRound adds, rotates and xors the four words of the state:

```lean
@[inline] def rotl (x n : UInt64) : UInt64 := (x <<< n) ||| (x >>> (64 - n))

structure State where
  v0 : UInt64
  v1 : UInt64
  v2 : UInt64
  v3 : UInt64

@[inline] def sipRound (s : State) : State :=
  let v0 := s.v0 + s.v1
  let v1 := rotl s.v1 13
  let v1 := v1 ^^^ v0
  let v0 := rotl v0 32
  let v2 := s.v2 + s.v3
  let v3 := rotl s.v3 16
  let v3 := v3 ^^^ v2
  let v0 := v0 + v3
  let v3 := rotl v3 21
  let v3 := v3 ^^^ v0
  let v2 := v2 + v1
  let v1 := rotl v1 17
  let v1 := v1 ^^^ v2
  let v2 := rotl v2 32
  ⟨v0, v1, v2, v3⟩

@[inline] def sipRounds : Nat → State → State
  | 0, s => s
  | n + 1, s => sipRounds n (sipRound s)
```

The key sets up the state; the message, and then a final block carrying its length, are each
xored in around `c` rounds; `d` more rounds mix the state, and its four words are xored together:

```lean
def sipHash (c d : Nat) (k0 k1 m : UInt64) : UInt64 :=
  let s : State := ⟨k0 ^^^ 0x736f6d6570736575, k1 ^^^ 0x646f72616e646f6d,
                    k0 ^^^ 0x6c7967656e657261, k1 ^^^ 0x7465646279746573⟩
  let compress (s : State) (b : UInt64) : State :=
    let s := sipRounds c { s with v3 := s.v3 ^^^ b }
    { s with v0 := s.v0 ^^^ b }
  let s := compress s m
  let s := compress s ((8 : UInt64) <<< 56)
  let s := sipRounds d { s with v2 := s.v2 ^^^ 0xff }
  s.v0 ^^^ s.v1 ^^^ s.v2 ^^^ s.v3

def siphash13.prototype (k0 k1 m : UInt64) : UInt64 := sipHash 1 3 k0 k1 m
```

In the repository, `#guard`s check {lean}`sipHash 2 4` against the published SipHash-2-4 test
vector and {name}`siphash13.prototype` against the values of Rust's `std::hash::DefaultHasher`.

## The assembly

The assembly is what clang 15.0.7 writes for the C reference,
[`siphash13.c`](https://github.com/kim-em/asm_extern/blob/main/examples/SipHash/siphash13.c),
with

```
clang -O2 -fno-asynchronous-unwind-tables -fno-addrsig -fno-ident -S siphash13.c
```

The three `-fno-*` flags only remove directives (unwind tables, `.addrsig` and the compiler's
build string); the instructions are the same as with plain `-O2`.
The file is not edited, and CI reruns
[`regenerate.sh`](https://github.com/kim-em/asm_extern/blob/main/examples/SipHash/regenerate.sh)
with clang 15 and checks that the output is the committed file, byte for byte.
The function begins:

```
	.globl	siphash13                       # -- Begin function siphash13
	.p2align	4, 0x90
	.type	siphash13,@function
siphash13:                              # @siphash13
# %bb.0:
	movabsq	$8317987319222330741, %r8       # imm = 0x736F6D6570736575
	xorq	%rdi, %r8
	movabsq	$7237128888997146477, %rax      # imm = 0x646F72616E646F6D
	xorq	%rsi, %rax
```

It continues for 86 instructions in all: `movabsq`, `movq`, `addq`, `xorq`, `rolq`, one `shrdq`
and the `retq`.
The whole file is
[`siphash13.s`](https://github.com/kim-em/asm_extern/blob/main/examples/SipHash/siphash13.s).
`include_asm` reads it as clang wrote it, comments and directives included, and rejects any
directive it does not know:

```
def prog : Program := include_asm "siphash13.s"
```

```lean -show
def prog : Program := include_asm "../../examples/SipHash/siphash13.s"
```

Clang does not translate the C line by line.
It interleaves consecutive rounds, turns one rotate after an xor into a `shrdq` that reads the word
from before the xor, and drops an update in the last round whose two copies cancel in the output.

## The proof

The proof does not depend on these details.
It uses two small lemmas, both in
[`SipHash.lean`](https://github.com/kim-em/asm_extern/blob/main/examples/SipHash/SipHash.lean):
`toBitVec_rotl` says that {name}`rotl` is {name}`BitVec.rotateLeft`, which is how Kraken
specifies `rolq`, and `shrd_rotl16` says that clang's `shrdq` computes the rotate it replaces.

```lean -show
theorem toBitVec_rotl (x n : UInt64) (h0 : 0 < n) (h : n < 64) :
    (rotl x n).toBitVec = x.toBitVec.rotateLeft n.toNat := by
  have h' : n.toNat < 64 := h
  have : 0 < n.toNat := h0
  rw [BitVec.rotateLeft_def]
  simp only [rotl, UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt64.toBitVec_shiftRight,
    UInt64.toBitVec_sub, BitVec.shiftLeft_eq', BitVec.ushiftRight_eq']
  congr 2
  simp [BitVec.toNat_umod, BitVec.toNat_sub, Nat.mod_eq_of_lt h']
  lia

theorem shrd_rotl16 (x : BitVec 64) :
    BitVec.setWidth 64 ((x.append (x ^^^ 576460752303423488#64)) >>> 48) =
      (x ^^^ 576460752303423488#64).rotateLeft 16 := by
  have hc : 576460752303423488#64 = BitVec.twoPow 64 59 := by decide
  rw [hc]
  change BitVec.setWidth 64 ((x ++ (x ^^^ BitVec.twoPow 64 59)) >>> 48) = _
  ext i hi
  simp only [BitVec.getElem_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append,
    BitVec.getElem_rotateLeft, BitVec.getElem_xor, BitVec.getLsbD_xor, BitVec.getLsbD_twoPow,
    BitVec.getElem_twoPow]
  by_cases h : i < 16
  · simp [h, show 48 + i < 64 by lia, eq_comm]
  · simp [h, show ¬ 48 + i < 64 by lia, show i - 16 ≠ 59 by lia,
      show 48 + i - 64 = i - 16 by lia, BitVec.getLsbD_eq_getElem, show i - 16 < 64 by lia]
```

The complete proof is:

```lean
-- `kstep` logs every step it takes; the log is dropped.
#guard_msgs (drop info) in
theorem siphash13.spec : Implements prog "siphash13" siphash13.prototype := by
  asm_exec
  rw [hrdx₁, shrd_rotl16] at hrdx₃
  simp (disch := decide) only [siphash13.prototype, sipHash, sipRounds, sipRound,
    toBitVec_rotl, UInt64.reduceToNat, UInt64.toBitVec_xor, UInt64.toBitVec_add,
    UInt64.toBitVec_shiftLeft, UInt64.toBitVec_ofNat]
  grind -lia -linarith
```

The proof has these steps:

 1. {tactic}`asm_exec` runs all 86 instructions in Kraken's x86-64 semantics and proves the calling
    convention: nothing touched the stack or a callee-saved register, and `ret` returned to `ra`.
    It leaves one goal, the final `rax` against `(siphash13.prototype k0 k1 m).toBitVec`. The
    values the instructions compute are named after the register that holds them, `rax₁`, `r8₂`,
    and so on, each with its definition as a hypothesis, such as
    `hrax₁ : rax₁ = 7237128888997146477#64 ^^^ k1.toBitVec`. A value used once is substituted
    into its use.
 2. {tactic}`rw` turns the `shrdq` into the rotation it computes, in the definition of `rdx₃`.
 3. {tactic}`simp` unfolds the prototype into {name}`BitVec` additions, xors and rotates, using the lemma for
    {name}`rotl`.
 4. The two sides now agree up to the order of operations and one update that cancels. {tactic}`grind`,
    with its commutative-ring and associative-commutative reasoning (and its linear arithmetic
    switched off, since nothing here needs it), proves them equal, working through the
    definitions of the named values.

## The binding

As in the other examples, the binding is one line:

```lean -keep
@[asm_extern siphash13.spec] def siphash13 := siphash13.prototype
```

The kernel and every proof see `siphash13 = siphash13.prototype`; compiled code calls
clang's 86 instructions.

```lean -show
end Manual.Examples.SipHash
```

## The numbers

The proof of {name Manual.Examples.SipHash.siphash13.spec}`siphash13.spec` elaborates in about 6 s at the default heartbeats, as fast as
the same proof written out without {tactic}`asm_exec`.

The demo executable,
[`SipHashDemo.lean`](https://github.com/kim-em/asm_extern/blob/main/examples/SipHash/SipHashDemo.lean),
checks the test vectors against both implementations and compares them on a million random
inputs.
Then it times ten million calls of each in the same loop, which derives each call's key and
message from a xorshift generator and xors the results together, so that no call can be skipped.
One side calls the verified assembly, `siphash13`; the
other calls {name Manual.Examples.SipHash.siphash13.prototype}`siphash13.prototype`, which
is the code Lean's compiler generates from the definition.
On the development machine, an AMD Zen 4 server, the assembly takes 11.5 ns per call and the
compiled Lean 32.6 ns; on GitHub's `ubuntu-24.04` CI runner, 8.1 ns against 22.3 ns.

## Running it

On x86-64 Linux, with the tools of {ref "quickstart"}[Quick start], from a clone of the
repository:

```
lake build SipHash siphash_demo                 # proof, subset check, object check
lake exe siphash_demo                           # test vectors, 10^6 comparisons, timing
lake run asm_extern_imagecheck siphash_demo     # image check of the linked executable
lake run asm_extern_replay --image siphash_demo # kernel replay, bound to the checked image
```

The first builds and checks the proof and the object file, the second runs the demo, the third
checks that the linked executable calls exactly the certified bytes, and the fourth re-checks the
certificate in the kernel, bound to that executable.
{ref "trust"}[What is checked, and what you trust] explains what each of these guarantees.

# FNV-1a: a loop over a `ByteArray`
%%%
tag := "fnv1a"
%%%

```lean -show
namespace Manual.Examples.FNV1a
open Kraken (WellFormedLayout)
```

This example reads a Lean object. `fnv1a` takes a borrowed `@& ByteArray`, which Lean
passes as a `lean_object*`, and the routine reads the array's size and bytes from the object
directly, one byte per iteration of a loop.
The example's files are in
[`examples/FNV1a`](https://github.com/kim-em/asm_extern/tree/main/examples/FNV1a), and the
object layouts in {ref "object-layouts"}[Object layouts].

## The prototype

FNV-1a is a simple non-cryptographic hash: for each byte, xor it into the state and multiply by a
prime.

```lean
/-- The FNV-1a 64-bit offset basis. -/
def offsetBasis : UInt64 := 14695981039346656037

/-- The FNV 64-bit prime, `2^40 + 2^8 + 0xb3`. -/
def prime : UInt64 := 1099511628211

/-- One step of FNV-1a: xor in the byte, then multiply by the prime. -/
def fnvStep (h : UInt64) (x : UInt8) : UInt64 := (h ^^^ x.toUInt64) * prime

/-- FNV-1a, 64-bit, over the bytes of `b`. -/
def fnv1a.prototype (b : @& ByteArray) : UInt64 := b.data.foldl fnvStep offsetBasis

-- The published test vectors (Fowler, Noll, Vo).
#guard fnv1a.prototype ByteArray.empty == 0xcbf29ce484222325
#guard fnv1a.prototype "a".toUTF8 == 0xaf63dc4c8601ec8c
#guard fnv1a.prototype "foobar".toUTF8 == 0x85944171f73967e8
```

## The assembly

A {name}`ByteArray` object has its size, `m_size`, eight bytes at offset 8, and its bytes from offset
24. The routine loads the size into `rcx`, keeps the index in `rdx` and the hash in `rax`, and
loads each byte with an indexed `movb`:

```lean
/-- `rdi` is the object; `rcx` its size, `rdx` the index, `rax` the hash and `r8` the prime. -/
def prog : Program := ⸨prog|
fnv1a:
  movq 8(%rdi), %rcx
  movabsq $0xcbf29ce484222325, %rax
  movabsq $0x100000001b3, %r8
  xorl %edx, %edx
loop:
  cmpq %rcx, %rdx
  je done
  movb 24(%rdi,%rdx), %r9b
  xorb %r9b, %al
  imulq %r8, %rax
  incq %rdx
  jmp loop
done:
  ret
⸩
```

## The proof

In the spec, the object is a read-only fact about memory, {name}`ByteArray.At` of the pointer `p`
and the array; for its bytes `bs`, the size field at `p + 8` holds `bs.length`, and the bytes `bs`
are at `p + 24` ({name}`ByteArray.At.foot`). Nothing is said about the object's header, so a proof
cannot read it (its reference count may change while the routine runs), and nothing about the bytes
after the last one. Each load from the object leaves a goal that the loaded byte lies inside `bs`.

{tactic}`asm_exec` proves a loop only from a block spec at its head
({ref "large"}[Proving large routines]); this proof is written out instead, with Kraken's
{name}`tailrec_loop` and
an invariant: at `loop:`, `rdx` is an index `i ≤ bs.length` and `rax` is the hash of the first `i`
bytes.

```lean
/-- The hash of the first `i` bytes: the loop invariant. -/
def hashTake (bs : List UInt8) (i : Nat) : UInt64 := (bs.take i).foldl fnvStep offsetBasis

theorem hashTake_succ (bs : List UInt8) (i : Nat) (h : i < bs.length) :
    hashTake bs (i + 1) = fnvStep (hashTake bs i) bs[i] := by
  simp only [hashTake, List.take_add_one, List.getElem?_eq_getElem h, Option.toList_some,
    List.foldl_append, List.foldl_cons, List.foldl_nil]
```

The loop body, from `loop:` to `loop:` or to `done:`, is a lemma, `loop_body`, proved by running
its instructions with `kstep`, Kraken's symbolic execution ({ref "specs"}[Writing specs and
proofs] walks through it on a small example); the bounds goal of the byte load follows from the
loop condition `rdx < rcx`. The routine's proof reads the object from the call precondition, runs
the prologue, applies {name}`tailrec_loop` with the invariant and the measure `bs.length - i`, and
returns:

```lean -show
-- `kstep` logs every step it takes; the log is dropped.
#guard_msgs (drop info) in
/-- One iteration, from `loop:` back to `loop:` or on to `done:`. At index `i = rdx` it either
leaves (when `i` is the size) or hashes the byte `bs[i]`, read from the object's data. -/
theorem loop_body [WellFormedLayout prog] (s : MachineData) (bs : List UInt8) (i : Nat)
    {R0 : Mem 64 → Prop} (h : s.dmem =⋆ Eq (bs.At (s.regs.rdi.toBitVec + 24)) ⋆ R0) (hn : bs.length < 2 ^ 64)
    (hrcx : s.regs.rcx.toNat = bs.length) (hrdx : s.regs.rdx.toNat = i)
    (hr8 : s.regs.r8 = 1099511628211) (hi : i ≤ bs.length) :
    Eventually (step1 prog.toExecutable)
      (fun st => st.data.regs.rdi = s.regs.rdi ∧ st.data.regs.rcx = s.regs.rcx ∧
        st.data.regs.r8 = s.regs.r8 ∧ st.data.regs.rsp = s.regs.rsp ∧ st.data.df = s.df ∧
        SysV.SavedRegs s st.data ∧ st.data.dmem = s.dmem ∧
        ((i = bs.length ∧ st.pc = prog.toExecutable.addrOf 13 ∧ st.data.regs.rax = s.regs.rax) ∨
         (∃ hlt : i < bs.length, st.pc = prog.toExecutable.addrOf 5 ∧
           st.data.regs.rdx = s.regs.rdx + 1 ∧
           st.data.regs.rax = fnvStep s.regs.rax bs[i])))
      ⟨s, prog.toExecutable.addrOf 5⟩ := by
  sym =>
  kstep 2
  tactic =>
  rename_i v status
  have hv : v = s.regs.rdx.toBitVec - s.regs.rcx.toBitVec := by grind
  by_cases hin : i = bs.length
  · have hc : (v == BitVec.zero 64) = true := by
      have e : s.regs.rdx.toBitVec = s.regs.rcx.toBitVec :=
        BitVec.eq_of_toNat_eq (show s.regs.rdx.toNat = s.regs.rcx.toNat by lia)
      rw [hv, e]; simp [BitVec.zero]
    simp only [hc, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact .done _ ⟨rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, .inl ⟨hin, rfl, rfl⟩⟩
  · have hc : (v == BitVec.zero 64) = false := by
      rw [hv]; simp only [BitVec.zero, beq_eq_false_iff_ne]
      intro h0
      have := congrArg BitVec.toNat h0
      have h1 : s.regs.rdx.toBitVec.toNat = i := hrdx
      have h2 : s.regs.rcx.toBitVec.toNat = bs.length := hrcx
      rw [BitVec.toNat_sub, h1, h2] at this
      simp at this
      lia
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    have hlt : i < bs.length := by lia
    have hin' : ((s.regs.rdi.toBitVec + s.regs.rdx.toBitVec + 24#64) -
        (s.regs.rdi.toBitVec + 24)).toNat + 1 ≤ bs.length := by
      have e : s.regs.rdi.toBitVec + s.regs.rdx.toBitVec + 24#64 - (s.regs.rdi.toBitVec + 24) =
          s.regs.rdx.toBitVec := by bv_omega
      rw [e]; show s.regs.rdx.toNat + 1 ≤ _; lia
    have hidx : (s.regs.rdi.toBitVec + s.regs.rdx.toBitVec + 24#64 -
        (s.regs.rdi.toBitVec + 24)).toNat = i := by
      have e : s.regs.rdi.toBitVec + s.regs.rdx.toBitVec + 24#64 - (s.regs.rdi.toBitVec + 24) =
          s.regs.rdx.toBitVec := by bv_omega
      rw [e]; exact hrdx
    sym =>
    kstep 1
    case h_mem => tactic =>
      simp (config := { zetaDelta := true })
      exact AsmExtern.FloatStep.consts_slice h (by lia) hin'
    case h_len => exact AsmExtern.FloatStep.slice_length hin'
    kstep 4
    tactic =>
    refine .done _ ⟨rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, .inr ⟨hlt, rfl, ?_, ?_⟩⟩
    · simp (config := { zetaDelta := true })
    · simp (config := { zetaDelta := true }) only [hidx, List.drop_eq_getElem_cons hlt,
        List.take_succ_cons, List.take_zero, Nat.shiftRight_zero, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, setWidth_replaceLow8, replaceLow_xor8, Int.ofBytes_cons]
      rw [hr8]
      apply UInt64.toBitVec_inj.mp
      simp [fnvStep, prime, Int.ofBytes]
```

```lean
-- `kstep` logs every step it takes; the log is dropped.
#guard_msgs (drop info) in
theorem fnv1a.spec : Implements prog "fnv1a" fnv1a.prototype := by
  refine Implements.introPre (by decide) (by decide) (by decide) ?_
  intro _ R ra sa hsa
  obtain rfl := List.eq_nil_of_length_eq_zero hsa
  rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? rfl]
  intro t hcall
  obtain ⟨m0, ⟨⟨b0, hb0⟩, -⟩, hpart⟩ := SysV.Call.pre hcall
  have hb := (hb0.part hpart).foot
  obtain ⟨hal, hdf, hmem⟩ := hcall
  simp only [stackArgs_nil, Std.ExtHashMap.emp_sep] at hmem
  generalize hbs : b0.data.toList = bs at hb
  obtain ⟨⟨hp0, -, hpn⟩, ⟨Rs, hsz⟩, ⟨R0, hdat⟩⟩ := hb
  have hn : bs.length < 2 ^ 64 := by have := t.regs.rdi.toBitVec.isLt; lia
  let Q (st : MachineState) : Prop :=
    st.pc = prog.toExecutable.addrOf 13 ∧ st.data.regs.rax = hashTake bs bs.length ∧
    st.data.regs.rsp = t.regs.rsp ∧ st.data.df = false ∧ SysV.SavedRegs t st.data ∧
    st.data.dmem = t.dmem
  refine eventually_trans _ Q _ _ ?_ ?_
  · sym =>
    kstep 1
    case h_mem => tactic => simp (config := { zetaDelta := true }); exact hsz
    case h_len => exact Int.toBytes_length _ _
    kstep 3
    tactic =>
    rename_i v32 _
    have hv32 : v32 = 0 := by grind
    refine tailrec_loop
      (onLoop := fun (i : Nat) st =>
        st.pc = prog.toExecutable.addrOf 5 ∧ i ≤ bs.length ∧
        st.data.regs.rdi = t.regs.rdi ∧ st.data.regs.rcx.toNat = bs.length ∧
        st.data.regs.rdx.toNat = i ∧ st.data.regs.rax = hashTake bs i ∧
        st.data.regs.r8 = 1099511628211 ∧ st.data.regs.rsp = t.regs.rsp ∧
        st.data.df = false ∧ SysV.SavedRegs t st.data ∧ st.data.dmem = t.dmem)
      (onExit := fun _ => Q)
      (fun i' i => bs.length - i' < bs.length - i)
      (InvImage.wf (fun i => bs.length - i) Nat.lt_wfRel.wf) 0
      ⟨rfl, Nat.zero_le _, rfl, ?_, ?_, rfl, rfl, rfl, hdf, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
      ?_ (fun _ h => h)
    · show (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 ↑bs.length))).toNat = bs.length
      rw [ofBytes_toBytes]
      simp only [Int.take, BitVec.toNat_ofInt]
      lia
    · simp (config := { zetaDelta := true }) [hv32]
    · rintro i ⟨s, pc⟩ ⟨hpc, hi, hrdi, hrcx, hrdx, hrax, hr8, hrsp, hdf', hsaved, hdm⟩
      dsimp only at hpc hi hrdi hrcx hrdx hrax hr8 hrsp hdf' hsaved hdm
      subst hpc
      have h : s.dmem =⋆ Eq (bs.At (s.regs.rdi.toBitVec + 24)) ⋆ R0 := by rw [hdm, hrdi]; exact hdat
      refine eventually_weaken _ _ _ _ ?_ (loop_body s bs i h hn hrcx hrdx hr8 hi)
      rintro st ⟨hrdi', hrcx', hr8', hrsp', hdf'', hsaved', hdm', hcase⟩
      have hsaved_t : SysV.SavedRegs t st.data :=
        ⟨hsaved'.1.trans hsaved.1, hsaved'.2.1.trans hsaved.2.1,
         hsaved'.2.2.1.trans hsaved.2.2.1, hsaved'.2.2.2.1.trans hsaved.2.2.2.1,
         hsaved'.2.2.2.2.1.trans hsaved.2.2.2.2.1, hsaved'.2.2.2.2.2.trans hsaved.2.2.2.2.2⟩
      rcases hcase with ⟨rfl, hpc', hrax'⟩ | ⟨hlt, hpc', hrdx', hrax'⟩
      · exact .break ⟨hpc', hrax'.trans hrax, hrsp'.trans hrsp, hdf''.trans hdf', hsaved_t,
          hdm'.trans hdm⟩
      · refine .loop (i + 1) ⟨hpc', hlt, hrdi'.trans hrdi, by rw [hrcx']; exact hrcx, ?_,
          ?_, hr8'.trans hr8, hrsp'.trans hrsp, hdf''.trans hdf', hsaved_t, hdm'.trans hdm⟩
          (by lia) (fun _ h => h)
        · rw [hrdx', UInt64.toNat_add, hrdx]; simp; lia
        · rw [hrax', hrax, hashTake_succ bs i hlt]
  · rintro ⟨s, pc⟩ ⟨hpc, hrax, hrsp, hdf', hsaved, hdm⟩
    dsimp only at hpc hrax hrsp hdf' hsaved hdm
    subst hpc
    have h_ret : s.dmem =⋆ RetCell ra s.regs.rsp.toBitVec ⋆
        (Owned 0 (s.regs.rsp.toBitVec - 0#64) ⋆ (Consts prog ⋆ R)) := by
      rw [hdm, hrsp]
      exact Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => Std.ExtHashMap.sep_mono
        (fun _ h => h) (fun _ h => Std.ExtHashMap.sep_mono (fun _ h => h)
          (fun _ (h : WithPre R _ _) => h.1) h) h) hmem
    sym => kstep; tactic =>
    refine .done _ ⟨?_, ⟨?_, hdf', hsaved, ?_⟩, ?_⟩
    · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
    · simp (config := { zetaDelta := true }) [hrsp]
    · simp only [stackArgs_nil, Std.ExtHashMap.emp_sep]
      rw [← hrsp]
      exact Owned.intro h_ret (Int.toBytes_length _ _)
    · intro x hx
      have hxb : x.data.toList = bs := by rw [hx.unique (hb0.part hpart), hbs]
      change Holds _ _
      rw [holds_uint64]
      show s.regs.rax = _
      rw [hrax, fnv1a.prototype, ← Array.foldl_toList, hxb, hashTake, List.take_length]
```

## The binding

```lean -keep
@[asm_extern fnv1a.spec] def fnv1a := fnv1a.prototype
```

```lean -show
end Manual.Examples.FNV1a
```

## Running it

The demo executable,
[`FNV1aDemo.lean`](https://github.com/kim-em/asm_extern/blob/main/examples/FNV1a/FNV1aDemo.lean),
checks the published test vectors and compares the assembly with the compiled prototype on arrays
of every length up to 5000 bytes and on larger ones (so from each of the runtime's allocation
paths), on slices, and on arrays in a compacted region, the form of `.olean` data, mapped
read-only from a file. On the development machine the assembly takes about 1.1 ns per byte and
the compiled Lean about 1.7 ns.

```
lake build FNV1a fnv1a_demo                    # proof, subset check, object check
lake exe fnv1a_demo                            # test vectors, comparisons, timing
lake run asm_extern_imagecheck fnv1a_demo      # image check of the linked executable
lake run asm_extern_replay --image fnv1a_demo  # kernel replay, bound to the checked image
```

# `fneg` and `copysign`: the sign bit of a `Float`
%%%
tag := "sign-bits"
%%%

```lean -show
namespace Manual.Examples.SignBits
```

C compilers negate a `double`, take its absolute value and copy a sign with the SSE bitwise
instructions, on masks in the constants. For `double f_neg(double x) { return -x; }`,
`clang -O2` prints (with its directives left out):

```
f_neg:
        xorps   .LCPI1_0(%rip), %xmm0
        retq
.LCPI1_0:
        .quad   0x8000000000000000
        .quad   0x8000000000000000
```

`fabs` is the same with `andps` and the mask `0x7fffffffffffffff`. As a routine for Lean's
negation, this needs two changes. The profile admits the bitwise instructions between registers
only, so the mask is loaded with `movsd` first. And a NaN result must be the canonical NaN
({ref "canonical-nan"}[Float results and the canonical NaN]), so the routine compares the result
with itself with `ucomisd`, which sets the parity flag exactly when it is a NaN, and replaces it:

```lean -keep
def fnegProg : Program := ⸨prog|
fneg:
  movsd .LCsign(%rip), %xmm1
  xorps %xmm1, %xmm0
  ucomisd %xmm0, %xmm0
  jnp .Ldone
  movabsq $0x7ff8000000000000, %rax
  movq %rax, %xmm0
.Ldone:
  ret
.LCsign:
⸩ ++ ([.byteArray ⟨#[0, 0, 0, 0, 0, 0, 0, 0x80]⟩] : Program)

theorem fneg.spec : Implements fnegProg "fneg" (fun x : Float => -x) := by
  asm_exec
  all_goals
    asm_clean at hb₁
    have hk : BitVec.ofInt 64 (Int.ofBytes (List.take 8 (List.drop 0
        [0, 0, 0, 0, 0, 0, 0, 128]))) = 0x8000000000000000#64 := by decide
    simp (disch := decide) only [hk, BitVec.setWidth_xor, BitVec.setWidth_setWidth_of_le,
      BitVec.setWidth_eq, F64.pf_cmpRflags, Bool.or_self, Bool.not_eq_true', Bool.not_eq_false]
      at hb₁ ⊢
    subst hx
    simp (disch := decide) only [BitVec.setWidth_setWidth_of_le]
    generalize BitVec.setWidth 64 (t.zmms.get512 RegMm.mm0) = b at hb₁ ⊢
  · exact F64.eq_toBits_of_canon (F64.canon_of_isNaNBits_eq_false hb₁) (F64.ofBits_xor_neg b)
  · exact F64.eq_toBits_of_eq_canon (by rw [F64.canon_of_isNaNBits hb₁]; decide)
      (F64.ofBits_xor_neg b)
```

{tactic}`asm_exec` reads the mask from the constants and leaves one goal per branch, with the
branch condition `hb₁` in terms of the flags of `ucomisd`. The first lines put the bits in terms
of the argument's bits `b`: the low 64 bits of the `xorps` are `b ^^^ 0x8000000000000000#64`, and
{name}`F64.pf_cmpRflags` says that the parity flag is {name}`F64.isNaNBits` of the compared
patterns. {name}`F64.ofBits_xor_neg` says that flipping the sign bit negates the value, for every
pattern, NaNs included. On the branch without a NaN the result is its own canonical form, and on
the other the routine returns the canonical NaN, which is `canon` of the result, as in
{ref "canonical-nan"}[Float results and the canonical NaN].

`copysign(x, y)` compiles to an `andps` of `y` with the sign mask, an `andps` of `x` with the
magnitude mask and an `orps`. Lean has no `copysign`; the repository's version has the prototype
`if y.toBits.toBitVec.msb then -x.abs else x.abs`. A NaN `y` denotes Lean's NaN, whose sign bit is
clear, while the routine receives whatever sign bit the caller's NaN has, so the routine first
clears `y` if it is a NaN. With `andnps`, which computes `(NOT dst) AND src`, the sign mask alone
also gives the magnitude of `x`:

```lean -keep
def copysignProg : Program := ⸨prog|
copysign:
  ucomisd %xmm1, %xmm1
  jnp .Lsign
  xorps %xmm1, %xmm1
.Lsign:
  movsd .LCsign(%rip), %xmm2
  andps %xmm2, %xmm1
  andnps %xmm0, %xmm2
  orps %xmm1, %xmm2
  ucomisd %xmm2, %xmm2
  jnp .Ldone
  movabsq $0x7ff8000000000000, %rax
  movq %rax, %xmm2
.Ldone:
  movaps %xmm2, %xmm0
  ret
.LCsign:
⸩ ++ ([.byteArray ⟨#[0, 0, 0, 0, 0, 0, 0, 0x80]⟩] : Program)

theorem copysign_admits : Profile.admits copysignProg "copysign" = true := by decide +kernel
```

Its proof, and that of `fabs`, are in
[`tests/AsmExternTests/SignBits.lean`](https://github.com/kim-em/asm_extern/blob/main/tests/AsmExternTests/SignBits.lean),
where the test executable compares the three routines with their prototypes, and
`tests/floats/run.sh` calls them from C with NaN arguments of either sign and any payload. Once
the memory forms are admitted, the masks can be read in place, as clang does.

```lean -show
end Manual.Examples.SignBits
```
