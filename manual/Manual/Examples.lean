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
open Kraken.X64 Kraken.X64.Stack AsmExternal
```

Each example here is elaborated, proved and accepted by `@[asm_extern]` when this manual is
built.
The first three are also among the repository's tests
([`tests/AsmExternalTests`](https://github.com/kim-em/asm_external/tree/main/tests/AsmExternalTests)),
where the test executable calls the linked assembly and checks its results; the last, SipHash-1-3,
has its own demo executable.

# `double`: one instruction

The smallest routine computes `x + x` with a single `leaq`, which adds `rdi` to itself and writes
`rax`:

```
double:
  leaq (%rdi,%rdi), %rax
  ret
```

It is proved `by asm_vcgen`, which is explained in {ref "specs"}[Writing specs and proofs].
The functional goal is `x.toBitVec + x.toBitVec = (double_prototype x).toBitVec`, which `simp`
closes.

# `umax`: a branch-free maximum

```lean -show
namespace Manual.Examples.Max
```

This routine takes two arguments and has no branch.
It copies `a` into `rax`, compares it with `b`, and conditionally moves `b` into `rax`.

```lean
def umax_prototype (a b : UInt64) : UInt64 := if a < b then b else a

def prog : Program := ⸨prog|
umax:
  movq %rdi, %rax
  cmpq %rsi, %rax
  cmovbq %rsi, %rax
  ret⸩
```

In the repository the assembly lives in a file,
[`Max.S`](https://github.com/kim-em/asm_external/blob/main/tests/AsmExternalTests/Max.S), read with
`include_asm "Max.S"`; here it is inline, with the same instructions.

After `cmpq`, the carry flag records whether `a - b` borrowed, that is whether `a < b` as
unsigned numbers, and `cmovb` moves `b` exactly then. `asm_vcgen` rewrites Kraken's carry flag to
that comparison, so the functional goal is
`(if a.toBitVec < b.toBitVec then b.toBitVec else a.toBitVec) = (umax_prototype a b).toBitVec`,
and `asm_vcgen` closes it with `simp`:

```lean
theorem umax_spec : Implements prog "umax" umax_prototype := by asm_vcgen
```

```lean -keep
@[asm_extern umax_spec] def umax := umax_prototype
```

```lean -show
end Manual.Examples.Max
```

# `isZero`: narrow types

```lean -show
namespace Manual.Examples.IsZero
```

This example takes a `UInt32` and returns a `Bool`, so only part of each register matters.
Lean passes the `UInt32` in the low 32 bits of `rdi`, with the upper half left as garbage, and
expects the `Bool` as a byte, 0 or 1, in the low 8 bits of `rax`.

```lean
def isZero_prototype (x : UInt32) : Bool := x == 0

def prog : Program := ⸨prog|
is_zero:
  testl %edi, %edi
  sete %al
  ret⸩
```

`testl %edi, %edi` sets the zero flag from the low 32 bits only, and `sete %al` writes that flag
to the low byte of `rax`, leaving the rest of `rax` alone.
This meets the spec, because `Implements` does not constrain the upper bits of a narrow result.
The argument hypothesis says only that the low 32 bits of `rdi` are `x`, and `asm_vcgen` rewrites
those bits to `x.toBitVec`. Reading the low byte back after `sete` gives the byte `sete` wrote. The
functional goal is `(x.toBitVec == 0#32) = isZero_prototype x`, which `asm_vcgen` closes with
`simp`:

```lean
theorem isZero_spec : Implements prog "is_zero" isZero_prototype := by asm_vcgen
```

```lean -keep
@[asm_extern isZero_spec] def isZero := isZero_prototype
```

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

The first three examples are written by hand.
This one is the unedited assembly output of a C compiler.

[SipHash](https://www.aumasson.jp/siphash/siphash.pdf) is a keyed hash by Aumasson and Bernstein.
It is a pseudorandom function from short messages to 64-bit values, so someone who does not know
the key cannot construct collisions, which lets a hash table resist flooding.
SipHash-1-3, with one round per message block and three to finish, is the variant Rust's standard
library uses for its hash maps.
The example's files are in
[`examples/SipHash`](https://github.com/kim-em/asm_external/tree/main/examples/SipHash).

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

def siphash13_prototype (k0 k1 m : UInt64) : UInt64 := sipHash 1 3 k0 k1 m
```

In the repository, `#guard`s check `sipHash 2 4` against the published SipHash-2-4 test vector and
`siphash13_prototype` against the values of Rust's `std::hash::DefaultHasher`.

## The assembly

The assembly is what clang 15.0.7 writes for the C reference,
[`siphash13.c`](https://github.com/kim-em/asm_external/blob/main/examples/SipHash/siphash13.c),
with

```
clang -O2 -fno-asynchronous-unwind-tables -fno-addrsig -fno-ident -S siphash13.c
```

The three `-fno-*` flags only remove directives (unwind tables, `.addrsig` and the compiler's
build string); the instructions are the same as with plain `-O2`.
The file is not edited, and CI reruns
[`regenerate.sh`](https://github.com/kim-em/asm_external/blob/main/examples/SipHash/regenerate.sh)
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
[`siphash13.s`](https://github.com/kim-em/asm_external/blob/main/examples/SipHash/siphash13.s).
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
[`SipHash.lean`](https://github.com/kim-em/asm_external/blob/main/examples/SipHash/SipHash.lean):
`toBitVec_rotl` says that `rotl` is `BitVec.rotateLeft`, which is how Kraken specifies `rolq`, and
`shrd_rotl16` says that clang's `shrdq` computes the rotate it replaces.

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
  omega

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
  · simp [h, show 48 + i < 64 by omega, eq_comm]
  · simp [h, show ¬ 48 + i < 64 by omega, show i - 16 ≠ 59 by omega,
      show 48 + i - 64 = i - 16 by omega, BitVec.getLsbD_eq_getElem, show i - 16 < 64 by omega]
```

The complete proof is:

```lean
-- The unfolded prototype is one deep term: `simp` needs more recursion depth than the default.
set_option maxRecDepth 2000 in
-- `kstep` logs every step it takes; the log is dropped.
#guard_msgs (drop info) in
theorem siphash13_spec : Implements prog "siphash13" siphash13_prototype := by
  asm_vcgen
  simp (disch := decide) only [siphash13_prototype, sipHash, sipRounds, sipRound,
    toBitVec_rotl, UInt64.reduceToNat, UInt64.toBitVec_xor, UInt64.toBitVec_add,
    UInt64.toBitVec_shiftLeft, UInt64.toBitVec_ofNat, shrd_rotl16]
  grind -lia -linarith
```

The proof has these steps:

 1. `asm_vcgen` runs all 86 instructions in Kraken's x86-64 semantics and proves the calling
    convention: nothing touched the stack or a callee-saved register, and `ret` returned to `ra`.
    It leaves one goal, `e = (siphash13_prototype k0 k1 m).toBitVec`, where `e` is the final `rax`
    as a `BitVec` term in the three arguments.
 2. `simp` unfolds the prototype into `BitVec` additions, xors and rotates, using the two lemmas
    for `rotl` and for the `shrdq`.
 3. Both sides are now 64-bit expressions that differ in the order of operations and in one update
    that cancels.
    `grind`, with its commutative-ring and associative-commutative reasoning (and its linear
    arithmetic switched off, since nothing here needs it), proves them equal.

## The binding

As in the other examples, the binding is one line:

```lean -keep
@[asm_extern siphash13_spec] def siphash13 := siphash13_prototype
```

The kernel and every proof see `siphash13 = siphash13_prototype`; compiled code calls clang's 86
instructions.

```lean -show
end Manual.Examples.SipHash
```

## The numbers

The proof of `siphash13_spec` elaborates in about 6 s at the default heartbeats, as fast as the
same proof written out without `asm_vcgen`.

The demo executable,
[`SipHashDemo.lean`](https://github.com/kim-em/asm_external/blob/main/examples/SipHash/SipHashDemo.lean),
checks the test vectors against both implementations and compares them on a million random
inputs.
Then it times ten million calls of each in the same loop, which derives each call's key and
message from a xorshift generator and xors the results together, so that no call can be skipped.
One side calls the verified assembly, `siphash13`; the other calls `siphash13_prototype`, which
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
