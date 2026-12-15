/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

import Kraken.X64.Parser
public import AsmExtern
public import AsmExternTests.Float
import all AsmExternTests.Float

/-! # The NaN rule with `AsmExtern.FloatCanon` (`docs/floats.md` §3.4)

The functional goal of a float routine is `r = (f x).toBits.toBitVec` for the bits `r` it
returns. `F32.eq_toBits_of_eq_canon` splits it into a fact about the encoding (`r` is `canon s`,
for the bits `s` of the result before the routine canonicalizes it: a bit-vector fact), and an
equation between Lean values (`Float32.ofBits s = f x`), which the bridge's `simp` lemmas prove
for every NaN pattern of the arguments.

* `fadd` is `x + y`: `addss`, then the canonical NaN if the sum is a NaN. Without the library,
  the proof would need that x86's `addss` turns every NaN operand into a NaN, to show that
  `canon (add (canon a) (canon b)) = canon (add a b)`.
* `fmul64` is the same for `Float` multiplication.
* `fabs` is `AsmExternTests.Float.Fabs.prog` again, proved with `asm_vcgen` and the library
  (compare `Fabs.fabs_spec`, which unfolds `canon` and `isNaNBits` by hand).
* `fabsBits` is the same program against a prototype given by a bit-level function `g`, with
  `F32.toBits_ofBits_comp`: the obligations `canon (g b) = g b` and `g (canon b) = g b` follow
  from `F32.canon_comp_of_eq` and `F32.comp_canon_of_eq`.

`tests/floats/rawnan.c` calls `fadd` and `fmul64` from C with raw NaN patterns. -/

open Kraken.X64 Kraken.X64.Stack AsmExtern

public section

namespace AsmExternTests.FloatCanon

/-- The test of a `cmp c, r` and `jbe` that `kstep` leaves: `r ≤ c`, unsigned. -/
theorem below_iff (r c : BitVec 32) : ((decide (r < c) || r - c == 0#32) = true) ↔ r ≤ c := by
  simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
  bv_omega

theorem below_iff64 (r c : BitVec 64) : ((decide (r < c) || r - c == 0#64) = true) ↔ r ≤ c := by
  simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
  bv_omega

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

def fadd_prototype (x y : Float32) : Float32 := x + y

theorem fadd_spec : ImplementsFloat faddProg "fadd" fadd_prototype := by
  asm_vcgen
  subst hd hx hy
  simp (disch := decide) only [BitVec.setWidth_setWidth_of_le, fadd_prototype]
  exact F32.eq_toBits_of_eq_canon (F32.ite_eq_canon (below_iff _ _) (by decide)) (by simp)

def fmulProg : Program := ⸨prog|
fmul64:
  mulsd %xmm1, %xmm0
  movq %xmm0, %rax
  movabsq $0x7fffffffffffffff, %rcx
  andq %rax, %rcx
  movabsq $0x7ff0000000000000, %rdx
  cmpq %rdx, %rcx
  jbe .Ldone
  movabsq $0x7ff8000000000000, %rax
.Ldone:
  movq %rax, %xmm0
  ret
⸩

def fmul_prototype (x y : Float) : Float := x * y

theorem fmul_spec : ImplementsFloat fmulProg "fmul64" fmul_prototype := by
  asm_vcgen
  subst hd hx hy
  simp (disch := decide) only [BitVec.setWidth_setWidth_of_le, fmul_prototype]
  exact F64.eq_toBits_of_eq_canon
    (F64.ite_eq_canon (by rw [below_iff64, BitVec.and_comm]) (by decide)) (by simp)

/-- `fabs`, with `asm_vcgen` and the library. -/
theorem fabs_spec :
    ImplementsFloat Float.Fabs.prog "fabs" Float.Fabs.fabs_prototype := by
  asm_vcgen
  subst hv hx
  simp (disch := decide) only [BitVec.setWidth_setWidth_of_le, Float.Fabs.fabs_prototype]
  refine F32.eq_toBits_of_eq_canon (F32.ite_eq_canon ?_ (by decide)) (by simp)
  rw [below_iff, BitVec.and_assoc, BitVec.and_self]

/-- The bits `Float32.abs` returns, as a function on bits. -/
def absBits (b : BitVec 32) : BitVec 32 := F32.canon (b &&& 0x7fffffff#32)

/-- A prototype given by a bit-level function. -/
def fabsBits_prototype (x : Float32) : Float32 :=
  Float32.ofBits (.ofBitVec (absBits x.toBits.toBitVec))

theorem absBits_eq (b : BitVec 32) :
    absBits b = (Float32.ofBits (.ofBitVec b)).abs.toBits.toBitVec := by
  rw [absBits, ← F32.toBits_ofBits_ofBitVec, F32.ofBits_and_abs]

theorem fabsBits_spec : ImplementsFloat Float.Fabs.prog "fabs" fabsBits_prototype := by
  asm_vcgen
  subst hv hx
  simp (disch := decide) only [BitVec.setWidth_setWidth_of_le, fabsBits_prototype]
  rw [F32.toBits_ofBits_comp (F32.canon_comp_of_eq (fun b => (Float32.ofBits (.ofBitVec b)).abs)
    absBits_eq) (F32.comp_canon_of_eq (fun x => x.abs.toBits.toBitVec) absBits_eq)]
  refine F32.ite_eq_canon ?_ (by decide)
  rw [below_iff, BitVec.and_assoc, BitVec.and_self]

end AsmExternTests.FloatCanon

@[asm_extern AsmExternTests.FloatCanon.fadd_spec]
def AsmExternTests.FloatCanon.fadd := AsmExternTests.FloatCanon.fadd_prototype

@[asm_extern AsmExternTests.FloatCanon.fmul_spec]
def AsmExternTests.FloatCanon.fmul64 := AsmExternTests.FloatCanon.fmul_prototype
