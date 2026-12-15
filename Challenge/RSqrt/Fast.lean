/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import AsmExtern
import Challenge.ContractReal

/-! # An inverse square root

Implement `rsqrt`, an approximation to `x ↦ 1/√x` on `Float32`, in x86-64 assembly. -/

/-- On positive normal inputs, the output is positive and finite, with relative error at most
`0.00176`. -/
def Accurate (f : Float32 → Float32) : Prop :=
  ∀ x : Float32, x.IsPositiveNormal →
    (f x).IsFinite ∧ 0 < (f x).toReal ∧ |(f x).toReal * Real.sqrt x.toReal - 1| ≤ 0.00176

/-- No square root, reciprocal square root, reciprocal or division instructions (any width,
scalar or packed); no memory accesses besides the final `ret`; no calls; at most 16
instructions in total. Anything else Kraken models is allowed. -/
def Frugal (p : Program) : Prop :=
  (Challenge.instructions p).length ≤ 16 ∧
    ∀ i ∈ Challenge.instructions p, Challenge.frugalInstr i = true

instance (p : Program) : Decidable (Frugal p) := inferInstanceAs (Decidable (_ ∧ _))

def rsqrt_prototype : Float32 → Float32 := sorry
def rsqrt_prog : Program := sorry
theorem rsqrt_spec : AsmExtern.ImplementsFloat rsqrt_prog "rsqrt" rsqrt_prototype := sorry
@[asm_extern rsqrt_spec] def rsqrt := rsqrt_prototype

theorem rsqrt_accurate : Accurate rsqrt := sorry
theorem rsqrt_frugal : Frugal rsqrt_prog := sorry
