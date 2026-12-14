/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

import Kraken.Tactics
import Kraken.X64.Sep
import Kraken.X64.Parser
public import AsmExternal


/-! # `Float` routines in the float profile (`docs/floats.md` §3.3)

`fabs64` is `Float.abs`: it clears the sign bit in an integer register, and returns the canonical
NaN `0x7ff8000000000000` when the result is a NaN. The proof uses the bit-level facts of
`AsmExternal.ABI.FloatBits`. `tests/floats/rawnan.c` calls it from C with raw NaN patterns. -/

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.Stack AsmExternal

public section

namespace AsmExternalTests.Float64

namespace Fabs

def prog : Program := ⸨prog|
fabs64:
  movq %xmm0, %rax
  movabsq $0x7fffffffffffffff, %rcx
  andq %rcx, %rax
  movabsq $0x7ff0000000000000, %rcx
  cmpq %rcx, %rax
  jbe .Ldone
  movabsq $0x7ff8000000000000, %rax
.Ldone:
  movq %rax, %xmm0
  ret
⸩

open AsmExternal.FloatStep

theorem fabs_admits : AsmExternal.FloatProfile.admits prog "fabs64" = true := by decide +kernel

def fabs_prototype (x : Float) : Float := Float.abs x

theorem fabs_spec : ImplementsFloat prog "fabs64" fabs_prototype := by
  refine ImplementsFloat.intro (stack := 0) (spec := fun R ra => ?_)
  rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? rfl]
  rintro t ⟨-, hdf, hmem⟩
  sym => kstep; tactic =>
  split <;> (sym => kstep; tactic =>
    refine Eventually.done _ ⟨?_, ⟨?_, hdf, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩, ?_⟩
    · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
    · simp (config := { zetaDelta := true })
    · exact Owned.intro hmem (Int.toBytes_length _ _)
    · rename_i h _
      simp (config := { zetaDelta := true }) only [SysVFnF.Spec, entryArgs, xmmOf, HoldsIn, HoldsOut,
        SysVSSE.decode, SysVSSE.encode, SysVSSE.width, List.map] at h ⊢
      simp only [AvxReg.base, get512_set512_self, low_replaceLow64, Nat.shiftRight_zero,
        BitVec.ofNat_toNat] at h ⊢
      generalize t.zmms.get512 RegMm.mm0 = X at h ⊢
      simp (disch := decide) only [BitVec.setWidth_setWidth_of_le, BitVec.setWidth_eq] at h ⊢
      generalize X.setWidth 64 = b at h ⊢
      rintro _ rfl
      simp only [fabs_prototype, F64.toBits_abs, F64.toBits_ofBits, F64.canon, F64.isNaNBits]
      simp only [BitVec.unsigned, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq,
        BitVec.zero_eq] at h
      by_cases hn : 0x7ff0000000000000#64 < b &&& 0x7fffffffffffffff#64 <;>
        simp only [hn, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true]
      all_goals first
        | decide
        | (generalize b &&& 0x7fffffffffffffff#64 = a at h hn; bv_omega))

end Fabs

@[asm_extern Fabs.fabs_spec] def fabs64 := Fabs.fabs_prototype

end AsmExternalTests.Float64
