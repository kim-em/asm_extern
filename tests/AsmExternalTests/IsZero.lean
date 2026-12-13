/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

import Kraken.Tactics
import Kraken.X64.Parser
import Kraken.X64.Sep
public import AsmExternal

/-! # A `UInt32 → Bool` function: only the low bits of `edi` and `al` are meaningful -/

open Kraken.X64 Kraken.X64.Stack AsmExternal

public section

namespace AsmExternalTests.IsZero

def isZero_prototype (x : UInt32) : Bool := x == 0

def prog : Program := ⸨prog|
is_zero:
  testl %edi, %edi
  sete %al
  ret⸩

private theorem setWidth_replaceLow (r : BitVec 64) (b : BitVec 8) :
    (r.replaceLow b).setWidth 8 = b := by
  ext i hi
  simp only [BitVec.replaceLow, BitVec.getElem_setWidth, BitVec.getLsbD_setWidth]
  rw [show (r.drop 8).append b = r.drop 8 ++ b from rfl, BitVec.getLsbD_append]
  simp [hi]
  omega

theorem isZero_spec : Implements prog "is_zero" isZero_prototype := by
  refine Implements.intro (stack := 0) (spec := fun R ra => ?_)
  rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? rfl]
  rintro t ⟨-, hdf, hmem⟩
  sym => kstep; tactic =>
  refine Eventually.done _ ⟨?_, ⟨?_, hdf, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩, ?_⟩
  · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
  · simp (config := { zetaDelta := true })
  · exact Owned.intro hmem (Int.toBytes_length _ _)
  · simp (config := { zetaDelta := true }) [argRegs, isZero_prototype]
    simp only [Holds, SysVScalar.width, SysVScalar.encode, setWidth_replaceLow]
    -- `sete` stores the zero flag of `testl`, which only looks at the low 32 bits of `rdi`.
    rw [show BitVec.ofNat 32 t.regs.rdi.toNat = t.regs.rdi.toUInt32.toBitVec by
          simp [UInt64.toBitVec_toUInt32]; rfl,
        show (t.regs.rdi.toUInt32.toBitVec == 0#32) = (t.regs.rdi.toUInt32 == 0) from rfl]
    cases t.regs.rdi.toUInt32 == 0 <;> rfl

/-- The program is in the integer profile (checked by the kernel). -/
theorem isZero_admits : IntProfile.admits prog "is_zero" = true := by decide +kernel

@[asm_extern isZero_spec] def isZero := isZero_prototype

end AsmExternalTests.IsZero
