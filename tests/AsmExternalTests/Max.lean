/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

import Kraken.Tactics
import Kraken.X64.Sep
public import AsmExternal

/-! # Assembly from an external file: branch-free unsigned maximum of two arguments -/

open Kraken.X64 Kraken.X64.Stack AsmExternal

public section

namespace AsmExternalTests.Max

def umax_prototype (a b : UInt64) : UInt64 := if a < b then b else a

def prog : Program := include_asm "Max.S"

theorem umax_spec : Implements prog "umax" umax_prototype := by
  refine Implements.intro (stack := 0) (spec := fun R ra => ?_)
  rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? rfl]
  rintro t ⟨-, hdf, hmem⟩
  sym => kstep; tactic =>
  refine Eventually.done _ ⟨?_, ⟨?_, hdf, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩, ?_⟩
  · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
  · simp (config := { zetaDelta := true })
  · exact Owned.intro hmem (Int.toBytes_length _ _)
  · simp (config := { zetaDelta := true }) [argRegs, umax_prototype]
    generalize t.regs.rdi = a, t.regs.rsi = b
    rw [← UInt64.toBitVec_inj]
    simp only [UInt64.lt_iff_toBitVec_lt, apply_ite UInt64.toBitVec]
    -- `cmovb` tests the carry flag, i.e. whether `a - b` borrowed.
    by_cases h : a.toBitVec < b.toBitVec <;> simp only [h, ite_true, ite_false]
    · rw [ite_eq_right (by simp only [BitVec.unsigned]; bv_omega)]
    · rw [ite_eq_left (by simp only [BitVec.unsigned]; bv_omega)]

/-- The program is in the integer profile (checked by the kernel). -/
theorem umax_admits : IntProfile.admits prog "umax" = true := by decide +kernel

@[asm_extern umax_spec] def umax := umax_prototype

end AsmExternalTests.Max
