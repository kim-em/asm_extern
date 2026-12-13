/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

import Kraken.Tactics
import Kraken.X64.Sep
public import AsmExternal

open Kraken.X64 Kraken.X64.Stack AsmExternal

/-! # An `@[asm_extern]` function defined in a downstream package -/

public section

namespace Downstream

def xor_prototype (a b : UInt64) : UInt64 := a ^^^ b

def xorProg : Program := ⸨prog|
xor_entry:
  movq %rdi, %rax
  xorq %rsi, %rax
  ret⸩

theorem xor_spec : Implements xorProg "xor_entry" xor_prototype := by
  refine Implements.intro (stack := 0) (spec := fun R ra => ?_)
  rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? rfl]
  rintro t ⟨-, hdf, hmem⟩
  sym => kstep; tactic =>
  refine Eventually.done _ ⟨?_, ⟨?_, hdf, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩, ?_⟩
  · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
  · simp (config := { zetaDelta := true })
  · exact Owned.intro hmem (Int.toBytes_length _ _)
  · simp (config := { zetaDelta := true }) [argRegs, xor_prototype, ← UInt64.toBitVec_inj]
    intro x hx y hy
    rw [hx, hy]

@[asm_extern xor_spec] def myXor := xor_prototype

/-! A private attributed declaration: its certificate and manifest have private names, and exist
only in the module's `.olean.private` part, where the reader finds them. -/

private def and_prototype (a b : UInt64) : UInt64 := a &&& b

private def andProg : Program := ⸨prog|
and_entry:
  movq %rdi, %rax
  andq %rsi, %rax
  ret⸩

private theorem and_spec : Implements andProg "and_entry" and_prototype := by
  refine Implements.intro (stack := 0) (spec := fun R ra => ?_)
  rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? rfl]
  rintro t ⟨-, hdf, hmem⟩
  sym => kstep; tactic =>
  refine Eventually.done _ ⟨?_, ⟨?_, hdf, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩, ?_⟩
  · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
  · simp (config := { zetaDelta := true })
  · exact Owned.intro hmem (Int.toBytes_length _ _)
  · simp (config := { zetaDelta := true }) [argRegs, and_prototype, ← UInt64.toBitVec_inj]
    intro x hx y hy
    rw [hx, hy]

@[asm_extern and_spec] private def myAndPriv := and_prototype

/-- A public function that calls the private routine. -/
def myAnd (a b : UInt64) : UInt64 := myAndPriv a b

end Downstream
