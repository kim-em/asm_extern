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

/-! # Inline assembly: increment a `UInt64` -/

open Kraken.X64 Kraken.X64.Stack AsmExternal

public section

namespace AsmExternalTests.Inc

def inc_prototype (x : UInt64) : UInt64 := x + 1

def prog : Program := ⸨prog|
inc:
  movq %rdi, %rax
  addq $1, %rax
  ret⸩

theorem inc_spec : Implements prog "inc" inc_prototype := by
  refine Implements.intro (stack := 0) (spec := fun R ra => ?_)
  rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? rfl]
  rintro t ⟨-, hdf, hmem⟩
  sym => kstep; tactic =>
  refine Eventually.done _ ⟨?_, ⟨?_, hdf, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩, ?_⟩
  · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
  · simp (config := { zetaDelta := true })
  · exact Owned.intro hmem (Int.toBytes_length _ _)
  · simp (config := { zetaDelta := true }) [argRegs, inc_prototype, BitVec.add_comm,
      ← UInt64.toBitVec_inj]

/-- The program is in the integer profile (checked by the kernel). -/
theorem inc_admits : IntProfile.admits prog "inc" = true := by decide +kernel

@[asm_extern inc_spec] def inc := inc_prototype

end AsmExternalTests.Inc
