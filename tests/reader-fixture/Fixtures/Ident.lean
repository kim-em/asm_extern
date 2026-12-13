/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExternal
import Kraken.Tactics
import Kraken.X64.Sep

/-! # The identity function, and a proof that works for every program computing it by moving
`rdi` to `rax` through general-purpose registers (used by the `include_asm` fixtures 9a and 9b,
whose `.s` file is edited between builds). -/

open Kraken.X64 Kraken.X64.Stack AsmExternal

public section

namespace Fixtures

@[expose] def ident_prototype (x : UInt64) : UInt64 := x

/-- Proves `Implements p "f" ident_prototype` for a program whose entry `f` copies `rdi` to `rax`
through registers other than `rsp` and the callee-saved ones, and returns. -/
macro "ident_proof" : tactic => `(tactic| (
  refine Implements.intro (stack := 0) (spec := fun R ra => ?_)
  rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? rfl]
  rintro t ⟨-, hdf, hmem⟩
  sym => kstep; tactic =>
  refine Eventually.done _ ⟨?_, ⟨?_, hdf, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩, ?_⟩
  · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
  · simp (config := { zetaDelta := true })
  · exact Owned.intro hmem (Int.toBytes_length _ _)
  · simp (config := { zetaDelta := true }) [argRegs, ident_prototype]))

end Fixtures
