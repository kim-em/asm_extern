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

/-! # The smallest example: `double`, one `leaq` and a `ret`

`double_spec` is proved by `asm_vcgen`; `double_spec'` is the same proof written out by hand. -/

open Kraken.X64 Kraken.X64.Stack AsmExternal

public section

namespace AsmExternalTests.Double

def double_prototype (x : UInt64) : UInt64 := x + x

def prog : Program := ⸨prog|
double:
  leaq (%rdi,%rdi), %rax
  ret⸩

theorem double_spec : Implements prog "double" double_prototype := by asm_vcgen

/-- The same theorem, proved by the steps `asm_vcgen` takes, with `Implements.intro` directly. -/
theorem double_spec' : Implements prog "double" double_prototype := by
  refine Implements.intro (stack := 0) (spec := fun R ra => ?_)
  rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? rfl]
  rintro t ⟨-, hdf, hmem⟩
  sym => kstep; tactic =>
  refine Eventually.done _ ⟨?_, ⟨?_, hdf, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩, ?_⟩
  · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
  · simp (config := { zetaDelta := true })
  · exact Owned.intro hmem (Int.toBytes_length _ _)
  · simp (config := { zetaDelta := true }) [argRegs, double_prototype, ← UInt64.toBitVec_inj]
    intro x hx
    rw [hx]

/-- The program is in the integer profile (checked by the kernel). -/
theorem double_admits : IntProfile.admits prog "double" = true := by decide +kernel

@[asm_extern double_spec] def double := double_prototype

end AsmExternalTests.Double
