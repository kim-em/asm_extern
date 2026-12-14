/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExternal

/-! # Assembly from an external file: branch-free unsigned maximum of two arguments -/

open Kraken.X64 Kraken.X64.Stack AsmExternal

public section

namespace AsmExternalTests.Max

def umax_prototype (a b : UInt64) : UInt64 := if a < b then b else a

def prog : Program := include_asm "Max.S"

theorem umax_spec : Implements prog "umax" umax_prototype := by asm_vcgen

/-- The program is in the integer profile (checked by the kernel). -/
theorem umax_admits : IntProfile.admits prog "umax" = true := by decide +kernel

@[asm_extern umax_spec] def umax := umax_prototype

end AsmExternalTests.Max
