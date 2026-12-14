/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

import Kraken.X64.Parser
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

theorem inc_spec : Implements prog "inc" inc_prototype := by asm_vcgen

/-- The program is in the integer profile (checked by the kernel). -/
theorem inc_admits : IntProfile.admits prog "inc" = true := by decide +kernel

@[asm_extern inc_spec] def inc := inc_prototype

end AsmExternalTests.Inc
