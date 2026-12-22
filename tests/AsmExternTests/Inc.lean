/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

import Kraken.X64.Parser
public import AsmExtern

/-! # Inline assembly: increment a `UInt64` -/

open Kraken.X64 Kraken.X64.Stack AsmExtern

public section

namespace AsmExternTests.Inc

def inc.prototype (x : UInt64) : UInt64 := x + 1

def prog : Program := ⸨prog|
inc:
  movq %rdi, %rax
  addq $1, %rax
  ret⸩

theorem inc.spec : Implements prog "inc" inc.prototype := by asm_exec

/-- The program is admitted by the profile (checked by the kernel). -/
theorem inc_admits : Profile.admits prog "inc" [] = true := by decide +kernel

@[asm_extern inc.spec] def inc := inc.prototype

end AsmExternTests.Inc
