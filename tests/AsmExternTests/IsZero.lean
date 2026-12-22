/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

import Kraken.X64.Parser
public import AsmExtern

/-! # A `UInt32 → Bool` function: only the low bits of `edi` and `al` are meaningful -/

open Kraken.X64 Kraken.X64.Stack AsmExtern

public section

namespace AsmExternTests.IsZero

asm_extern def isZero (x : UInt32) : Bool := x == 0
  implemented_by ⸨prog|
is_zero:
  testl %edi, %edi
  sete %al
  ret⸩ at "is_zero"
  proof by asm_exec

/-- The program is admitted by the profile (checked by the kernel). -/
theorem isZero_admits : Profile.admits isZero.prog "is_zero" [] = true := by decide +kernel

end AsmExternTests.IsZero
