/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import AsmExternTests.InPlaceErrors

/-! # An in-place routine and its fallback wrapper

The routine always leaves for the fallback (`AsmExternTests.InPlaceErrors.tk.prog`, with the
fallback symbol of `f`). The reader admits the export of the generated wrapper `f._asm_fallback`
under the reserved prefix, and records it. -/

open Kraken.X64 Kraken.X64.Stack Kraken.Stack AsmExtern AsmExternTests.InPlaceErrors
open scoped AsmExtern.InPlace

namespace Cases.InPlaceOk

def prog : Program := ⸨prog|
f:
  cmpl $1, (%rdi)
  jne .Lfallback
.Lfallback:
  jmp asm_extern__fallback_Cases_InPlaceOk_f
  ret⸩

theorem spec :
    ImplementsInPlace prog "f" "asm_extern__fallback_Cases_InPlaceOk_f"
      [] AsmExternTests.InPlace.zeroFirst.proto := by
  always_fallback prog

@[asm_extern spec] def f := AsmExternTests.InPlace.zeroFirst.proto

end Cases.InPlaceOk
