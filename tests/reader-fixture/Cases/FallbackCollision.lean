/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import AsmExternTests.InPlaceErrors

/-! # Attribute: the fallback symbol of an in-place routine already exported

`g` is exported as the fallback symbol of `f` before `@[asm_extern]` adds the wrapper of `f`. The
attribute refuses to add a second export of the name. -/

open Kraken.X64 Kraken.X64.Stack Kraken.Stack AsmExtern AsmExternTests.InPlaceErrors
open scoped AsmExtern.InPlace

namespace Cases.FallbackCollision

def prog : Program := ⸨prog|
f:
  cmpl $1, (%rdi)
  jne .Lfallback
.Lfallback:
  jmp asm_extern__fallback_Cases_FallbackCollision_f
  ret⸩

theorem spec :
    ImplementsInPlace prog "f" "asm_extern__fallback_Cases_FallbackCollision_f"
      [] AsmExternTests.InPlace.zeroFirst.proto := by
  always_fallback prog

/-- Another function, exported as the fallback symbol of `f`. -/
@[export asm_extern__fallback_Cases_FallbackCollision_f]
def g (r : ByteArray) : ByteArray := r

@[asm_extern spec] def f := AsmExternTests.InPlace.zeroFirst.proto

end Cases.FallbackCollision
