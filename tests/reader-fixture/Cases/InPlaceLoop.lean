/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import AsmExternTests.InPlaceErrors

/-! # Attribute: a fallback wrapper whose compiled code calls the routine

`proto` is `@[macro_inline]`, so the wrapper's code is `helper`'s, and a `@[csimp]` lemma
replaces `helper` with `f`, the routine: on a shared argument the routine would jump to the
fallback, which calls the routine again. The attribute refuses the compiled wrapper. -/

open Kraken.X64 Kraken.X64.Stack Kraken.Stack AsmExtern AsmExternTests.InPlaceErrors
open scoped AsmExtern.InPlace

namespace Cases.InPlaceLoop

def prog : Program := ⸨prog|
f:
  cmpl $1, (%rdi)
  jne .Lfallback
.Lfallback:
  jmp asm_extern__fallback_Cases_InPlaceLoop_f
  ret⸩

theorem spec :
    ImplementsInPlace prog "f" "asm_extern__fallback_Cases_InPlaceLoop_f"
      [] AsmExternTests.InPlace.zeroFirst.proto := by
  always_fallback prog

def helper (r : ByteArray) : ByteArray := AsmExternTests.InPlace.zeroFirst.proto r

@[macro_inline] def proto (r : ByteArray) : ByteArray := helper r

@[noinline] def f := proto

@[csimp] theorem helper_eq_f : @helper = @f := rfl

attribute [asm_extern spec] f

end Cases.InPlaceLoop
