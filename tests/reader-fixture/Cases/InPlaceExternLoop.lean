/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import AsmExternTests.InPlaceErrors

/-! # Correspondence: a fallback wrapper that calls the routine through an external symbol

After the attribute, `helper`, which the prototype calls, is given the external symbol of `g`, a
Lean function that calls the routine `f`: the wrapper's C calls `g`, which calls `f`. The reader
resolves the external symbol to `g` and follows its code. -/

open Kraken.X64 Kraken.X64.Stack Kraken.Stack AsmExtern AsmExternTests.InPlaceErrors
open scoped AsmExtern.InPlace

namespace Cases.InPlaceExternLoop

def prog : Program := ⸨prog|
f:
  cmpl $1, (%rdi)
  jne .Lfallback
.Lfallback:
  jmp asm_extern__fallback_Cases_InPlaceExternLoop_f
  ret⸩

theorem spec :
    ImplementsInPlace prog "f" "asm_extern__fallback_Cases_InPlaceExternLoop_f"
      [] AsmExternTests.InPlace.zeroFirst.proto := by
  always_fallback prog

@[noinline] def helper (r : ByteArray) : ByteArray := AsmExternTests.InPlace.zeroFirst.proto r

def proto (r : ByteArray) : ByteArray := helper r

@[asm_extern spec] def f := proto

def g (r : ByteArray) : ByteArray := f r

attribute [extern "lp_asm__extern__reader__fixture_Cases_InPlaceExternLoop_g"] helper

end Cases.InPlaceExternLoop
