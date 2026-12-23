/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import AsmExternTests.InPlaceErrors

/-! # Correspondence: an opaque helper whose external symbol is a Lean function that calls the routine

`helper` is `opaque` with the external symbol of `g` from the start; `g`, declared after the
routine `f`, calls it. When the attribute compiles the wrapper, `g` does not exist yet; the reader
resolves the symbol in the final environment. -/

open Kraken.X64 Kraken.X64.Stack Kraken.Stack AsmExtern AsmExternTests.InPlaceErrors
open scoped AsmExtern.InPlace

namespace Cases.InPlaceOpaqueExtern

/-- Opaque, with the external symbol of `g`. -/
@[extern "lp_asm__extern__reader__fixture_Cases_InPlaceOpaqueExtern_g"]
opaque helper (r : ByteArray) : ByteArray

def proto (r : ByteArray) : ByteArray := helper r

def prog : Program := ⸨prog|
f:
  cmpl $1, (%rdi)
  jne .Lfallback
.Lfallback:
  jmp asm_extern__fallback_Cases_InPlaceOpaqueExtern_f
  ret⸩

theorem spec :
    ImplementsInPlace prog "f" "asm_extern__fallback_Cases_InPlaceOpaqueExtern_f"
      [] proto := by
  always_fallback prog

@[asm_extern spec] def f := proto

def g (r : ByteArray) : ByteArray := f r

end Cases.InPlaceOpaqueExtern
