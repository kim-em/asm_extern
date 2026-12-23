/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import AsmExternTests.InPlaceErrors

/-! # An in-place routine whose prototype borrows its argument

The prototype `bproto` takes its argument borrowed (`@&`); `f`, declared with an owned argument,
is the in-place routine. The wrapper is defined over `f`'s binders, so its C function takes the
argument owned, as the routine passes it, and the reader's check of its final signature
passes. -/

open Kraken.X64 Kraken.X64.Stack Kraken.Stack AsmExtern AsmExternTests.InPlaceErrors
open scoped AsmExtern.InPlace

namespace Cases.InPlaceBorrowedProto

def prog : Program := ⸨prog|
f:
  cmpl $1, (%rdi)
  jne .Lfallback
.Lfallback:
  jmp asm_extern__fallback_Cases_InPlaceBorrowedProto_f
  ret⸩

theorem spec :
    ImplementsInPlace prog "f" "asm_extern__fallback_Cases_InPlaceBorrowedProto_f"
      [] AsmExternTests.InPlace.zeroFirst.proto := by
  always_fallback prog

def bproto (r : @& ByteArray) : ByteArray := AsmExternTests.InPlace.zeroFirst.proto r

@[asm_extern spec] def f : ByteArray → ByteArray := bproto

end Cases.InPlaceBorrowedProto
