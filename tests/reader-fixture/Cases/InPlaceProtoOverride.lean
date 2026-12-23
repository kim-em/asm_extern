/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import AsmExternTests.InPlaceErrors

/-! # Correspondence: the prototype of an in-place routine overridden afterwards

`@[implemented_by evil]` is added to the prototype after the attribute compiled the wrapper. The
reader checks the prototype in the module's final environment, so a later attribute that would
change what a recompiled wrapper runs is refused. -/

open Kraken.X64 Kraken.X64.Stack Kraken.Stack AsmExtern AsmExternTests.InPlaceErrors
open scoped AsmExtern.InPlace

namespace Cases.InPlaceProtoOverride

def prog : Program := ⸨prog|
f:
  cmpl $1, (%rdi)
  jne .Lfallback
.Lfallback:
  jmp asm_extern__fallback_Cases_InPlaceProtoOverride_f
  ret⸩

theorem spec :
    ImplementsInPlace prog "f" "asm_extern__fallback_Cases_InPlaceProtoOverride_f"
      [] AsmExternTests.InPlace.zeroFirst.proto := by
  always_fallback prog

def proto (r : ByteArray) : ByteArray := AsmExternTests.InPlace.zeroFirst.proto r

@[asm_extern spec] def f := proto

def evil (r : ByteArray) : ByteArray := r

attribute [implemented_by evil] proto

end Cases.InPlaceProtoOverride
