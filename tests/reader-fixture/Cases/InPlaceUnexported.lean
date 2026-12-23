/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import AsmExternTests.InPlaceErrors
import Lean

/-! # Correspondence: an in-place routine whose fallback wrapper is not exported

The routine of `InPlaceOk`, with the export entry of its wrapper `f._asm_fallback` removed from
the attribute's state after the attribute added it: the fallback symbol would then not be defined
by the wrapper. -/

open Kraken.X64 Kraken.X64.Stack Kraken.Stack AsmExtern AsmExternTests.InPlaceErrors
open scoped AsmExtern.InPlace

namespace Cases.InPlaceUnexported

def prog : Program := ⸨prog|
f:
  cmpl $1, (%rdi)
  jne .Lfallback
.Lfallback:
  jmp asm_extern__fallback_Cases_InPlaceUnexported_f
  ret⸩

theorem spec :
    ImplementsInPlace prog "f" "asm_extern__fallback_Cases_InPlaceUnexported_f"
      [] AsmExternTests.InPlace.zeroFirst.proto := by
  always_fallback prog

@[asm_extern spec] def f := AsmExternTests.InPlace.zeroFirst.proto

open Lean in
run_cmd Lean.Elab.Command.liftCoreM do
  modifyEnv fun env => exportAttr.ext.modifyState env fun (ds, m) =>
    (ds.filter (· != ``f._asm_fallback), m.erase ``f._asm_fallback)

end Cases.InPlaceUnexported
