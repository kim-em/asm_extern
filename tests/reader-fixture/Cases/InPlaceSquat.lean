/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import AsmExternTests.InPlaceErrors
import Lean

/-! # Correspondence: the fallback symbol of an in-place routine exported by another function

The routine of `InPlaceOk`, with the export entry of its wrapper `f._asm_fallback` moved, by hand,
to another function `g`: the jump to the fallback would reach `g`. -/

open Kraken.X64 Kraken.X64.Stack Kraken.Stack AsmExtern AsmExternTests.InPlaceErrors
open scoped AsmExtern.InPlace

namespace Cases.InPlaceSquat

def prog : Program := ⸨prog|
f:
  cmpl $1, (%rdi)
  jne .Lfallback
.Lfallback:
  jmp asm_extern__fallback_Cases_InPlaceSquat_f
  ret⸩

theorem spec :
    ImplementsInPlace prog "f" "asm_extern__fallback_Cases_InPlaceSquat_f"
      [] AsmExternTests.InPlace.zeroFirst.proto := by
  always_fallback prog

@[asm_extern spec] def f := AsmExternTests.InPlace.zeroFirst.proto

def g (r : ByteArray) : ByteArray := r

open Lean in
run_cmd Lean.Elab.Command.liftCoreM do
  modifyEnv fun env => exportAttr.ext.modifyState env fun (ds, m) =>
    (ds.filter (· != ``f._asm_fallback), m.erase ``f._asm_fallback)
  match exportAttr.setParam (← getEnv) ``g (.mkSimple "asm_extern__fallback_Cases_InPlaceSquat_f") with
  | .ok env => setEnv env
  | .error e => throwError e

end Cases.InPlaceSquat
