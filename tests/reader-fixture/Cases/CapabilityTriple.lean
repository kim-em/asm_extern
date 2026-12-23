/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import AsmExternTests.Inc
import AsmExternTests.Caps

/-! # Capabilities: a consistent triple with a capability, written by hand

The program has a `mulx` row, and the manifest and the certificate's type both record the
capability set `[bmi2]` that it needs, so the set is exact and the type is the one the reader
rebuilds. The triple is added without the attribute, which refuses every capability row. Nothing
keeps such a routine off CPUs without BMI2 yet, so the reader refuses the recorded set too. -/

open Lean Elab Command AsmExtern

namespace Cases.CapabilityTriple

axiom cheat : False

@[extern "asm_extern_Cases_CapabilityTriple_f"] def f := AsmExternTests.Inc.inc.prototype

/-- Add the certificate and the manifest of `f`, by hand. -/
elab "hand_written_triple" : command => liftTermElabM do
  let decl := `Cases.CapabilityTriple.f
  let prog ← unsafe Meta.evalExpr Program (mkConst ``Program)
    (mkConst ``AsmExternTests.Caps.mulxOnly)
  let caps : Profile.Caps := [.bmi2]
  let sig : Manifest.Signature :=
    { params := #[{ ty := .uint64, borrow := false }], result := .uint64 }
  let sym := decl.mangle "asm_extern_"
  let (α, inst) := (← Classify.classify (← getConstInfo decl).type).fn
  let certType := Manifest.certifiedTypeOf α inst (reifyProgram prog) (mkStrLit "f") decl caps 0
  let value := mkApp2 (mkConst ``False.elim [.zero]) certType (mkConst ``cheat)
  let cert : TheoremVal := {
    name := Name.str decl "_asm_verified"
    levelParams := []
    type := certType
    value }
  addDecl (.thmDecl cert)
  let some src := (Emit.emit sym decl.toString "Cases.CapabilityTriple" prog "f" caps).toOption
    | throwError "cannot emit"
  let m : Manifest.Manifest := {
    module := `Cases.CapabilityTriple, decl := decl, symbol := sym, caps := caps, stack := 0,
    entry := "f", program := prog, signature := sig, cPrototype := sig.cPrototype sym,
    prototype := ``AsmExternTests.Inc.inc.prototype, spec := ``cheat,
    certificate := Name.str decl "_asm_verified", inputs := #[], source := src,
    sourceSha256 := Sha256.ofString src }
  let some text := m.render.toOption | throwError "cannot render"
  let manifest : DefinitionVal := {
    name := Name.str decl "_asm_manifest"
    levelParams := []
    type := mkConst ``String
    value := mkStrLit text
    hints := .opaque
    safety := .safe }
  addDecl (.defnDecl manifest)

hand_written_triple

end Cases.CapabilityTriple
