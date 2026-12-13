/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import AsmExternalTests.Inc

/-! # Correspondence: a hand-written triple whose certificate is a definition, not a theorem -/

open Lean Elab Command AsmExternal

namespace Cases.NonTheorem

axiom cheat : False

@[extern "asm_extern_Cases_NonTheorem_f"] def f := AsmExternalTests.Inc.inc_prototype

/-- Add the certificate and the manifest of `f`, by hand. -/
elab "hand_written_triple" : command => liftTermElabM do
  let decl := `Cases.NonTheorem.f
  let prog ← unsafe Meta.evalExpr Program (mkConst ``Program) (mkConst ``AsmExternalTests.Inc.prog)
  let sig : Manifest.Signature :=
    { params := #[{ ty := .uint64, borrow := false }], result := .uint64 }
  let sym := decl.mangle "asm_extern_"
  let certType := Manifest.certifiedType sig (reifyProgram prog) "inc" decl 0
  let value := mkApp2 (mkConst ``False.elim [.zero]) certType (mkConst ``cheat)
  let cert : DefinitionVal := {
    name := Name.str decl "_asm_verified"
    levelParams := []
    type := certType
    value
    hints := .opaque
    safety := .safe }
  addDecl (.defnDecl cert)
  let some src := (Emit.emit sym decl.toString "Cases.NonTheorem" prog "inc").toOption
    | throwError "cannot emit"
  let m : Manifest.Manifest := {
    module := `Cases.NonTheorem, decl := decl, symbol := sym, stack := 0, entry := "inc",
    program := prog, signature := sig, cPrototype := sig.cPrototype sym,
    prototype := ``AsmExternalTests.Inc.inc_prototype, spec := ``cheat,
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

end Cases.NonTheorem
