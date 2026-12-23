/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import AsmExternTests.Inc

/-! # Proof policy: a complete, correctly typed triple written by hand

The extern registration, the certificate `f._asm_verified` (with exactly the type that the reader
rebuilds from the manifest) and the manifest `f._asm_manifest` are added without the attribute,
so its axiom audit never runs. The certificate is proved from a user axiom. The reader repeats the
audit on the certificate it selected, and rejects it. -/

open Lean Elab Command AsmExtern

namespace Cases.ForbiddenAxiom

axiom cheat : False

@[extern "asm_extern_Cases_ForbiddenAxiom_f"] def f := AsmExternTests.Inc.inc.prototype

/-- Add the certificate and the manifest of `f`, by hand. -/
elab "hand_written_triple" : command => liftTermElabM do
  let decl := `Cases.ForbiddenAxiom.f
  let prog ← unsafe Meta.evalExpr Program (mkConst ``Program) (mkConst ``AsmExternTests.Inc.prog)
  let sig : Manifest.Signature :=
    { params := #[{ ty := .uint64, borrow := false }], result := .uint64 }
  let sym := decl.mangle "asm_extern_"
  let (α, inst) := (← Classify.classify (← getConstInfo decl).type).fn
  let certType := Manifest.certifiedTypeOf α inst (reifyProgram prog) (mkStrLit "inc") decl [] 0
  let value := mkApp2 (mkConst ``False.elim [.zero]) certType (mkConst ``cheat)
  let cert : TheoremVal := {
    name := Name.str decl "_asm_verified"
    levelParams := []
    type := certType
    value }
  addDecl (.thmDecl cert)
  let some src := (Emit.emit sym decl.toString "Cases.ForbiddenAxiom" prog "inc" []).toOption
    | throwError "cannot emit"
  let m : Manifest.Manifest := {
    module := `Cases.ForbiddenAxiom, decl := decl, symbol := sym, caps := [], stack := 0,
    entry := "inc", program := prog, signature := sig, cPrototype := sig.cPrototype sym,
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

end Cases.ForbiddenAxiom
