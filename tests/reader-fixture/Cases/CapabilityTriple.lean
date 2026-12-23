/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import AsmExternTests.Inc
import AsmExternTests.Caps

/-! # Capabilities outside an in-place routine, written by hand

The program has a `mulx` row, and the manifest records the capability set `[bmi2]` that it needs,
so the set is exact. The routine is not in place, so its certificate is `Certified`, which states
no capability set, and the profile admits its program with none of them (`Profile.capsSited`):
capability rows stand only in gated in-place routines. The triple is added without the attribute,
which refuses it, and the reader refuses the recorded set. -/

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
  let certType := Manifest.certifiedTypeOf α inst (reifyProgram prog) (mkStrLit "f") decl 0
  let value := mkApp2 (mkConst ``False.elim [.zero]) certType (mkConst ``cheat)
  let cert : TheoremVal := {
    name := Name.str decl "_asm_verified"
    levelParams := []
    type := certType
    value }
  addDecl (.thmDecl cert)
  -- The emitter refuses the program, so the source is written by hand.
  let src := "\tmovq\t%rdi, %rdx\n\tmulxq\t%rsi, %rax, %rcx\n\tret\n"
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
