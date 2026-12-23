/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExtern
public import AsmExternTests.Max
import all AsmExternTests.Max
public import AsmExternTests.USizeRoutines
import all AsmExternTests.USizeRoutines
public import AsmExternTests.TypeArgs
import all AsmExternTests.TypeArgs

/-! # The manifest and its digests -/

open Lean Meta AsmExtern AsmExtern.Manifest AsmExtern.Classify

namespace AsmExternTests.Manifest

/-! ## SHA-256, against the FIPS 180-4 examples -/

#guard Sha256.ofString "" == "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
#guard Sha256.ofString "abc" == "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
#guard Sha256.ofString "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq" ==
  "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"
-- Lengths around the padding boundary (55, 56 and 64 bytes).
#guard Sha256.ofString (String.ofList (List.replicate 55 'a')) ==
  "9f4390f8d30c2dd92ec9f095b65e2b9ae9b0a925a5258e241c9f1e910f734318"
#guard Sha256.ofString (String.ofList (List.replicate 56 'a')) ==
  "b35439a4ac6f0948b6d6f9e3c6af0f5f590ce20f1bde7090ef7970686ec6738a"
#guard Sha256.ofString (String.ofList (List.replicate 64 'a')) ==
  "ffe054fe7ae0cb6dc65c3af9b61d5209f439851db43d0ba5997337df154668eb"

/-! ## The stored manifest of `umax` -/

/-- The manifest that `@[asm_extern]` stored for `AsmExternTests.Max.umax`. -/
def umaxManifest : MetaM Manifest.Manifest := do
  let some (.defnInfo d) := (← getEnv).find? `AsmExternTests.Max.umax._asm_manifest
    | throwError "no manifest"
  let .lit (.strVal t) := d.value | throwError "the manifest is not a string literal"
  match Manifest.parse t with
  | .ok m => return m
  | .error e => throwError e

/-- The certificate type rebuilt from the manifest `m` and the classification of its declaration's
type, as the reader rebuilds it. -/
def rebuilt (m : Manifest.Manifest) : MetaM Expr := do
  let some (.defnInfo d) := (← getEnv).find? m.decl | throwError "no declaration"
  let cls ← classify d.type
  let (α, inst) := cls.fn
  return certifiedTypeOf α inst (reifyProgram m.program) (mkStrLit m.entry) m.decl m.caps
    m.stack cls.sig.stackWords cls.sig.hasPlatformWidth cls.sig.fnLevel

run_meta do
  let m ← umaxManifest
  unless m.decl == `AsmExternTests.Max.umax && m.module == `AsmExternTests.Max &&
      m.symbol == "asm_extern_AsmExternTests_Max_umax" && m.stack == 0 && m.entry == "umax" &&
      m.prototype == `AsmExternTests.Max.umax.prototype &&
      m.spec == `AsmExternTests.Max.umax.spec &&
      m.certificate == `AsmExternTests.Max.umax._asm_verified &&
      m.cPrototype == "uint64_t asm_extern_AsmExternTests_Max_umax(uint64_t, uint64_t);" &&
      m.signature.text == "(UInt64, owned) × (UInt64, owned) → UInt64" &&
      m.inputs.map (·.path) == #["Max.S"] &&
      m.sourceSha256 == Sha256.ofString m.source do
    throwError "unexpected manifest fields"
  -- The certificate's type is the one rebuilt from the manifest, exactly.
  let some cert := (← getEnv).find? m.certificate | throwError "no certificate"
  unless cert.type == (← rebuilt m) do
    throwError "the certificate's type is not the one rebuilt from the manifest"
  -- Encoding and decoding are inverse.
  let some t := (m.render).toOption | throwError "cannot render"
  let some m' := (Manifest.parse t).toOption | throwError "cannot parse"
  unless m'.render.toOption == m.render.toOption do throwError "the manifest does not round-trip"

/-! ## The premise of a `USize` certificate

A routine with `USize` in its signature has the certificate
`System.Platform.numBits = 64 → Certified …`, whether its spec has the premise (`usizeAdd`) or
not (`usizeXor`); `umax` has none. -/

/-- The manifest that `@[asm_extern]` stored for `decl`. -/
def manifestOf (decl : Name) : MetaM Manifest.Manifest := do
  let some (.defnInfo d) := (← getEnv).find? (decl ++ `_asm_manifest) | throwError "no manifest"
  let .lit (.strVal t) := d.value | throwError "the manifest is not a string literal"
  match Manifest.parse t with
  | .ok m => return m
  | .error e => throwError e

run_meta do
  for (decl, premised) in [(`AsmExternTests.USizeRoutines.usizeXor, true),
      (`AsmExternTests.USizeRoutines.usizeAdd, true), (`AsmExternTests.Max.umax, false)] do
    let m ← manifestOf decl
    let some cert := (← getEnv).find? m.certificate | throwError "no certificate"
    unless m.signature.hasPlatformWidth == premised do throwError "{decl}: hasPlatformWidth"
    unless cert.type == (← rebuilt m) do
      throwError "{decl}: the certificate's type is not the one rebuilt from the manifest"
    unless (certifiedBody cert.type != cert.type) == premised do
      throwError "{decl}: the certificate's premise"
    unless (certifiedBody cert.type).isAppOf ``Certified do
      throwError "{decl}: the certificate does not state `Certified`"

/-! ## Type arguments

The manifest of `addAt : UInt64 → Type → UInt64 → UInt64` records the type argument with the kind
`type`, and its certificate is `Certified.{2}`, the universe of its function type. -/

run_meta do
  let some (.defnInfo d) := (← getEnv).find? `AsmExternTests.TypeArgs.addAt._asm_manifest
    | throwError "no manifest"
  let .lit (.strVal t) := d.value | throwError "the manifest is not a string literal"
  let .ok m := Manifest.parse t | throwError "cannot parse"
  unless m.signature.params.map (·.kind) == #[.scalar, .type, .scalar] do
    throwError "the kinds of `addAt`"
  unless m.signature.text == "(UInt64, owned) × (Type, owned) × (UInt64, owned) → UInt64" &&
      m.cPrototype ==
        "uint64_t asm_extern_AsmExternTests_TypeArgs_addAt(uint64_t, uint64_t);" do
    throwError "the signature of `addAt`: {m.signature.text}, {m.cPrototype}"
  let some cert := (← getEnv).find? m.certificate | throwError "no certificate"
  unless cert.type.getAppFn == .const ``Certified [2] do
    throwError "the certificate of `addAt` is not at universe 2"
  unless m.signature.fnLevel == 2 do throwError "fnLevel"

/-! ## Strict decoding -/

/-- The manifest of `umax`, with one top-level field changed by `f`. -/
def edited (f : Json → Json) : MetaM (Except String Manifest.Manifest) := do
  let some j := ((← umaxManifest).toJson).toOption | throwError "cannot render"
  return Manifest.fromJson (f j)

run_meta do
  let r ← edited (·.setObjVal! "extra" (0 : Nat))
  unless r matches .error "unknown field `extra` in the manifest" do throwError "extra field"
  let r ← edited (·.setObjVal! "version" (1 : Nat))
  unless r matches .error _ do throwError "a different version was accepted"
  -- The capability set: known names, once each, in the order of `Profile.Cap.all`. The decoder
  -- accepts any such set; the reader then requires it to be the literal's (`Profile.capsOf`).
  let r ← edited fun | .obj kvs => .obj (kvs.erase "capabilities") | j => j
  unless r matches .error "the manifest has no field `capabilities`" do throwError "no capabilities"
  let r ← edited (·.setObjVal! "capabilities" (Json.arr #["adx", "bmi2"]))
  unless r matches .error _ do throwError "capabilities out of order"
  let r ← edited (·.setObjVal! "capabilities" (Json.arr #["avx2"]))
  unless r matches .error "unknown capability `avx2`" do throwError "unknown capability"
  let r ← edited (·.setObjVal! "capabilities" (Json.arr #["bmi2", "adx"]))
  unless (r.toOption.map (·.caps)) == some [.bmi2, .adx] do throwError "both capabilities"
  unless (← umaxManifest).caps == [] do throwError "umax records a capability"
  let r ← edited (·.setObjVal! "constants" (Json.arr #[]))
  unless r matches .error "unknown field `constants` in the manifest" do throwError "constants"
  let r ← edited (·.setObjVal! "profile" "int-v1")
  unless r matches .error "unknown field `profile` in the manifest" do throwError "profile"

-- A private name is recorded component by component, so it reads back exactly.
#guard (Manifest.decName (Manifest.encName (.num `_private.M 0 ++ `foo))).toOption ==
  some (.num `_private.M 0 ++ `foo)

end AsmExternTests.Manifest
