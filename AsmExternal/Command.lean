/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExternal.Attr
public import AsmExternal.ABI.Float
public meta import AsmExternal.Classify
public meta import Lean.Elab.Command
public meta import Lean.Elab.DeclModifiers

/-!
# `asm_extern def`: the single-command form

```
asm_extern def double (x : UInt64) : UInt64 := x + x
  implemented_by ⸨prog|
double:
  leaq (%rdi,%rdi), %rax
  ret⸩ at "double"
  proof by asm_vcgen
```

elaborates to the four declarations that are otherwise written out by hand:

```
def double.prototype (x : UInt64) : UInt64 := x + x
def double.prog : Program := ⸨prog| … ⸩
theorem double.spec : Implements double.prog "double" double.prototype := by asm_vcgen
@[asm_extern double.spec] def double : type_of% @double.prototype := @double.prototype
```

The program may be any term of type `Program`, such as `include_asm "double.s"`. If it is an
identifier, it is used as it is and no `foo.prog` is added, so that lemmas stated about a named
program apply to the spec's goal.

The statement is `Implements` (the integer profile `int-v1`) or `ImplementsFloat` (the float
profile `float-v1`, `docs/floats.md`). The profile is the float one if the signature needs it (a
`Float32`, `Float` or object argument or result, or arguments passed on the stack), and the
integer one otherwise; `(profile := float)` selects the float profile for an integer signature (for
example, for a routine that spills to its stack reservation). The number of stack argument words
is the signature's. `(stack := d)` sets the stack budget, which is `0` by default.

The command only writes declarations: everything is checked by the attribute, exactly as for the
long form. Errors in the body, the program and the proof are reported where they occur; the
attribute's are reported on `asm_extern def foo`. The doc comment and attributes apply to `foo`,
and the visibility to all four declarations.
-/

open Lean Elab Command

public section

namespace AsmExternal.Command

/-- An option of `asm_extern def`: `(stack := d)`, the stack budget in bytes, or
`(profile := int)` or `(profile := float)`. -/
syntax asmExternOpt := "(" ident " := " (num <|> ident) ")"

/-- The body of `asm_extern def`: a term, ended by `implemented_by`. The keywords of the command
are not reserved (`implemented_by` is also the name of an attribute), so the body is parsed with
`implemented_by` as a forbidden token, as `for x in xs do` parses `xs`. -/
meta def asmExternBody : Parser.Parser := Parser.withForbidden "implemented_by" Parser.termParser

/-- `asm_extern def foo binders : type := body implemented_by prog at "entry" proof p` defines
`foo` as `body`, implemented by the routine at label `entry` of `prog`, with the proof `p` of the
spec (`AsmExternal.Implements` or `AsmExternal.ImplementsFloat`). It adds `foo.prototype` (the
body), `foo.prog` (unless `prog` is an identifier) and `foo.spec`, and marks `foo` with
`@[asm_extern foo.spec]`. Options, after the entry label: `(stack := d)` for the stack budget, and
`(profile := float)` for the float profile where the signature does not already need it. -/
syntax (name := asmExternDef) declModifiers "asm_extern " "def " declId optDeclSig " := " asmExternBody
  &" implemented_by " term " at " str (ppSpace asmExternOpt)* ppSpace &"proof " term : command

/-- The options: the stack budget and the profile, if given (`true` for the float profile). -/
meta def readOpts (opts : Array Syntax) : CommandElabM (Nat × Option Bool) := do
  let mut stack : Option Nat := none
  let mut profile : Option Bool := none
  for o in opts do
    match o[1].getId with
    | `stack =>
      if stack.isSome then throwErrorAt o "asm_extern def: `stack` is given twice"
      let some d := o[3].isNatLit? |
        throwErrorAt o[3] "asm_extern def: the stack budget is a numeral"
      stack := some d
    | `profile =>
      if profile.isSome then throwErrorAt o "asm_extern def: `profile` is given twice"
      match o[3].getId with
      | `int => profile := some false
      | `float => profile := some true
      | _ => throwErrorAt o[3] "asm_extern def: the profile is `int` or `float`"
    | _ => throwErrorAt o[1] "asm_extern def: the options are `stack` and `profile`"
  return (stack.getD 0, profile)

@[command_elab asmExternDef] meta def elabAsmExternDef : CommandElab := fun stx => do
  let mods := stx[0]
  let declId := stx[3]
  let sig := stx[4]
  let body := stx[6]
  let progStx := stx[8]
  let entry := stx[10]
  let opts := stx[11].getArgs
  let pf := stx[13]
  -- The command's head, `asm_extern def foo`, where the attribute's errors are reported.
  let head := mkNullNode #[stx[1], stx[2], declId]
  let clause := mkNullNode #[stx[7], progStx, stx[9], entry, stx[11]]
  unless declId[1].isNone do
    throwErrorAt declId[1] "asm_extern def: the declaration must not be universe polymorphic"
  -- `declModifiers`: doc comment, attributes, visibility, `protected`, `meta`/`noncomputable`,
  -- `unsafe`, `partial`/`nonrec`.
  for i in [4, 5, 6] do
    unless mods[i].isNone do
      throwErrorAt mods[i] "asm_extern def: this modifier is not supported"
  let (stack, profile?) ← readOpts opts
  let id := declId[0]
  let n := id.getId
  let aux (s : String) : Ident := mkIdentFrom id (n ++ Name.mkSimple s)
  -- The auxiliary declarations get the visibility and `protected`, nothing else.
  let auxMods : TSyntax ``Parser.Command.declModifiers := ⟨mkNode ``Parser.Command.declModifiers
    #[mkNullNode, mkNullNode, mods[2], mods[3], mkNullNode, mkNullNode, mkNullNode]⟩
  let protoId := aux "prototype"
  let protoDeclId : TSyntax ``Parser.Command.declId := ⟨mkNode ``Parser.Command.declId
    #[protoId, mkNullNode]⟩
  let sig : TSyntax ``Parser.Command.optDeclSig := ⟨sig⟩
  let body : Term := ⟨body⟩
  elabCommand (← `(command| $auxMods:declModifiers def $protoDeclId:declId $sig:optDeclSig :=
    $body))
  -- The prototype's type decides the profile and the number of stack argument words.
  let protoName ← liftCoreM <| realizeGlobalConstNoOverload protoId
  let protoTy := (← getConstInfo protoName).type
  let cls ← withRef head <| liftTermElabM <| Classify.classify protoTy
  let s := cls.sig
  let float := profile?.getD (s.hasSSE || s.hasObject || s.counts.1 > 6)
  -- The program: an identifier as it is, any other term as `foo.prog`.
  let progId ← if progStx.isIdent then pure (⟨progStx⟩ : Ident) else
    let progId := aux "prog"
    let progDeclId : TSyntax ``Parser.Command.declId := ⟨mkNode ``Parser.Command.declId
      #[progId, mkNullNode]⟩
    let progTy := mkCIdent ``Program
    elabCommand (← `(command| $auxMods:declModifiers def $progDeclId:declId : $progTy :=
      $(⟨progStx⟩)))
    pure progId
  let entry : StrLit := ⟨entry⟩
  let stmt ← withRef clause do
    if float then
      `(AsmExternal.ImplementsFloat $progId $entry $protoId (stack := $(quote stack))
        (stackArgs := $(quote s.stackWords)))
    else
      `(AsmExternal.Implements $progId $entry $protoId (stack := $(quote stack)))
  let specId := aux "spec"
  let specDeclId : TSyntax ``Parser.Command.declId := ⟨mkNode ``Parser.Command.declId
    #[specId, mkNullNode]⟩
  elabCommand (← `(command| $auxMods:declModifiers theorem $specDeclId:declId : $stmt :=
    $(⟨pf⟩)))
  -- The definition itself, with the user's doc comment and attributes and `asm_extern foo.spec`.
  withRef head do
    let attr ← `(Parser.Term.attrInstance| asm_extern $specId:ident)
    let user : Array (TSyntax ``Parser.Term.attrInstance) :=
      if mods[1].isNone then #[] else mods[1][0][1].getSepArgs.map (⟨·⟩)
    let attrs := user.push attr
    let attrs ← `(Parser.Term.attributes| @[$attrs,*])
    let defMods : TSyntax ``Parser.Command.declModifiers := ⟨mkNode ``Parser.Command.declModifiers
      #[mods[0], mkNullNode #[attrs], mods[2], mods[3], mkNullNode, mkNullNode, mkNullNode]⟩
    let declId : TSyntax ``Parser.Command.declId := ⟨declId⟩
    elabCommand (← `(command| $defMods:declModifiers def $declId:declId :
      type_of% @$protoId := @$protoId))

end AsmExternal.Command
