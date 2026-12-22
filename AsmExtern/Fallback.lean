/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Lean.Compiler.LCNF.PhaseExt
public import Lean.Compiler.ExternAttr
public import Lean.Compiler.LCNF.Basic
public import AsmExtern.Manifest

/-!
# The compiled fallback wrapper

Checks of the compiled code of the fallback wrapper `X._asm_fallback` of an in-place routine `X`,
shared by the attribute (right after it compiles the wrapper) and by the reader (in the final
environment of the module):

* `finalMatches`: the wrapper's final signature is the extern's, so that its C function has the
  ABI that the routine's jump to it assumes;
* `reachesRoutine`: the wrapper's compiled code (final in this module, `mono` when imported)
  never calls `X` or any other `asm_extern` routine,
  directly or through the declarations its code calls (the compiler's auxiliary declarations and
  everything else with compiled code). A wrapper that called the routine (for instance through a
  `@[csimp]` lemma or `@[implemented_by]` on a helper of the prototype) would jump back into the
  routine on every shared argument, which does not terminate.
-/

open Lean

public section

namespace AsmExtern.Fallback

/-- Whether `n` is registered as an external symbol with the reserved prefix `asm_extern_`: an
`asm_extern` routine. -/
def isRoutine (env : Environment) (n : Name) : Bool :=
  match getExternAttrData? env n with
  | some d => d.entries.any fun
    | .standard _ s => s.startsWith "asm_extern_"
    | _ => false
  | none => false

/-- The declarations that the compiled code of `c` calls (`const`, `fap` and `pap` values). -/
def callees (c : Compiler.LCNF.Code pu) : Array Name :=
  let visit : Compiler.LCNF.Code pu → StateM (Array Name) Unit
    | .let decl _ => match decl.value with
      | .const n .. | .fap n .. | .pap n .. => modify (·.push n)
      | _ => pure ()
    | _ => pure ()
  ((c.forM visit).run #[]).2

/-- The declarations that the compiled code of `n` calls: from its final (impure) code if it was
compiled in this module, otherwise from its `mono` code, which imported modules keep. A
declaration without code (an `@[extern]` one, or one the compiler never saw) calls nothing. -/
def calleesOf (n : Name) : CoreM (Array Name) := do
  if let some d ← Compiler.LCNF.getLocalImpureDecl? n then
    if let .code c := d.value then return callees c
    return #[]
  if let some d ← Compiler.LCNF.getMonoDecl? n then
    if let .code c := d.value then return callees c
  return #[]

/-- The first call chain, from `w`, through the compiled code of the declarations it calls
(`calleesOf`), to `decl` or to an `asm_extern` routine, if there is one: `w`, the declarations in
between, and the one reached. -/
def reachesRoutine (decl w : Name) : CoreM (Option (Array Name)) := do
  let env ← getEnv
  let mut parent : NameMap Name := {}
  let mut seen : NameSet := ({} : NameSet).insert w
  let mut queue : Array Name := #[w]
  let mut i := 0
  -- Each name enters the queue once.
  while h : i < queue.size do
    let n := queue[i]
    i := i + 1
    for c in ← calleesOf n do
      if seen.contains c then continue
      parent := parent.insert c n
      if c == decl || isRoutine env c then
        let mut path := #[c]
        let mut k := c
        while let some p := parent.find? k do
          path := path.push p
          k := p
        return some path.reverse
      seen := seen.insert c
      queue := queue.push c
  return none

/-- Whether `w` has compiled code: a final (impure) declaration in this module, or a `mono`
declaration in an imported one. -/
def hasCode (w : Name) : CoreM Bool := do
  return (← Compiler.LCNF.getLocalImpureDecl? w).isSome || (← Compiler.LCNF.getMonoDecl? w).isSome

/-- Whether the final signature `fs` is the one that the manifest's signature `sig` gives:
the parameters' impure types and borrow flags, and the result's impure type. -/
def finalMatches (sig : Manifest.Signature) (fs : Compiler.LCNF.Signature .impure) : Bool :=
  let impure (p : Manifest.Param) : Expr := mkConst p.impureName
  fs.params.size == sig.params.size &&
    (fs.params.zip sig.params).all (fun (q, p) =>
      q.type.consumeMData == impure p && q.borrow == p.borrow) &&
    fs.type == mkConst sig.resultParam.impureName

end AsmExtern.Fallback
