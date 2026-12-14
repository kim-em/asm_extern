/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

import Kraken.X64.Parser
public import AsmExternal

/-! # Type arguments (`docs/soundness.md` §10.1)

A type argument `(α : Type)` is erased: Lean's C backend passes nothing for it, as for a `Prop`
argument (`instSysVFnType`). The function's type is then in `Type 1`, so `SysVFn`, `Implements` and
the certificates are universe polymorphic, and the certificate of such a routine is
`Certified.{2}`. The routines here have a type argument first, between two integer arguments, in
front of a structure that mentions it, and in the float profile. `Main` calls them. -/

open Kraken.X64 Kraken.X64.Stack AsmExternal

public section

namespace AsmExternalTests.TypeArgs

def incProg : Program := ⸨prog|
inc:
  leaq 1(%rdi), %rax
  ret⸩

/-- A type argument first. -/
def tagged_prototype (_α : Type) (x : UInt64) : UInt64 := x + 1

theorem tagged_spec : Implements incProg "inc" tagged_prototype := by asm_vcgen

@[asm_extern tagged_spec] def tagged := tagged_prototype

/-- The spec is about every type. -/
example (r : UInt64) :
    SysVFn.Spec tagged_prototype [r] (r + 1) ↔ ∀ α : Type, SysVFn.Spec (tagged_prototype α) [r]
      (r + 1) := spec_type _ _ _

def addProg : Program := ⸨prog|
add:
  leaq (%rdi,%rsi), %rax
  ret⸩

/-- A type argument between two integer arguments, which therefore stay in `rdi` and `rsi`. -/
def addAt_prototype (x : UInt64) (_β : Type) (y : UInt64) : UInt64 := x + y

theorem addAt_spec : Implements addProg "add" addAt_prototype := by asm_vcgen

@[asm_extern addAt_spec] def addAt := addAt_prototype

/-- A value tagged with a type that it does not store, passed as its one field. -/
structure Handle (α : Type) where
  val : UInt64

instance {α : Type} : SysVScalar (Handle α) := .ofField Handle.val

/-- A structure whose type mentions the type argument. -/
def bump_prototype (α : Type) (h : Handle α) : Handle α := ⟨h.val + 1⟩

theorem bump_spec : Implements incProg "inc" bump_prototype := by asm_vcgen

@[asm_extern bump_spec] def bump := bump_prototype

/-- The float profile, in the command form. -/
asm_extern def taggedF (_α : Type) (x : UInt64) : UInt64 := x + 1
  implemented_by incProg at "inc" (profile := float)
  proof by asm_vcgen

end AsmExternalTests.TypeArgs
