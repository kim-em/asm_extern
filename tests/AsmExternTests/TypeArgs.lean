/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

import Kraken.X64.Parser
public import AsmExtern

/-! # Type arguments (`docs/soundness.md` §10.1)

A type argument `(α : Type)` is erased: Lean's C backend passes nothing for it, as for a `Prop`
argument (`instSysVFnType`). The function's type is then in `Type 1`, so `SysVFn`, `Implements` and
the certificates are universe polymorphic, and the certificate of such a routine is
`Certified.{2}`. The routines here have a type argument first, between two integer arguments, in
front of a structure that mentions it, and in the command form. `Main` calls them. -/

open Kraken.X64 Kraken.X64.Stack AsmExtern

public section

namespace AsmExternTests.TypeArgs

def incProg : Program := ⸨prog|
inc:
  leaq 1(%rdi), %rax
  ret⸩

/-- A type argument first. -/
def tagged.prototype (_α : Type) (x : UInt64) : UInt64 := x + 1

theorem tagged.spec : Implements incProg "inc" tagged.prototype := by asm_exec

@[asm_extern tagged.spec] def tagged := tagged.prototype

/-- The spec is about every type. -/
example (a : ArgRegs) (s : MachineData) :
    SysVFn.Spec tagged.prototype a s ↔ ∀ α : Type, SysVFn.Spec (tagged.prototype α) a s :=
  spec_type _ _ _

def addProg : Program := ⸨prog|
add:
  leaq (%rdi,%rsi), %rax
  ret⸩

/-- A type argument between two integer arguments, which therefore stay in `rdi` and `rsi`. -/
def addAt.prototype (x : UInt64) (_β : Type) (y : UInt64) : UInt64 := x + y

theorem addAt.spec : Implements addProg "add" addAt.prototype := by asm_exec

@[asm_extern addAt.spec] def addAt := addAt.prototype

/-- A value tagged with a type that it does not store, passed as its one field. -/
structure Handle (α : Type) where
  val : UInt64

instance {α : Type} : SysVScalar (Handle α) := .ofField Handle.val

/-- A structure whose type mentions the type argument. -/
def bump.prototype (α : Type) (h : Handle α) : Handle α := ⟨h.val + 1⟩

theorem bump.spec : Implements incProg "inc" bump.prototype := by asm_exec

@[asm_extern bump.spec] def bump := bump.prototype

/-- The command form. -/
asm_extern def taggedF (_α : Type) (x : UInt64) : UInt64 := x + 1
  implemented_by incProg at "inc"
  proof by asm_exec

end AsmExternTests.TypeArgs
