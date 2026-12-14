/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExternal
import Lean.DocString
import Lean.Compiler.ExternAttr

/-! # `asm_extern def`, the single-command form

What it adds, the profile it picks, and where its errors are reported. The examples written with
it (`Double`, `IsZero`, `Max`, `StackMem`) are called from `Main`. -/

open Kraken.X64 AsmExternal

public section

namespace AsmExternalTests.Command

/-- Adds one. -/
asm_extern def succ (x : UInt64) : UInt64 := x + 1
  implemented_by ⸨prog|
succ:
  leaq 1(%rdi), %rax
  ret⸩ at "succ"
  proof by asm_vcgen

-- The four declarations.
example : succ.prototype = fun x => x + 1 := rfl
example : succ = succ.prototype := rfl
example : Implements succ.prog "succ" succ.prototype := succ.spec
/-- info: some "asm_extern_AsmExternalTests_Command_succ" -/
#guard_msgs in
#eval show Lean.CoreM _ from return Lean.getExternNameFor (← Lean.getEnv) `c ``succ

-- The doc comment is on the definition.
/-- info: some "Adds one." -/
#guard_msgs in
#eval show Lean.CoreM _ from do Lean.findDocString? (← Lean.getEnv) ``succ

def idProg : Program := ⸨prog|
ident:
  movq %rdi, %rax
  ret⸩

-- A program given by name is used as it is: no `foo.prog` is added.
asm_extern def ident (x : UInt64) : UInt64 := x
  implemented_by idProg at "ident" (stack := 8)
  proof by asm_vcgen

example : Implements (stack := 8) idProg "ident" ident.prototype := ident.spec
/-- info: false -/
#guard_msgs in
#eval show Lean.CoreM _ from return (← Lean.getEnv).contains `AsmExternalTests.Command.ident.prog

-- A borrowed object puts the routine in the float profile.
set_option linter.unusedVariables false in
asm_extern def first (x : UInt64) (b : @& ByteArray) : UInt64 := x
  implemented_by idProg at "ident"
  proof by asm_vcgen

example : ImplementsFloat idProg "ident" first.prototype := first.spec

-- So does `(profile := float)`, for an integer signature.
asm_extern def identF (x : UInt64) : UInt64 := x
  implemented_by idProg at "ident" (profile := float)
  proof by asm_vcgen

example : ImplementsFloat idProg "ident" identF.prototype := identF.spec

/-! ## Errors -/

/-- error: asm_extern def: the profile is `int` or `float` -/
#guard_msgs in
asm_extern def bad₁ (x : UInt64) : UInt64 := x
  implemented_by idProg at "ident" (profile := wide)
  proof by asm_vcgen

/-- error: asm_extern def: the options are `stack` and `profile` -/
#guard_msgs in
asm_extern def bad₂ (x : UInt64) : UInt64 := x
  implemented_by idProg at "ident" (stackArgs := 1)
  proof by asm_vcgen

/-- error: asm_extern def: `stack` is given twice -/
#guard_msgs in
asm_extern def bad₃ (x : UInt64) : UInt64 := x
  implemented_by idProg at "ident" (stack := 8) (stack := 16)
  proof by asm_vcgen

/-- error: asm_extern def: the declaration must not be universe polymorphic -/
#guard_msgs in
asm_extern def bad₄.{u} (x : UInt64) : UInt64 := x
  implemented_by idProg at "ident"
  proof by asm_vcgen

/-- error: asm_extern def: this modifier is not supported -/
#guard_msgs in
unsafe asm_extern def bad₅ (x : UInt64) : UInt64 := x
  implemented_by idProg at "ident"
  proof by asm_vcgen

-- An unsupported type is reported by the classification, before the spec is stated.
/--
error: asm_extern: unsupported type for argument `x`
  Nat
Supported: UInt8, UInt16, UInt32, UInt64, Bool, USize, Int8, Int16, Int32, Int64, ISize, Char, enumerations, structures with one relevant field (such as `Subtype`), `Prop` arguments, type arguments `(α : Type)`, Float32 and Float (with `ImplementsFloat`), and borrowed `@& ByteArray`, `@& FloatArray`, `@& String`, `@& Array UInt8`, `@& Array UInt32`, `@& Array UInt64` and `@& Array Float` arguments (with `ImplementsFloat`).
-/
#guard_msgs in
asm_extern def bad₆ (x : Nat) : Nat := x
  implemented_by idProg at "ident"
  proof by asm_vcgen

-- A failing proof is reported in the proof, and the attribute then refuses the spec.
/--
error: asm_extern: `AsmExternalTests.Command.bad₇.spec` depends on `sorry`
---
error: unsolved goals
x : UInt64
⊢ x.toBitVec = (prototype x).toBitVec
-/
#guard_msgs in
asm_extern def bad₇ (x : UInt64) : UInt64 := x + 2
  implemented_by idProg at "ident"
  proof by asm_vcgen

-- The attribute's own checks.
/--
error: asm_extern: `AsmExternalTests.Command.bad₈` has `USize` in its signature, but this Lean reports `System.Platform.numBits = 32`; `USize` is supported only where it is 64 bits wide
-/
#guard_msgs in
set_option asm_extern.testing.assume32Bit true in
asm_extern def bad₈ (x : USize) : USize := x
  implemented_by idProg at "ident"
  proof by asm_vcgen

end AsmExternalTests.Command
