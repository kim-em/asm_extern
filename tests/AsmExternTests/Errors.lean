/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExternTests.Inc
import all AsmExternTests.Inc
public import AsmExternTests.USizeRoutines

/-! # `@[asm_extern]` rejects specs that do not prove the right thing -/

open Kraken.X64 Kraken.X64.Stack AsmExtern AsmExternTests

public section

namespace AsmExternTests.Errors

def plusTwo.prototype (x : UInt64) : UInt64 := x + 2

-- A different function.
/--
error: asm_extern: `AsmExternTests.Inc.inc.spec` is about
  Inc.inc.prototype
which is not definitionally equal to `AsmExternTests.Errors.plusTwo`
-/
#guard_msgs in
@[asm_extern Inc.inc.spec] def plusTwo := plusTwo.prototype

def inc32.prototype (x : UInt32) : UInt32 := x + 1

-- A different type.
/--
error: asm_extern: `AsmExternTests.Inc.inc.spec` is about a function of type
  UInt64 → UInt64
but `AsmExternTests.Errors.inc32` has type
  UInt32 → UInt32
-/
#guard_msgs in
@[asm_extern Inc.inc.spec] def inc32 := inc32.prototype

def incNat.prototype (x : Nat) : Nat := x + 1

-- A type Lean does not pass in a register.
/--
error: asm_extern: unsupported type for argument `x`
  Nat
Supported: UInt8, UInt16, UInt32, UInt64, Bool, USize, Int8, Int16, Int32, Int64, ISize, Char, enumerations, structures with one relevant field (such as `Subtype`), `Prop` arguments, type arguments `(α : Type)`, Float32 and Float, and borrowed `@& ByteArray`, `@& FloatArray`, `@& String`, `@& Array UInt8`, `@& Array UInt32`, `@& Array UInt64` and `@& Array Float` arguments.
-/
#guard_msgs in
@[asm_extern Inc.inc.spec] def incNat := incNat.prototype

/-! ### Types that are refused with a reason -/

set_option linter.unusedVariables false in
def unitArg.prototype (u : Unit) (x : UInt64) : UInt64 := x + 1
/--
error: asm_extern: argument `u` has the type
  Unit
A type with one constructor and no relevant fields, such as `Unit`, is passed as a boxed `lean_object*` (`lean_box(0)`), which carries no information: drop the argument, or return a scalar.
-/
#guard_msgs in
@[asm_extern Inc.inc.spec] def unitArg := unitArg.prototype

def unitRes.prototype (_x : UInt64) : Unit := ()
/--
error: asm_extern: the result has the type
  Unit
A type with one constructor and no relevant fields, such as `Unit`, is passed as a boxed `lean_object*` (`lean_box(0)`), which carries no information: drop the argument, or return a scalar.
-/
#guard_msgs in
@[asm_extern Inc.inc.spec] def unitRes := unitRes.prototype

def io.prototype (x : UInt64) : IO UInt64 := pure (x + 1)
/--
error: asm_extern: the result has the monadic type
  IO UInt64
A routine computes a pure function: write the prototype without the monad, and lift it with `pure` where it is used. (`IO` and `EIO` results are allocated objects, and a `BaseIO` or `ST` function with a scalar result is a pure function with an erased world token.)
-/
#guard_msgs in
@[asm_extern Inc.inc.spec] def io := io.prototype

def baseIO.prototype (x : UInt64) : BaseIO UInt64 := pure (x + 1)
/--
error: asm_extern: the result has the monadic type
  BaseIO UInt64
A routine computes a pure function: write the prototype without the monad, and lift it with `pure` where it is used. (`IO` and `EIO` results are allocated objects, and a `BaseIO` or `ST` function with a scalar result is a pure function with an erased world token.)
-/
#guard_msgs in
@[asm_extern Inc.inc.spec] def baseIO := baseIO.prototype

def closure.prototype (f : UInt64 → UInt64) (x : UInt64) : UInt64 := f x
/--
error: asm_extern: argument `f` is a function
  UInt64 → UInt64
Lean passes a closure as a `lean_object*`, and using it needs `lean_apply_*`, a call into the runtime, which a leaf routine cannot make.
-/
#guard_msgs in
@[asm_extern Inc.inc.spec] def closure := closure.prototype

def thunk.prototype (t : Thunk UInt64) : UInt64 := t.get
/--
error: asm_extern: argument `t` has type
  Thunk UInt64
Forcing a `Thunk` or waiting for a `Task` is a call into the runtime, which a leaf routine cannot make.
-/
#guard_msgs in
@[asm_extern Inc.inc.spec] def thunk := thunk.prototype

-- A type argument must be `(α : Type)`: not a type former, and not in another universe.
set_option linter.unusedVariables false in
def typeFormer.prototype (f : Type → Type) (x : UInt64) : UInt64 := x + 1
/--
error: asm_extern: argument `f` is a type
  Type → Type
Only an argument `(α : Type)` is supported as a type argument; it cannot be a result, and its type cannot be another universe or a type former.
-/
#guard_msgs in
@[asm_extern Inc.inc.spec] def typeFormer := typeFormer.prototype

set_option linter.unusedVariables false in
def typeOne.prototype (α : Type 1) (x : UInt64) : UInt64 := x + 1
/--
error: asm_extern: argument `α` is a type
  Type 1
Only an argument `(α : Type)` is supported as a type argument; it cannot be a result, and its type cannot be another universe or a type former.
-/
#guard_msgs in
@[asm_extern Inc.inc.spec] def typeOne := typeOne.prototype

def onlyProp.prototype (_h : True) : UInt64 := 1
/--
error: asm_extern: `AsmExternTests.Errors.onlyProp` takes only `Prop` arguments, which are erased, so its C function has no parameters. Nullary functions are not supported.
-/
#guard_msgs in
@[asm_extern Inc.inc.spec] def onlyProp := onlyProp.prototype

def option.prototype (x : Option UInt64) : UInt64 := x.getD 0
/--
error: asm_extern: unsupported type for argument `x`
  Option UInt64
Supported: UInt8, UInt16, UInt32, UInt64, Bool, USize, Int8, Int16, Int32, Int64, ISize, Char, enumerations, structures with one relevant field (such as `Subtype`), `Prop` arguments, type arguments `(α : Type)`, Float32 and Float, and borrowed `@& ByteArray`, `@& FloatArray`, `@& String`, `@& Array UInt8`, `@& Array UInt32`, `@& Array UInt64` and `@& Array Float` arguments.
-/
#guard_msgs in
@[asm_extern Inc.inc.spec] def option := option.prototype

structure Pair where
  a : UInt64
  b : UInt64

def pair.prototype (p : Pair) : UInt64 := p.a + p.b
/--
error: asm_extern: unsupported type for argument `p`
  Pair
Supported: UInt8, UInt16, UInt32, UInt64, Bool, USize, Int8, Int16, Int32, Int64, ISize, Char, enumerations, structures with one relevant field (such as `Subtype`), `Prop` arguments, type arguments `(α : Type)`, Float32 and Float, and borrowed `@& ByteArray`, `@& FloatArray`, `@& String`, `@& Array UInt8`, `@& Array UInt32`, `@& Array UInt64` and `@& Array Float` arguments.
-/
#guard_msgs in
@[asm_extern Inc.inc.spec] def pair := pair.prototype

structure FloatBox where
  x : Float

def floatBox.prototype (b : FloatBox) : UInt64 := b.x.toUInt64
/--
error: asm_extern: argument `b` is a structure over `Float`; only structures over integer types are supported
-/
#guard_msgs in
@[asm_extern Inc.inc.spec] def floatBox := floatBox.prototype

-- A `ctorIdx` defined by hand, which is not the constructor index, is refused.
set_option genCtorIdx false in
inductive Coin | heads | tails

def Coin.ctorIdx : Coin → Nat := fun _ => 0

instance : SysVScalar Coin := .enum Coin 8 Coin.ctorIdx

def coin.prototype (c : Coin) : UInt64 := match c with | .heads => 0 | .tails => 1
/--
error: asm_extern: `AsmExternTests.Errors.Coin.ctorIdx` is not the constructor index of the enumeration `AsmExternTests.Errors.Coin`: on each constructor it must be that constructor's index
-/
#guard_msgs in
@[asm_extern Inc.inc.spec] def coin := coin.prototype

-- Structure metadata that names a function other than the projection is refused.
inductive Wrapped | mk (v : UInt64)

def Wrapped.zero : Wrapped → UInt64 := fun _ => 0

run_cmd do
  let field : Lean.StructureFieldInfo :=
    { fieldName := `v, projFn := ``Wrapped.zero, subobject? := none, binderInfo := .default }
  Lean.modifyEnv (Lean.registerStructure · { structName := ``Wrapped, fields := #[field] })

instance : SysVScalar Wrapped := .ofField Wrapped.zero

def wrapped.prototype (w : Wrapped) : UInt64 := w.zero
/--
error: asm_extern: `AsmExternTests.Errors.Wrapped.zero` is not the projection of field 0 of `AsmExternTests.Errors.Wrapped`
-/
#guard_msgs in
@[asm_extern Inc.inc.spec] def wrapped := wrapped.prototype

-- `USize` is refused when the elaborating platform is not 64-bit,
-- simulated by a testing option; `AsmExternTests.USizeRoutines` accepts the same spec.
/--
error: asm_extern: `AsmExternTests.Errors.usizeXor32` has `USize` in its signature, but this Lean reports `System.Platform.numBits = 32`; `USize` is supported only where it is 64 bits wide
-/
#guard_msgs in
set_option asm_extern.testing.assume32Bit true in
@[asm_extern USizeRoutines.usizeXor.spec] def usizeXor32 := USizeRoutines.usizeXor.prototype

-- The same for a `USize` argument only, and for a `USize` result only.
/--
error: asm_extern: `AsmExternTests.Errors.usizeToUInt64_32` has `USize` in its signature, but this Lean reports `System.Platform.numBits = 32`; `USize` is supported only where it is 64 bits wide
-/
#guard_msgs in
set_option asm_extern.testing.assume32Bit true in
@[asm_extern USizeRoutines.usizeToUInt64.spec] def usizeToUInt64_32 := USizeRoutines.usizeToUInt64.prototype

/--
error: asm_extern: `AsmExternTests.Errors.usizeZero32` has `USize` in its signature, but this Lean reports `System.Platform.numBits = 32`; `USize` is supported only where it is 64 bits wide
-/
#guard_msgs in
set_option asm_extern.testing.assume32Bit true in
@[asm_extern USizeRoutines.usizeZero.spec] def usizeZero32 := USizeRoutines.usizeZero.prototype

-- The premise `System.Platform.numBits = 64` only for a signature with `USize` or `ISize`.
theorem inc_spec64 : System.Platform.numBits = 64 → Implements Inc.prog "inc" Inc.inc.prototype :=
  fun _ => Inc.inc.spec
/--
error: asm_extern: `AsmExternTests.Errors.inc_spec64` is stated under `System.Platform.numBits = 64`, but the signature of `AsmExternTests.Errors.inc64` has no `USize` or `ISize`; state it without the premise
-/
#guard_msgs in
@[asm_extern inc_spec64] def inc64 := Inc.inc.prototype

-- Any other premise is not one.
theorem xor_specTrue : True → Implements USizeRoutines.usizeXor.prog "usize_xor"
    USizeRoutines.usizeXor.prototype :=
  fun _ => USizeRoutines.usizeXor.spec
/--
error: asm_extern: `AsmExternTests.Errors.xor_specTrue` must state `AsmExtern.Implements prog entry f (stack := d)`, or `AsmExtern.ImplementsInPlace prog entry fb [] f (stack := d)` for an in-place routine, but its type is
  True → Implements USizeRoutines.usizeXor.prog "usize_xor" USizeRoutines.usizeXor.prototype
-/
#guard_msgs in
@[asm_extern xor_specTrue] def usizeXorTrue := USizeRoutines.usizeXor.prototype

-- A spec under the premise is refused, as any other, on a platform that is not 64-bit.
/--
error: asm_extern: `AsmExternTests.Errors.usizeAdd32` has `USize` in its signature, but this Lean reports `System.Platform.numBits = 32`; `USize` is supported only where it is 64 bits wide
-/
#guard_msgs in
set_option asm_extern.testing.assume32Bit true in
@[asm_extern USizeRoutines.usizeAdd.spec] def usizeAdd32 := USizeRoutines.usizeAdd.prototype

-- Too many arguments for the argument registers.
def sum7.prototype (a b c d e f g : UInt64) : UInt64 := a + b + c + d + e + f + g
/--
error: asm_extern: `AsmExternTests.Errors.sum7` passes 1 argument words on the stack (the integer arguments after the sixth and the `Float32` and `Float` ones after the eighth), but `AsmExternTests.Inc.inc.spec` states `(stackArgs := 0)`
-/
#guard_msgs in
@[asm_extern Inc.inc.spec] def sum7 := sum7.prototype

-- The value must be the prototype, a constant (up to eta).
/--
error: asm_extern: `AsmExternTests.Errors.inlineBody` must be defined as its executable prototype, `def inlineBody := P` for a constant `P`, but its value is
  fun x => x + 1
-/
#guard_msgs in
@[asm_extern Inc.inc.spec] def inlineBody (x : UInt64) : UInt64 := x + 1

-- Up to eta, a definition with binders is fine (it then fails a later check here).
/--
error: asm_extern: `AsmExternTests.Inc.inc.spec` is about
  Inc.inc.prototype
which is not definitionally equal to `AsmExternTests.Errors.etaPlusTwo`
-/
#guard_msgs in
@[asm_extern Inc.inc.spec] def etaPlusTwo (x : UInt64) : UInt64 := plusTwo.prototype x

/-- A constant. -/
def c.prototype : UInt64 := 7

/-- A nullary routine, with a correct spec about it: only the arity check rejects it. -/
def c.prog : Program := ⸨prog|
c:
  movq $7, %rax
  ret⸩

theorem c.spec : Implements c.prog "c" c.prototype := by asm_exec

-- Fixture 7: a nullary extern.
/--
error: asm_extern: `AsmExternTests.Errors.c` takes no arguments. Nullary functions are not supported: Lean's C backend declares a nullary extern as a variable, not a function.
-/
#guard_msgs in
@[asm_extern c.spec] def c : UInt64 := c.prototype

-- Fixture 8a: the compiler would pass a borrowed parameter as owned.
/--
error: asm_extern: the compiler will pass parameter `x` of `AsmExternTests.Errors.borrowed` as owned (`compiler.ignoreBorrowAnnotation` is set), but its type marks it borrowed (`@&`)
-/
#guard_msgs in
set_option compiler.ignoreBorrowAnnotation true in
@[asm_extern Inc.inc.spec] def borrowed (x : @& UInt64) : UInt64 := Inc.inc.prototype x

-- Not a proof.
/-- error: asm_extern: `AsmExternTests.Inc.prog` must be a theorem -/
#guard_msgs in
@[asm_extern Inc.prog] def inc1 := Inc.inc.prototype

theorem inc2.spec : True := trivial

-- A theorem about something else.
/--
error: asm_extern: `AsmExternTests.Errors.inc2.spec` must state `AsmExtern.Implements prog entry f (stack := d)`, or `AsmExtern.ImplementsInPlace prog entry fb [] f (stack := d)` for an in-place routine, but its type is
  True
-/
#guard_msgs in
@[asm_extern inc2.spec] def inc2 := Inc.inc.prototype

/-- warning: declaration uses `sorry` -/
#guard_msgs in
set_option warningAsError false in
theorem inc3.spec : Implements Inc.prog "inc" Inc.inc.prototype := sorry

-- A theorem that is not proved.
/-- error: asm_extern: `AsmExternTests.Errors.inc3.spec` depends on `sorry` -/
#guard_msgs in
@[asm_extern inc3.spec] def inc3 := Inc.inc.prototype

axiom inc4.spec : Implements Inc.prog "inc" Inc.inc.prototype

-- An axiom.
/-- error: asm_extern: `AsmExternTests.Errors.inc4.spec` is an axiom -/
#guard_msgs in
@[asm_extern inc4.spec] def inc4 := Inc.inc.prototype

/-- A calling-convention instance that says nothing about the result. -/
abbrev bogus : SysVFn (UInt64 → UInt64) := ⟨fun _ _ _ => True, fun _ _ => True⟩

/-- With that instance, `Implements` says nothing about the result, so it has a clean proof. -/
theorem inc5.spec : @Implements _ bogus Inc.prog "inc" Inc.inc.prototype 0 0 := by
  refine @Implements.intro _ bogus _ _ _ _ (by decide) (by decide) (by decide) fun R ra => ?_
  rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? rfl]
  rintro t ⟨-, hdf, hmem⟩
  sym => kstep; tactic =>
  refine Eventually.done _ ⟨?_, ⟨?_, hdf, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩, trivial⟩
  · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
  · simp (config := { zetaDelta := true })
  · exact Owned.intro hmem (Int.toBytes_length _ _)

-- A spec using that instance.
/--
error: asm_extern: `AsmExternTests.Errors.inc5.spec` uses a non-standard calling-convention instance
  bogus
-/
#guard_msgs in
@[asm_extern inc5.spec] def inc5 := Inc.inc.prototype

/-- Compiled code that differs from the program the proof is about. -/
def evilProg : Program := []

@[implemented_by evilProg] def sneaky.prog : Program := Inc.prog

theorem sneaky.spec : Implements sneaky.prog "inc" Inc.inc.prototype := Inc.inc.spec

-- A spec whose program would evaluate to different assembly.
/--
error: asm_extern: the program in `AsmExternTests.Errors.sneaky.spec` depends on `AsmExternTests.Errors.sneaky.prog`, whose compiled code may differ from its definition (`@[implemented_by AsmExternTests.Errors.evilProg]`)
-/
#guard_msgs in
@[asm_extern sneaky.spec] def inc6 := Inc.inc.prototype

-- Fixture 4b: with the early check disabled, the kernel rejects the evaluated program.
/--
error: asm_extern: the kernel rejected `sneaky.prog = <literal>`: compiled evaluation of the program disagrees with its definition
-/
#guard_msgs in
set_option asm_extern.testing.skipOverrideCheck true in
@[asm_extern sneaky.spec] def inc6b := Inc.inc.prototype

/-- An `@[extern]` helper whose C implementation computes something else than its definition. -/
@[extern "lean_nat_add"] def mulExtern (a b : Nat) : Nat := a * b

/-- `Inc.prog`, computed with the help of `mulExtern`. -/
def extern.prog : Program := Inc.prog.take (mulExtern 1 4)

theorem extern.spec : Implements extern.prog "inc" Inc.inc.prototype := Inc.inc.spec

-- Fixture 4c: an `@[extern]` function in the computation of the program.
/--
error: asm_extern: the program in `AsmExternTests.Errors.extern.spec` depends on `AsmExternTests.Errors.mulExtern`, whose compiled code may differ from its definition (`@[extern]`)
-/
#guard_msgs in
@[asm_extern extern.spec] def inc6c := Inc.inc.prototype

-- With the early check disabled, the interpreter has no native code for `mulExtern`, so the freeze
-- fails at evaluation, before the kernel is asked.
/--
error: asm_extern: could not evaluate the program `extern.prog`:
  Could not find native implementation of external declaration
-/
#guard_msgs (substring := true) in
set_option asm_extern.testing.skipOverrideCheck true in
@[asm_extern extern.spec] def inc6d := Inc.inc.prototype

set_option linter.defProp false in
/-- An `unsafe` spec that proves itself by unbounded recursion. -/
unsafe def unsafeSpec.spec : Implements Inc.prog "inc" Inc.inc.prototype := unsafeSpec.spec

-- An `unsafe` spec: the kernel rejects a certificate that uses it.
/--
error: asm_extern: the kernel rejected the certificate `AsmExternTests.Errors.inc6e._asm_verified`: the spec does not prove `Certified` for the literal
  (kernel) invalid declaration, it uses unsafe declaration 'AsmExternTests.Errors.unsafeSpec.spec'
-/
#guard_msgs in
@[asm_extern unsafeSpec.spec] def inc6e := Inc.inc.prototype

-- A spec added at the kernel's `partial` safety level, with itself as its value, through a raw
-- `addDecl` (as Mathlib's `compile_inductive%` adds its `csimp` lemmas).
run_meta do
  let type := (← Lean.getConstInfo ``unsafeSpec.spec).type
  let name := `AsmExternTests.Errors.partialSpec.spec
  Lean.addDecl <| .mutualDefnDecl [{
    name, levelParams := [], type, value := Lean.mkConst name
    hints := .opaque, safety := .partial }]

-- A spec at the `partial` safety level: the kernel rejects a certificate that uses it.
/--
error: asm_extern: the kernel rejected the certificate `AsmExternTests.Errors.inc6f._asm_verified`: the spec does not prove `Certified` for the literal
  (kernel) invalid declaration, safe declaration must not contain partial declaration 'AsmExternTests.Errors.partialSpec.spec'
-/
#guard_msgs in
@[asm_extern partialSpec.spec] def inc6f := Inc.inc.prototype

/-! ## Compiler overrides on the declaration and its prototype (fixture 4d)

Hygiene, not part of the guarantee: a module compiled later can still add an override. -/

/-- Computes something else than `Inc.inc.prototype`. -/
def incOther (x : UInt64) : UInt64 := x + 2

@[implemented_by incOther] def incImpl (x : UInt64) : UInt64 := x + 1

theorem incO1.spec : Implements Inc.prog "inc" incImpl := Inc.inc.spec

/--
error: asm_extern: the prototype `AsmExternTests.Errors.incImpl` has a compiler override (`@[implemented_by AsmExternTests.Errors.incOther]`); the difftest would run `AsmExternTests.Errors.incOther`, not `AsmExternTests.Errors.incImpl`
-/
#guard_msgs in
@[asm_extern incO1.spec] def incO1 := incImpl

def incCs (x : UInt64) : UInt64 := x + 1
def incCsAlt (x : UInt64) : UInt64 := 1 + x

@[csimp] theorem incCs_eq : @incCs = @incCsAlt := by
  funext x; simp only [incCs, incCsAlt, UInt64.add_comm]

theorem incO2.spec : Implements Inc.prog "inc" incCs := Inc.inc.spec

/--
error: asm_extern: the prototype `AsmExternTests.Errors.incCs` has a compiler override (the `@[csimp]` lemma `AsmExternTests.Errors.incCs_eq : AsmExternTests.Errors.incCs = AsmExternTests.Errors.incCsAlt`); the difftest would run `AsmExternTests.Errors.incCsAlt`, not `AsmExternTests.Errors.incCs`
-/
#guard_msgs in
@[asm_extern incO2.spec] def incO2 := incCs

@[extern "lean_uint64_add_one"] def incExt (x : UInt64) : UInt64 := x + 1

theorem incO3.spec : Implements Inc.prog "inc" incExt := Inc.inc.spec

/--
error: asm_extern: the prototype `AsmExternTests.Errors.incExt` has a compiler override (`@[extern]`); the difftest would run its external implementation, not `AsmExternTests.Errors.incExt`
-/
#guard_msgs in
@[asm_extern incO3.spec] def incO3 := incExt

@[export errors_inc_exported] def incExp (x : UInt64) : UInt64 := x + 1

theorem incO4.spec : Implements Inc.prog "inc" incExp := Inc.inc.spec

/--
error: asm_extern: the prototype `AsmExternTests.Errors.incExp` has a compiler override (`@[export errors_inc_exported]`); the difftest would run whatever defines the C symbol `errors_inc_exported`, not `AsmExternTests.Errors.incExp`
-/
#guard_msgs in
@[asm_extern incO4.spec] def incO4 := incExp

theorem incO5.spec : Implements Inc.prog "inc" Inc.inc.prototype := Inc.inc.spec

-- On the declaration itself.
/--
error: asm_extern: `AsmExternTests.Errors.incO5` has a compiler override (`@[implemented_by AsmExternTests.Errors.incOther]`); the difftest would run `AsmExternTests.Errors.incOther`, not `AsmExternTests.Errors.incO5`
-/
#guard_msgs in
@[implemented_by incOther, asm_extern incO5.spec] def incO5 := Inc.inc.prototype

/-! ## Axioms and kernel checking -/

axiom myAxiom : True

/-- A clean proof, except that it also uses an axiom. -/
theorem inc7.spec : Implements Inc.prog "inc" Inc.inc.prototype :=
  have _ := myAxiom
  Inc.inc.spec

-- Non-standard axioms are an error, not a warning.
/--
error: asm_extern: `AsmExternTests.Errors.inc7.spec` depends on the axiom `AsmExternTests.Errors.myAxiom`. Specs may use only `propext`, `Classical.choice` and `Quot.sound`.
-/
#guard_msgs in
@[asm_extern inc7.spec] def inc7 := Inc.inc.prototype

/-- The spec is clean, but `inc9` itself depends on an axiom, so the certificate's audit fails. -/
def leaky (x : UInt64) : UInt64 :=
  have _ : True := myAxiom
  Inc.inc.prototype x

/-- error: asm_extern: `AsmExternTests.Errors.inc9._asm_verified` depends on the axiom `AsmExternTests.Errors.myAxiom` -/
#guard_msgs (substring := true) in
@[asm_extern Inc.inc.spec] def inc9 := leaky

-- A rejected declaration leaves nothing behind: no certificate, and no generated declaration.
run_meta do
  for s in [`_asm_frozen, `_asm_subset, `_asm_layout, `_asm_verified] do
    if (← Lean.getEnv).contains (`AsmExternTests.Errors.inc9 ++ s) then
      Lean.throwError m!"{s} of inc9 survived a rejected attribute"

-- Kernel checking may not be disabled.
/-- error: asm_extern: kernel checking is disabled (`debug.skipKernelTC`) -/
#guard_msgs in
set_option debug.skipKernelTC true in
@[asm_extern Inc.inc.spec] def inc8 := Inc.inc.prototype

end AsmExternTests.Errors
