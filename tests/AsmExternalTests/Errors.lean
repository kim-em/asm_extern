/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExternalTests.Inc
import all AsmExternalTests.Inc
public import AsmExternalTests.USizeRoutines

/-! # `@[asm_extern]` rejects specs that do not prove the right thing -/

open Kraken.X64 Kraken.X64.Stack AsmExternal AsmExternalTests

public section

namespace AsmExternalTests.Errors

def plusTwo_prototype (x : UInt64) : UInt64 := x + 2

-- A different function.
/--
error: asm_extern: `AsmExternalTests.Inc.inc_spec` is about
  Inc.inc_prototype
which is not definitionally equal to `AsmExternalTests.Errors.plusTwo`
-/
#guard_msgs in
@[asm_extern Inc.inc_spec] def plusTwo := plusTwo_prototype

def inc32_prototype (x : UInt32) : UInt32 := x + 1

-- A different type.
/--
error: asm_extern: `AsmExternalTests.Inc.inc_spec` is about a function of type
  UInt64 → UInt64
but `AsmExternalTests.Errors.inc32` has type
  UInt32 → UInt32
-/
#guard_msgs in
@[asm_extern Inc.inc_spec] def inc32 := inc32_prototype

def incNat_prototype (x : Nat) : Nat := x + 1

-- A type Lean does not pass in a register.
/--
error: asm_extern: unsupported type for argument `x`
  Nat
Supported: UInt8, UInt16, UInt32, UInt64, Bool, USize, Int8, Int16, Int32, Int64, ISize, Char, enumerations, structures with one relevant field (such as `Subtype`), `Prop` arguments, type arguments `(α : Type)`, Float32 and Float (with `ImplementsFloat`), and borrowed `@& ByteArray`, `@& FloatArray`, `@& String`, `@& Array UInt8`, `@& Array UInt32`, `@& Array UInt64` and `@& Array Float` arguments (with `ImplementsFloat`).
-/
#guard_msgs in
@[asm_extern Inc.inc_spec] def incNat := incNat_prototype

/-! ### Types that are refused with a reason (`docs/soundness.md` §10) -/

set_option linter.unusedVariables false in
def unitArg_prototype (u : Unit) (x : UInt64) : UInt64 := x + 1
/--
error: asm_extern: argument `u` has the type
  Unit
A type with one constructor and no relevant fields, such as `Unit`, is passed as a boxed `lean_object*` (`lean_box(0)`), which carries no information: drop the argument, or return a scalar.
-/
#guard_msgs in
@[asm_extern Inc.inc_spec] def unitArg := unitArg_prototype

def unitRes_prototype (_x : UInt64) : Unit := ()
/--
error: asm_extern: the result has the type
  Unit
A type with one constructor and no relevant fields, such as `Unit`, is passed as a boxed `lean_object*` (`lean_box(0)`), which carries no information: drop the argument, or return a scalar.
-/
#guard_msgs in
@[asm_extern Inc.inc_spec] def unitRes := unitRes_prototype

def io_prototype (x : UInt64) : IO UInt64 := pure (x + 1)
/--
error: asm_extern: the result has the monadic type
  IO UInt64
A routine computes a pure function: write the prototype without the monad, and lift it with `pure` where it is used. (`IO` and `EIO` results are allocated objects, and a `BaseIO` or `ST` function with a scalar result is a pure function with an erased world token.)
-/
#guard_msgs in
@[asm_extern Inc.inc_spec] def io := io_prototype

def baseIO_prototype (x : UInt64) : BaseIO UInt64 := pure (x + 1)
/--
error: asm_extern: the result has the monadic type
  BaseIO UInt64
A routine computes a pure function: write the prototype without the monad, and lift it with `pure` where it is used. (`IO` and `EIO` results are allocated objects, and a `BaseIO` or `ST` function with a scalar result is a pure function with an erased world token.)
-/
#guard_msgs in
@[asm_extern Inc.inc_spec] def baseIO := baseIO_prototype

def closure_prototype (f : UInt64 → UInt64) (x : UInt64) : UInt64 := f x
/--
error: asm_extern: argument `f` is a function
  UInt64 → UInt64
Lean passes a closure as a `lean_object*`, and using it needs `lean_apply_*`, a call into the runtime, which a leaf routine cannot make.
-/
#guard_msgs in
@[asm_extern Inc.inc_spec] def closure := closure_prototype

def thunk_prototype (t : Thunk UInt64) : UInt64 := t.get
/--
error: asm_extern: argument `t` has type
  Thunk UInt64
Forcing a `Thunk` or waiting for a `Task` is a call into the runtime, which a leaf routine cannot make.
-/
#guard_msgs in
@[asm_extern Inc.inc_spec] def thunk := thunk_prototype

-- A type argument must be `(α : Type)`: not a type former, and not in another universe.
set_option linter.unusedVariables false in
def typeFormer_prototype (f : Type → Type) (x : UInt64) : UInt64 := x + 1
/--
error: asm_extern: argument `f` is a type
  Type → Type
Only an argument `(α : Type)` is supported as a type argument; it cannot be a result, and its type cannot be another universe or a type former.
-/
#guard_msgs in
@[asm_extern Inc.inc_spec] def typeFormer := typeFormer_prototype

set_option linter.unusedVariables false in
def typeOne_prototype (α : Type 1) (x : UInt64) : UInt64 := x + 1
/--
error: asm_extern: argument `α` is a type
  Type 1
Only an argument `(α : Type)` is supported as a type argument; it cannot be a result, and its type cannot be another universe or a type former.
-/
#guard_msgs in
@[asm_extern Inc.inc_spec] def typeOne := typeOne_prototype

def onlyProp_prototype (_h : True) : UInt64 := 1
/--
error: asm_extern: `AsmExternalTests.Errors.onlyProp` takes only `Prop` arguments, which are erased, so its C function has no parameters. Nullary functions are not supported.
-/
#guard_msgs in
@[asm_extern Inc.inc_spec] def onlyProp := onlyProp_prototype

def option_prototype (x : Option UInt64) : UInt64 := x.getD 0
/--
error: asm_extern: unsupported type for argument `x`
  Option UInt64
Supported: UInt8, UInt16, UInt32, UInt64, Bool, USize, Int8, Int16, Int32, Int64, ISize, Char, enumerations, structures with one relevant field (such as `Subtype`), `Prop` arguments, type arguments `(α : Type)`, Float32 and Float (with `ImplementsFloat`), and borrowed `@& ByteArray`, `@& FloatArray`, `@& String`, `@& Array UInt8`, `@& Array UInt32`, `@& Array UInt64` and `@& Array Float` arguments (with `ImplementsFloat`).
-/
#guard_msgs in
@[asm_extern Inc.inc_spec] def option := option_prototype

structure Pair where
  a : UInt64
  b : UInt64

def pair_prototype (p : Pair) : UInt64 := p.a + p.b
/--
error: asm_extern: unsupported type for argument `p`
  Pair
Supported: UInt8, UInt16, UInt32, UInt64, Bool, USize, Int8, Int16, Int32, Int64, ISize, Char, enumerations, structures with one relevant field (such as `Subtype`), `Prop` arguments, type arguments `(α : Type)`, Float32 and Float (with `ImplementsFloat`), and borrowed `@& ByteArray`, `@& FloatArray`, `@& String`, `@& Array UInt8`, `@& Array UInt32`, `@& Array UInt64` and `@& Array Float` arguments (with `ImplementsFloat`).
-/
#guard_msgs in
@[asm_extern Inc.inc_spec] def pair := pair_prototype

structure FloatBox where
  x : Float

def floatBox_prototype (b : FloatBox) : UInt64 := b.x.toUInt64
/--
error: asm_extern: argument `b` is a structure over `Float`; only structures over integer types are supported
-/
#guard_msgs in
@[asm_extern Inc.inc_spec] def floatBox := floatBox_prototype

-- A `ctorIdx` defined by hand, which is not the constructor index, is refused.
set_option genCtorIdx false in
inductive Coin | heads | tails

def Coin.ctorIdx : Coin → Nat := fun _ => 0

instance : SysVScalar Coin := .enum Coin 8 Coin.ctorIdx

def coin_prototype (c : Coin) : UInt64 := match c with | .heads => 0 | .tails => 1
/--
error: asm_extern: `AsmExternalTests.Errors.Coin.ctorIdx` is not the constructor index of the enumeration `AsmExternalTests.Errors.Coin`: on each constructor it must be that constructor's index
-/
#guard_msgs in
@[asm_extern Inc.inc_spec] def coin := coin_prototype

-- Structure metadata that names a function other than the projection is refused.
inductive Wrapped | mk (v : UInt64)

def Wrapped.zero : Wrapped → UInt64 := fun _ => 0

run_cmd do
  let field : Lean.StructureFieldInfo :=
    { fieldName := `v, projFn := ``Wrapped.zero, subobject? := none, binderInfo := .default }
  Lean.modifyEnv (Lean.registerStructure · { structName := ``Wrapped, fields := #[field] })

instance : SysVScalar Wrapped := .ofField Wrapped.zero

def wrapped_prototype (w : Wrapped) : UInt64 := w.zero
/--
error: asm_extern: `AsmExternalTests.Errors.Wrapped.zero` is not the projection of field 0 of `AsmExternalTests.Errors.Wrapped`
-/
#guard_msgs in
@[asm_extern Inc.inc_spec] def wrapped := wrapped_prototype

-- `USize` is refused when the elaborating platform is not 64-bit (`docs/soundness.md` §2.4),
-- simulated by a testing option; `AsmExternalTests.USizeRoutines` accepts the same spec.
/--
error: asm_extern: `AsmExternalTests.Errors.usizeXor32` has `USize` in its signature, but this Lean reports `System.Platform.numBits = 32`; `USize` is supported only where it is 64 bits wide
-/
#guard_msgs in
set_option asm_extern.testing.assume32Bit true in
@[asm_extern USizeRoutines.xor_spec] def usizeXor32 := USizeRoutines.xor_prototype

-- The same for a `USize` argument only, and for a `USize` result only.
/--
error: asm_extern: `AsmExternalTests.Errors.usizeToUInt64_32` has `USize` in its signature, but this Lean reports `System.Platform.numBits = 32`; `USize` is supported only where it is 64 bits wide
-/
#guard_msgs in
set_option asm_extern.testing.assume32Bit true in
@[asm_extern USizeRoutines.toUInt64_spec] def usizeToUInt64_32 := USizeRoutines.toUInt64_prototype

/--
error: asm_extern: `AsmExternalTests.Errors.usizeZero32` has `USize` in its signature, but this Lean reports `System.Platform.numBits = 32`; `USize` is supported only where it is 64 bits wide
-/
#guard_msgs in
set_option asm_extern.testing.assume32Bit true in
@[asm_extern USizeRoutines.zero_spec] def usizeZero32 := USizeRoutines.zero_prototype

-- The premise `System.Platform.numBits = 64` only for a signature with `USize` or `ISize`.
theorem inc_spec64 : System.Platform.numBits = 64 → Implements Inc.prog "inc" Inc.inc_prototype :=
  fun _ => Inc.inc_spec
/--
error: asm_extern: `AsmExternalTests.Errors.inc_spec64` is stated under `System.Platform.numBits = 64`, but the signature of `AsmExternalTests.Errors.inc64` has no `USize` or `ISize`; state it without the premise
-/
#guard_msgs in
@[asm_extern inc_spec64] def inc64 := Inc.inc_prototype

-- Any other premise is not one.
theorem xor_specTrue : True → Implements USizeRoutines.xorProg "usize_xor"
    USizeRoutines.xor_prototype :=
  fun _ => USizeRoutines.xor_spec
/--
error: asm_extern: `AsmExternalTests.Errors.xor_specTrue` must state `AsmExternal.Implements prog entry f (stack := d)` or `AsmExternal.ImplementsFloat prog entry f (stack := d)`, but its type is
  True → Implements USizeRoutines.xorProg "usize_xor" USizeRoutines.xor_prototype
-/
#guard_msgs in
@[asm_extern xor_specTrue] def usizeXorTrue := USizeRoutines.xor_prototype

-- A spec under the premise is refused, as any other, on a platform that is not 64-bit.
/--
error: asm_extern: `AsmExternalTests.Errors.usizeAdd32` has `USize` in its signature, but this Lean reports `System.Platform.numBits = 32`; `USize` is supported only where it is 64 bits wide
-/
#guard_msgs in
set_option asm_extern.testing.assume32Bit true in
@[asm_extern USizeRoutines.add_spec] def usizeAdd32 := USizeRoutines.add_prototype

-- Too many arguments for the argument registers.
def sum7_prototype (a b c d e f g : UInt64) : UInt64 := a + b + c + d + e + f + g
/--
error: asm_extern: `AsmExternalTests.Errors.sum7` takes 7 integer arguments; the integer profile passes at most 6, in registers. Further arguments are passed on the stack, which only the float profile reads: state the spec as `AsmExternal.ImplementsFloat prog entry f (stackArgs := 1)`
-/
#guard_msgs in
@[asm_extern Inc.inc_spec] def sum7 := sum7_prototype

-- The value must be the prototype, a constant (up to eta).
/--
error: asm_extern: `AsmExternalTests.Errors.inlineBody` must be defined as its executable prototype, `def inlineBody := P` for a constant `P`, but its value is
  fun x => x + 1
-/
#guard_msgs in
@[asm_extern Inc.inc_spec] def inlineBody (x : UInt64) : UInt64 := x + 1

-- Up to eta, a definition with binders is fine (it then fails a later check here).
/--
error: asm_extern: `AsmExternalTests.Inc.inc_spec` is about
  Inc.inc_prototype
which is not definitionally equal to `AsmExternalTests.Errors.etaPlusTwo`
-/
#guard_msgs in
@[asm_extern Inc.inc_spec] def etaPlusTwo (x : UInt64) : UInt64 := plusTwo_prototype x

/-- A constant. -/
def c_prototype : UInt64 := 7

/-- A nullary routine, with a correct spec about it: only the arity check rejects it. -/
def cProg : Program := ⸨prog|
c:
  movq $7, %rax
  ret⸩

theorem c_spec : Implements cProg "c" c_prototype := by asm_vcgen

-- Fixture 7: a nullary extern.
/--
error: asm_extern: `AsmExternalTests.Errors.c` takes no arguments. Nullary functions are not supported: Lean's C backend declares a nullary extern as a variable, not a function.
-/
#guard_msgs in
@[asm_extern c_spec] def c : UInt64 := c_prototype

-- Fixture 8a: the compiler would pass a borrowed parameter as owned.
/--
error: asm_extern: the compiler will pass parameter `x` of `AsmExternalTests.Errors.borrowed` as owned (`compiler.ignoreBorrowAnnotation` is set), but its type marks it borrowed (`@&`)
-/
#guard_msgs in
set_option compiler.ignoreBorrowAnnotation true in
@[asm_extern Inc.inc_spec] def borrowed (x : @& UInt64) : UInt64 := Inc.inc_prototype x

-- Not a proof.
/-- error: asm_extern: `AsmExternalTests.Inc.prog` must be a theorem -/
#guard_msgs in
@[asm_extern Inc.prog] def inc1 := Inc.inc_prototype

theorem trivial_spec : True := trivial

-- A theorem about something else.
/--
error: asm_extern: `AsmExternalTests.Errors.trivial_spec` must state `AsmExternal.Implements prog entry f (stack := d)` or `AsmExternal.ImplementsFloat prog entry f (stack := d)`, but its type is
  True
-/
#guard_msgs in
@[asm_extern trivial_spec] def inc2 := Inc.inc_prototype

/-- warning: declaration uses `sorry` -/
#guard_msgs in
set_option warningAsError false in
theorem sorry_spec : Implements Inc.prog "inc" Inc.inc_prototype := sorry

-- A theorem that is not proved.
/-- error: asm_extern: `AsmExternalTests.Errors.sorry_spec` depends on `sorry` -/
#guard_msgs in
@[asm_extern sorry_spec] def inc3 := Inc.inc_prototype

axiom axiom_spec : Implements Inc.prog "inc" Inc.inc_prototype

-- An axiom.
/-- error: asm_extern: `AsmExternalTests.Errors.axiom_spec` is an axiom -/
#guard_msgs in
@[asm_extern axiom_spec] def inc4 := Inc.inc_prototype

/-- A calling-convention instance that says nothing about the result. -/
abbrev bogus : SysVFn (UInt64 → UInt64) := ⟨fun _ _ _ => True⟩

/-- With that instance, `Implements` says nothing about the result, so it has a clean proof. -/
theorem bogus_spec : @Implements _ bogus Inc.prog "inc" Inc.inc_prototype 0 := by
  refine ⟨by decide, by decide, fun R ra => ?_⟩
  rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? rfl]
  rintro t ⟨-, hdf, hmem⟩
  sym => kstep; tactic =>
  refine Eventually.done _ ⟨?_, ⟨?_, hdf, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩, trivial⟩
  · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
  · simp (config := { zetaDelta := true })
  · exact Owned.intro hmem (Int.toBytes_length _ _)

-- A spec using that instance.
/--
error: asm_extern: `AsmExternalTests.Errors.bogus_spec` uses a non-standard calling-convention instance
  bogus
-/
#guard_msgs in
@[asm_extern bogus_spec] def inc5 := Inc.inc_prototype

/-- Compiled code that differs from the program the proof is about. -/
def evilProg : Program := []

@[implemented_by evilProg] def sneakyProg : Program := Inc.prog

theorem sneaky_spec : Implements sneakyProg "inc" Inc.inc_prototype := Inc.inc_spec

-- A spec whose program would evaluate to different assembly.
/--
error: asm_extern: the program in `AsmExternalTests.Errors.sneaky_spec` depends on `AsmExternalTests.Errors.sneakyProg`, whose compiled code may differ from its definition (`@[implemented_by AsmExternalTests.Errors.evilProg]`)
-/
#guard_msgs in
@[asm_extern sneaky_spec] def inc6 := Inc.inc_prototype

-- Fixture 4b: with the early check disabled, the kernel rejects the evaluated program.
/--
error: asm_extern: the kernel rejected `sneakyProg = <literal>`: compiled evaluation of the program disagrees with its definition
-/
#guard_msgs in
set_option asm_extern.testing.skipOverrideCheck true in
@[asm_extern sneaky_spec] def inc6b := Inc.inc_prototype

/-- An `@[extern]` helper whose C implementation computes something else than its definition. -/
@[extern "lean_nat_add"] def mulExtern (a b : Nat) : Nat := a * b

/-- `Inc.prog`, computed with the help of `mulExtern`. -/
def externProg : Program := Inc.prog.take (mulExtern 1 4)

theorem extern_spec : Implements externProg "inc" Inc.inc_prototype := Inc.inc_spec

-- Fixture 4c: an `@[extern]` function in the computation of the program.
/--
error: asm_extern: the program in `AsmExternalTests.Errors.extern_spec` depends on `AsmExternalTests.Errors.mulExtern`, whose compiled code may differ from its definition (`@[extern]`)
-/
#guard_msgs in
@[asm_extern extern_spec] def inc6c := Inc.inc_prototype

-- With the early check disabled, the interpreter has no native code for `mulExtern`, so the freeze
-- fails at evaluation, before the kernel is asked.
/--
error: asm_extern: could not evaluate the program `externProg`:
  Could not find native implementation of external declaration
-/
#guard_msgs (substring := true) in
set_option asm_extern.testing.skipOverrideCheck true in
@[asm_extern extern_spec] def inc6d := Inc.inc_prototype

/-! ## Compiler overrides on the declaration and its prototype (§12 check 6, fixture 4d)

Hygiene, not part of the guarantee: a module compiled later can still add an override. -/

/-- Computes something else than `Inc.inc_prototype`. -/
def incOther (x : UInt64) : UInt64 := x + 2

@[implemented_by incOther] def incImpl (x : UInt64) : UInt64 := x + 1

theorem incImpl_spec : Implements Inc.prog "inc" incImpl := Inc.inc_spec

/--
error: asm_extern: the prototype `AsmExternalTests.Errors.incImpl` has a compiler override (`@[implemented_by AsmExternalTests.Errors.incOther]`); the difftest would run `AsmExternalTests.Errors.incOther`, not `AsmExternalTests.Errors.incImpl`
-/
#guard_msgs in
@[asm_extern incImpl_spec] def incO1 := incImpl

def incCs (x : UInt64) : UInt64 := x + 1
def incCsAlt (x : UInt64) : UInt64 := 1 + x

@[csimp] theorem incCs_eq : @incCs = @incCsAlt := by
  funext x; simp only [incCs, incCsAlt, UInt64.add_comm]

theorem incCs_spec : Implements Inc.prog "inc" incCs := Inc.inc_spec

/--
error: asm_extern: the prototype `AsmExternalTests.Errors.incCs` has a compiler override (the `@[csimp]` lemma `AsmExternalTests.Errors.incCs_eq : AsmExternalTests.Errors.incCs = AsmExternalTests.Errors.incCsAlt`); the difftest would run `AsmExternalTests.Errors.incCsAlt`, not `AsmExternalTests.Errors.incCs`
-/
#guard_msgs in
@[asm_extern incCs_spec] def incO2 := incCs

@[extern "lean_uint64_add_one"] def incExt (x : UInt64) : UInt64 := x + 1

theorem incExt_spec : Implements Inc.prog "inc" incExt := Inc.inc_spec

/--
error: asm_extern: the prototype `AsmExternalTests.Errors.incExt` has a compiler override (`@[extern]`); the difftest would run its external implementation, not `AsmExternalTests.Errors.incExt`
-/
#guard_msgs in
@[asm_extern incExt_spec] def incO3 := incExt

@[export errors_inc_exported] def incExp (x : UInt64) : UInt64 := x + 1

theorem incExp_spec : Implements Inc.prog "inc" incExp := Inc.inc_spec

/--
error: asm_extern: the prototype `AsmExternalTests.Errors.incExp` has a compiler override (`@[export errors_inc_exported]`); the difftest would run whatever defines the C symbol `errors_inc_exported`, not `AsmExternalTests.Errors.incExp`
-/
#guard_msgs in
@[asm_extern incExp_spec] def incO4 := incExp

theorem incO5_spec : Implements Inc.prog "inc" Inc.inc_prototype := Inc.inc_spec

-- On the declaration itself.
/--
error: asm_extern: `AsmExternalTests.Errors.incO5` has a compiler override (`@[implemented_by AsmExternalTests.Errors.incOther]`); the difftest would run `AsmExternalTests.Errors.incOther`, not `AsmExternalTests.Errors.incO5`
-/
#guard_msgs in
@[implemented_by incOther, asm_extern incO5_spec] def incO5 := Inc.inc_prototype

/-! ## Axioms and kernel checking -/

axiom myAxiom : True

/-- A clean proof, except that it also uses an axiom. -/
theorem axiom_dep_spec : Implements Inc.prog "inc" Inc.inc_prototype :=
  have _ := myAxiom
  Inc.inc_spec

-- Non-standard axioms are an error, not a warning.
/--
error: asm_extern: `AsmExternalTests.Errors.axiom_dep_spec` depends on the axiom `AsmExternalTests.Errors.myAxiom`. Specs may use only `propext`, `Classical.choice` and `Quot.sound`.
-/
#guard_msgs in
@[asm_extern axiom_dep_spec] def inc7 := Inc.inc_prototype

/-- The spec is clean, but `inc9` itself depends on an axiom, so the certificate's audit fails. -/
def leaky (x : UInt64) : UInt64 :=
  have _ : True := myAxiom
  Inc.inc_prototype x

/-- error: asm_extern: `AsmExternalTests.Errors.inc9._asm_verified` depends on the axiom `AsmExternalTests.Errors.myAxiom` -/
#guard_msgs (substring := true) in
@[asm_extern Inc.inc_spec] def inc9 := leaky

-- A rejected declaration leaves nothing behind: no certificate, and no generated declaration.
run_meta do
  for s in [`_asm_frozen, `_asm_subset, `_asm_layout, `_asm_verified] do
    if (← Lean.getEnv).contains (`AsmExternalTests.Errors.inc9 ++ s) then
      Lean.throwError m!"{s} of inc9 survived a rejected attribute"

-- Kernel checking may not be disabled.
/-- error: asm_extern: kernel checking is disabled (`debug.skipKernelTC`) -/
#guard_msgs in
set_option debug.skipKernelTC true in
@[asm_extern Inc.inc_spec] def inc8 := Inc.inc_prototype

end AsmExternalTests.Errors
