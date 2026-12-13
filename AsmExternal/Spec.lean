/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Kraken.X64.OmniSemantics
public import Kraken.X64.SysV

/-!
# What it means for a Kraken program to implement a Lean function

`Implements prog entry f` states that the procedure at label `entry` of the x64 program `prog`,
called under the System V AMD64 convention, computes the Lean function `f` (with the types Lean's
C backend uses for `@[extern]` functions).

The statement quantifies over every layout of `prog` (so it holds wherever the assembler and
linker place the code), every return address, and every frame `R` of memory the caller owns. Since
`R` is arbitrary, the procedure may touch only its own stack reservation: it is a pure function of
its argument registers.

Supported signatures are `A₁ → ⋯ → Aₙ → B` with `n ≤ 6` and each `Aᵢ`, `B` among `UInt8`,
`UInt16`, `UInt32`, `UInt64`, and `Bool`, all of which Lean passes unboxed in general-purpose
registers. Arguments narrower than 64 bits only determine the low bits of their register, and the
result only needs to be in the low bits of `rax`, as in the psABI.

Trusted: Kraken's x64 semantics and `Kraken.X64.toATT` (used to emit the assembly that is linked),
the assembler, and the environment providing the `d` bytes of stack below `rsp` that the proof asks
for.
-/

open Kraken (WellFormedLayout)
open Kraken.X64
open Kraken.X64.Stack

@[expose] public section

namespace AsmExternal

/-- A Lean scalar type passed in the low `width` bits of a general-purpose register. -/
class SysVScalar (α : Type) where
  width : Nat
  encode : α → BitVec width

instance instSysVScalarUInt8 : SysVScalar UInt8 := ⟨8, UInt8.toBitVec⟩
instance instSysVScalarUInt16 : SysVScalar UInt16 := ⟨16, UInt16.toBitVec⟩
instance instSysVScalarUInt32 : SysVScalar UInt32 := ⟨32, UInt32.toBitVec⟩
instance instSysVScalarUInt64 : SysVScalar UInt64 := ⟨64, UInt64.toBitVec⟩
/-- Lean passes `Bool` as `uint8_t`. -/
instance instSysVScalarBool : SysVScalar Bool := ⟨8, fun b => b.toUInt8.toBitVec⟩

/-- The register `r` holds `v` in its low bits. -/
def Holds {α : Type} [SysVScalar α] (r : UInt64) (v : α) : Prop :=
  r.toBitVec.setWidth (SysVScalar.width α) = SysVScalar.encode v

/-- `Spec f args r`: given argument registers `args`, the return register `r` holds `f` applied to
the values those registers encode. -/
class SysVFn (α : Type) where
  Spec : α → List UInt64 → UInt64 → Prop

instance (priority := low) instSysVFnRet {α : Type} [SysVScalar α] : SysVFn α :=
  ⟨fun v _ r => Holds r v⟩

instance instSysVFnArg {α β : Type} [SysVScalar α] [SysVFn β] : SysVFn (α → β) :=
  ⟨fun f args r => match args with
    | [] => False
    | a :: as => ∀ x : α, Holds a x → SysVFn.Spec (f x) as r⟩

/-- The integer argument registers, in order. -/
def argRegs (t : MachineData) : List UInt64 :=
  [t.regs.rdi, t.regs.rsi, t.regs.rdx, t.regs.rcx, t.regs.r8, t.regs.r9]

/-- The procedure at `entry` in `prog` implements `f` under the System V AMD64 convention, using
`d` bytes of stack below the return address. -/
def ImplementsWith {α : Type} [SysVFn α] (d : Nat) (prog : Program) (entry : Kraken.Label) (f : α)
    (h : entry ∈ Kraken.Program.labels prog) : Prop :=
  ∀ [WellFormedLayout prog] (R : Mem 64 → Prop) (ra : Int64),
    CallSpec prog entry ra
      (fun t => SysV.Call d R ra t)
      (fun t s => SysV.Ret d R ra t s ∧ SysVFn.Spec f (argRegs t) s.regs.rax) h

/-- The procedure at `entry` in `prog` implements `f` under the System V AMD64 convention. -/
def Implements {α : Type} [SysVFn α] (prog : Program) (entry : Kraken.Label) (f : α) : Prop :=
  ∃ h : entry ∈ Kraken.Program.labels prog, ∃ d, ImplementsWith d prog entry f h

theorem Implements.intro {α : Type} [SysVFn α] {prog : Program} {entry : Kraken.Label} {f : α}
    (d : Nat) (h : entry ∈ Kraken.Program.labels prog := by decide)
    (spec : ImplementsWith d prog entry f h) : Implements prog entry f :=
  ⟨h, d, spec⟩

@[simp] theorem spec_ret {α : Type} [SysVScalar α] (v : α) (args : List UInt64) (r : UInt64) :
    @SysVFn.Spec α instSysVFnRet v args r ↔ Holds r v := .rfl

@[simp] theorem spec_arg {α β : Type} [SysVScalar α] [SysVFn β] (f : α → β) (a : UInt64)
    (as : List UInt64) (r : UInt64) :
    SysVFn.Spec f (a :: as) r ↔ ∀ x : α, Holds a x → SysVFn.Spec (f x) as r := .rfl

@[simp] theorem holds_uint64 (r x : UInt64) : Holds r x ↔ r = x := by
  simp [Holds, SysVScalar.width, SysVScalar.encode, UInt64.toBitVec_inj]

@[simp] theorem holds_uint32 (r : UInt64) (x : UInt32) : Holds r x ↔ r.toUInt32 = x := by
  simp only [Holds, SysVScalar.width, SysVScalar.encode, ← UInt32.toBitVec_inj,
    UInt64.toBitVec_toUInt32]

end AsmExternal
