/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

import Kraken.Tactics
import Kraken.X64.Parser
import Kraken.X64.Sep
public import AsmExternal

/-! # `USize` arguments and results (`docs/soundness.md` §2.4, §10)

`USize` is encoded through its zero extension to 64 bits (`instSysVScalarUSize`), so the
encoding's width is the literal `64` whatever `System.Platform.numBits` is, and a proof about a
`USize` routine holds at both platform widths. The routines here are ones whose meaning does not
depend on the width: an exclusive or (`USize` arguments and result), the zero extension itself
(arguments only) and a constant (result only). `Main` calls them with bit 63 set in the arguments
and in the result (§13), on the image-checked executable in CI. -/

open Kraken.X64 Kraken.X64.Stack AsmExternal

public section

namespace AsmExternalTests.USizeRoutines

/-- The canonical encoding of `USize` reads 64 bits, by definition, not through `numBits`. -/
example : SysVScalar.width USize = 64 := rfl

/-- A register holds a `USize` exactly when it is its zero extension. -/
theorem holds_usize (r : UInt64) (x : USize) : Holds r x ↔ r = x.toUInt64 := by
  show r.toBitVec.setWidth 64 = x.toUInt64.toBitVec ↔ _
  rw [BitVec.setWidth_eq, UInt64.toBitVec_inj]

def xor_prototype (x y : USize) : USize := x ^^^ y

def xorProg : Program := ⸨prog|
usize_xor:
  movq %rdi, %rax
  xorq %rsi, %rax
  ret⸩

theorem xor_spec : Implements xorProg "usize_xor" xor_prototype := by
  refine Implements.intro (stack := 0) (spec := fun R ra => ?_)
  rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? rfl]
  rintro t ⟨-, hdf, hmem⟩
  sym => kstep; tactic =>
  refine Eventually.done _ ⟨?_, ⟨?_, hdf, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩, ?_⟩
  · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
  · simp (config := { zetaDelta := true })
  · exact Owned.intro hmem (Int.toBytes_length _ _)
  · simp only [spec_arg, spec_ret, holds_usize, argRegs]
    intro x hx y hy
    rw [xor_prototype, USize.toUInt64_xor, ← hx, ← hy, ← UInt64.toBitVec_inj]
    simp (config := { zetaDelta := true })

/-- The program is in the integer profile (checked by the kernel). -/
theorem xor_admits : IntProfile.admits xorProg "usize_xor" = true := by decide +kernel

@[asm_extern xor_spec] def usizeXor := xor_prototype

def toUInt64_prototype (x : USize) : UInt64 := x.toUInt64

def toUInt64Prog : Program := ⸨prog|
usize_to_uint64:
  movq %rdi, %rax
  ret⸩

theorem toUInt64_spec : Implements toUInt64Prog "usize_to_uint64" toUInt64_prototype := by
  refine Implements.intro (stack := 0) (spec := fun R ra => ?_)
  rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? rfl]
  rintro t ⟨-, hdf, hmem⟩
  sym => kstep; tactic =>
  refine Eventually.done _ ⟨?_, ⟨?_, hdf, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩, ?_⟩
  · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
  · simp (config := { zetaDelta := true })
  · exact Owned.intro hmem (Int.toBytes_length _ _)
  · simp only [spec_arg, spec_ret, holds_usize, argRegs]
    intro x hx
    rw [holds_uint64, toUInt64_prototype, ← hx]

@[asm_extern toUInt64_spec] def usizeToUInt64 := toUInt64_prototype

/-- A `USize` result only: the constant `0`, whose zero extension is `0` at both widths. -/
def zero_prototype (_ : UInt64) : USize := 0

def zeroProg : Program := ⸨prog|
usize_zero:
  movq $0, %rax
  ret⸩

theorem zero_spec : Implements zeroProg "usize_zero" zero_prototype := by
  refine Implements.intro (stack := 0) (spec := fun R ra => ?_)
  rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? rfl]
  rintro t ⟨-, hdf, hmem⟩
  sym => kstep; tactic =>
  refine Eventually.done _ ⟨?_, ⟨?_, hdf, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩, ?_⟩
  · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
  · simp (config := { zetaDelta := true })
  · exact Owned.intro hmem (Int.toBytes_length _ _)
  · simp only [spec_arg, spec_ret, holds_usize, argRegs]
    intro x _
    rfl

@[asm_extern zero_spec] def usizeZero := zero_prototype

end AsmExternalTests.USizeRoutines
