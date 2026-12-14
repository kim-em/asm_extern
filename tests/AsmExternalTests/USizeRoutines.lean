/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

import Kraken.X64.Parser
public import AsmExternal

/-! # `USize` arguments and results (`docs/soundness.md` §2.4, §10)

`USize` is encoded through its zero extension to 64 bits (`instSysVScalarUSize`), so the
encoding's width is the literal `64` whatever `System.Platform.numBits` is, and a proof about a
`USize` routine stated without a premise holds at both platform widths. The first routines here
are ones whose meaning does not depend on the width: an exclusive or (`USize` arguments and
result), the zero extension itself (arguments only) and a constant (result only). Addition and
multiplication wrap at the platform width, and their specs are under
`System.Platform.numBits = 64`. `Main` calls them with bit 63 set in the arguments
and in the result (§13), on the image-checked executable in CI. -/

open Kraken.X64 Kraken.X64.Stack AsmExternal

public section

namespace AsmExternalTests.USizeRoutines

/-- The canonical encoding of `USize` reads 64 bits, by definition, not through `numBits`. -/
example : SysVScalar.width USize = 64 := rfl

/-- A register holds a `USize` exactly when it is its zero extension (`AsmExternal.holds_usize`). -/
example (r : UInt64) (x : USize) : Holds r x ↔ r = x.toUInt64 := holds_usize r x

def xor_prototype (x y : USize) : USize := x ^^^ y

def xorProg : Program := ⸨prog|
usize_xor:
  movq %rdi, %rax
  xorq %rsi, %rax
  ret⸩

theorem xor_spec : Implements xorProg "usize_xor" xor_prototype := by asm_vcgen

/-- The program is in the integer profile (checked by the kernel). -/
theorem xor_admits : IntProfile.admits xorProg "usize_xor" = true := by decide +kernel

@[asm_extern xor_spec] def usizeXor := xor_prototype

def toUInt64_prototype (x : USize) : UInt64 := x.toUInt64

def toUInt64Prog : Program := ⸨prog|
usize_to_uint64:
  movq %rdi, %rax
  ret⸩

theorem toUInt64_spec : Implements toUInt64Prog "usize_to_uint64" toUInt64_prototype := by asm_vcgen

@[asm_extern toUInt64_spec] def usizeToUInt64 := toUInt64_prototype

/-- A `USize` result only: the constant `0`, whose zero extension is `0` at both widths. -/
def zero_prototype (_ : UInt64) : USize := 0

def zeroProg : Program := ⸨prog|
usize_zero:
  movq $0, %rax
  ret⸩

theorem zero_spec : Implements zeroProg "usize_zero" zero_prototype := by asm_vcgen

@[asm_extern zero_spec] def usizeZero := zero_prototype

/-! Width-dependent arithmetic, under the premise `System.Platform.numBits = 64`. Without it, the
spec would have to hold at 32 bits too, where `USize` addition wraps at `2^32` and `addq` does
not. The certificate of every `USize` routine has the premise, and the configuration check
discharges it for the image (§2.4, §3.4). -/

def add_prototype (x y : USize) : USize := x + y

def addProg : Program := ⸨prog|
usize_add:
  leaq (%rdi,%rsi), %rax
  ret⸩

theorem add_spec : System.Platform.numBits = 64 → Implements addProg "usize_add" add_prototype := by
  asm_vcgen
  rw [add_prototype, usize_toUInt64_add h_bits, UInt64.toBitVec_add]

@[asm_extern add_spec] def usizeAdd := add_prototype

def mul_prototype (x y : USize) : USize := x * y

def mulProg : Program := ⸨prog|
usize_mul:
  movq %rdi, %rax
  imulq %rsi, %rax
  ret⸩

theorem mul_spec : System.Platform.numBits = 64 → Implements mulProg "usize_mul" mul_prototype := by
  asm_vcgen
  rw [mul_prototype, usize_toUInt64_mul h_bits, UInt64.toBitVec_mul]

@[asm_extern mul_spec] def usizeMul := mul_prototype

end AsmExternalTests.USizeRoutines
