/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

import Kraken.X64.Parser
public import AsmExtern

/-! # `USize` arguments and results (`docs/soundness.md` §2.4, §10)

`USize` is encoded through its zero extension to 64 bits (`instSysVScalarUSize`), so the
encoding's width is the literal `64` whatever `System.Platform.numBits` is, and a proof about a
`USize` routine stated without a premise holds at both platform widths. The first routines here
are ones whose meaning does not depend on the width: an exclusive or (`USize` arguments and
result), the zero extension itself (arguments only) and a constant (result only). Addition and
multiplication wrap at the platform width, and their specs are under
`System.Platform.numBits = 64`. `Main` calls them with bit 63 set in the arguments
and in the result (§13), on the image-checked executable in CI. -/

open Kraken.X64 Kraken.X64.Stack AsmExtern

public section

namespace AsmExternTests.USizeRoutines

/-- The canonical encoding of `USize` reads 64 bits, by definition, not through `numBits`. -/
example : SysVScalar.width USize = 64 := rfl

/-- A register holds a `USize` exactly when it is its zero extension (`AsmExtern.holds_usize`). -/
example (r : UInt64) (x : USize) : Holds r x ↔ r = x.toUInt64 := holds_usize r x

def usizeXor.prototype (x y : USize) : USize := x ^^^ y

def usizeXor.prog : Program := ⸨prog|
usize_xor:
  movq %rdi, %rax
  xorq %rsi, %rax
  ret⸩

theorem usizeXor.spec : Implements usizeXor.prog "usize_xor" usizeXor.prototype := by asm_exec

/-- The program is admitted by the profile (checked by the kernel). -/
theorem xor_admits : Profile.admits usizeXor.prog "usize_xor" = true := by decide +kernel

@[asm_extern usizeXor.spec] def usizeXor := usizeXor.prototype

def usizeToUInt64.prototype (x : USize) : UInt64 := x.toUInt64

def usizeToUInt64.prog : Program := ⸨prog|
usize_to_uint64:
  movq %rdi, %rax
  ret⸩

theorem usizeToUInt64.spec : Implements usizeToUInt64.prog "usize_to_uint64" usizeToUInt64.prototype := by asm_exec

@[asm_extern usizeToUInt64.spec] def usizeToUInt64 := usizeToUInt64.prototype

/-- A `USize` result only: the constant `0`, whose zero extension is `0` at both widths. -/
def usizeZero.prototype (_ : UInt64) : USize := 0

def usizeZero.prog : Program := ⸨prog|
usize_zero:
  movq $0, %rax
  ret⸩

theorem usizeZero.spec : Implements usizeZero.prog "usize_zero" usizeZero.prototype := by asm_exec

@[asm_extern usizeZero.spec] def usizeZero := usizeZero.prototype

/-! Width-dependent arithmetic, under the premise `System.Platform.numBits = 64`. Without it, the
spec would have to hold at 32 bits too, where `USize` addition wraps at `2^32` and `addq` does
not. The certificate of every `USize` routine has the premise, and the configuration check
discharges it for the image (§2.4, §3.4). -/

def usizeAdd.prototype (x y : USize) : USize := x + y

def usizeAdd.prog : Program := ⸨prog|
usize_add:
  leaq (%rdi,%rsi), %rax
  ret⸩

theorem usizeAdd.spec : System.Platform.numBits = 64 → Implements usizeAdd.prog "usize_add" usizeAdd.prototype := by
  asm_exec
  rw [usizeAdd.prototype, usize_toUInt64_add h_bits, UInt64.toBitVec_add]

@[asm_extern usizeAdd.spec] def usizeAdd := usizeAdd.prototype

def usizeMul.prototype (x y : USize) : USize := x * y

def mulProg : Program := ⸨prog|
usize_mul:
  movq %rdi, %rax
  imulq %rsi, %rax
  ret⸩

theorem usizeMul.spec : System.Platform.numBits = 64 → Implements mulProg "usize_mul" usizeMul.prototype := by
  asm_exec
  rw [usizeMul.prototype, usize_toUInt64_mul h_bits, UInt64.toBitVec_mul]

@[asm_extern usizeMul.spec] def usizeMul := usizeMul.prototype

end AsmExternTests.USizeRoutines
