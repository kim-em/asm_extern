/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExtern

/-! # Bit scans: `bsf` and `bsr`, with a zero source

For a zero source `bsf` and `bsr` leave their destination unchanged, so a routine can preload the
result for zero. At 32 bits some older processors clear the upper half of the register instead;
Kraken leaves that choice open, and a 32-bit result does not depend on it. -/

open Kraken.X64 Kraken.X64.Stack AsmExtern

public section

namespace AsmExternTests.BitScan

/-- The number of trailing zeros, 64 for zero. -/
asm_extern def ctz64 (x : UInt64) : UInt64 := .ofBitVec x.toBitVec.ctz
  implemented_by ⸨prog|
ctz64:
  movl $64, %eax
  bsfq %rdi, %rax
  ret⸩ at "ctz64"
  proof by asm_exec

/-- The number of trailing zeros, 32 for zero. -/
asm_extern def ctz32 (x : UInt32) : UInt32 := .ofBitVec x.toBitVec.ctz
  implemented_by ⸨prog|
ctz32:
  movl $32, %eax
  bsfl %edi, %eax
  ret⸩ at "ctz32"
  proof by asm_exec

/-- The index of the highest set bit, 0 for zero. -/
asm_extern def msb16 (x : UInt16) : UInt16 := if x = 0 then 0 else 15 - .ofBitVec x.toBitVec.clz
  implemented_by ⸨prog|
msb16:
  xorl %eax, %eax
  bsrw %di, %ax
  ret⸩ at "msb16"
  proof by asm_exec

/-- The programs are admitted by the profile (checked by the kernel). -/
theorem ctz64_admits : Profile.admits ctz64.prog "ctz64" [] = true := by decide +kernel
theorem ctz32_admits : Profile.admits ctz32.prog "ctz32" [] = true := by decide +kernel
theorem msb16_admits : Profile.admits msb16.prog "msb16" [] = true := by decide +kernel

end AsmExternTests.BitScan
