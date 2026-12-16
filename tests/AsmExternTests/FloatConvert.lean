/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

import Kraken.Tactics
import Kraken.X64.Parser
import Kraken.X64.Sep
public import AsmExtern

/-! # `cvtss2sd` and `cvtsd2ss` on raw bits

`widen` and `narrow` convert between the binary32 and binary64 encodings with `cvtss2sd` and
`cvtsd2ss`. They take and return the bits in integer registers, so that no NaN is canonicalized
on the way, and their prototypes are hardwarefloat's `F32.toF64` and `F64.toF32`.

`tests/floats/rawnan.c` calls them from C with NaNs of both signs, quiet and signalling, whose
payloads use the top, bottom and (for `narrow`) dropped fraction bits, and checks the result bit
for bit against the encoding of the SDM, Vol. 1 Tables D-11 and D-12 (p. D-8): the sign is kept,
the quiet bit is set, and the fraction is shifted left by 29 bits (widening) or loses its low 29
bits (narrowing). The APM gives these results only as "the value of the QNaN"
(`AsmExtern/Access/ReadRows.lean`), so on AMD hardware the harness tests that reading. -/

open Kraken.X64 Kraken.X64.Stack AsmExtern

public section

namespace AsmExternTests.FloatConvert

asm_extern def widen (b : UInt32) : UInt64 := .ofBitVec (X86Float.F32.toF64 b.toBitVec)
  implemented_by ⸨prog|
widen:
  movd %edi, %xmm0
  cvtss2sd %xmm0, %xmm0
  movq %xmm0, %rax
  ret⸩ at "widen"
  proof by asm_exec

asm_extern def narrow (b : UInt64) : UInt32 := .ofBitVec (X86Float.F64.toF32 b.toBitVec)
  implemented_by ⸨prog|
narrow:
  movq %rdi, %xmm0
  cvtsd2ss %xmm0, %xmm0
  movd %xmm0, %eax
  ret⸩ at "narrow"
  proof by asm_exec

end AsmExternTests.FloatConvert
