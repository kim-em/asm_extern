/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import VersoManual
import Manual.Imports

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

-- The longest lines are proofs copied from the tests.
set_option verso.code.warnLineLength 100

#doc (Manual) "Examples" =>
%%%
tag := "examples"
file := "examples"
%%%

```lean -show
open Kraken.X64 Kraken.X64.Stack AsmExternal
```

Each example here is elaborated, proved and accepted by `@[asm_extern]` when this manual is
built, and each is also one of the repository's tests
([`tests/AsmExternalTests`](https://github.com/kim-em/asm_external/tree/main/tests/AsmExternalTests)),
where the test executable calls the linked assembly and checks its results.

# `double`: one instruction

The smallest routine computes `x + x` with a single `leaq`, which adds `rdi` to itself and writes
`rax`:

```
double:
  leaq (%rdi,%rdi), %rax
  ret
```

Its proof is walked through line by line in {ref "specs"}[Writing specs and proofs].
The functional goal at the end is `rdi + rdi = x + x` for every `x` held in `rdi`, which a
rewrite closes.

# `umax`: a branch-free maximum

```lean -show
namespace Manual.Examples.Max
```

This one takes two arguments and has no branch: it copies `a` into `rax`, compares, and
conditionally moves `b` over it.

```lean
def umax_prototype (a b : UInt64) : UInt64 := if a < b then b else a

def prog : Program := ⸨prog|
umax:
  movq %rdi, %rax
  cmpq %rsi, %rax
  cmovbq %rsi, %rax
  ret⸩
```

In the repository the assembly lives in a file,
[`Max.S`](https://github.com/kim-em/asm_external/blob/main/tests/AsmExternalTests/Max.S), read with
`include_asm "Max.S"`; here it is inline, with the same instructions.

The frame bookkeeping is the same as for `double`.
The functional goal is more interesting: after `cmpq`, the carry flag records whether `a - b`
borrowed, that is whether `a < b` as unsigned numbers, and `cmovb` moves `b` exactly then.
The proof splits on that comparison and lets `bv_omega` settle the flag in each case:

```lean
theorem umax_spec : Implements prog "umax" umax_prototype := by
  refine Implements.intro (stack := 0) (spec := fun R ra => ?_)
  rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? rfl]
  rintro t ⟨-, hdf, hmem⟩
  sym => kstep; tactic =>
  refine Eventually.done _ ⟨?_, ⟨?_, hdf, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩, ?_⟩
  · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
  · simp (config := { zetaDelta := true })
  · exact Owned.intro hmem (Int.toBytes_length _ _)
  · simp (config := { zetaDelta := true }) [argRegs, umax_prototype]
    generalize t.regs.rdi = a, t.regs.rsi = b
    rw [← UInt64.toBitVec_inj]
    simp only [UInt64.lt_iff_toBitVec_lt, apply_ite UInt64.toBitVec]
    -- `cmovb` tests the carry flag, i.e. whether `a - b` borrowed.
    by_cases h : a.toBitVec < b.toBitVec <;> simp only [h, ite_true, ite_false]
    · rw [ite_eq_right (by simp only [BitVec.unsigned]; bv_omega)]
    · rw [ite_eq_left (by simp only [BitVec.unsigned]; bv_omega)]
```

```lean -keep
@[asm_extern umax_spec] def umax := umax_prototype
```

```lean -show
end Manual.Examples.Max
```

# `isZero`: narrow types

```lean -show
namespace Manual.Examples.IsZero
```

This example takes a `UInt32` and returns a `Bool`, so only part of each register matters.
Lean passes the `UInt32` in the low 32 bits of `rdi`, with the upper half left as garbage, and
expects the `Bool` as a byte, 0 or 1, in the low 8 bits of `rax`.

```lean
def isZero_prototype (x : UInt32) : Bool := x == 0

def prog : Program := ⸨prog|
is_zero:
  testl %edi, %edi
  sete %al
  ret⸩
```

`testl %edi, %edi` sets the zero flag from the low 32 bits only, and `sete %al` writes that flag
to the low byte of `rax`, leaving the rest of `rax` alone.
That is exactly what the spec asks for: `Implements` never constrains the upper bits of a narrow
result.
The proof needs one small lemma about writing the low byte of a register:

```lean
theorem setWidth_replaceLow (r : BitVec 64) (b : BitVec 8) :
    (r.replaceLow b).setWidth 8 = b := by
  ext i hi
  simp only [BitVec.replaceLow, BitVec.getElem_setWidth, BitVec.getLsbD_setWidth]
  rw [show (r.drop 8).append b = r.drop 8 ++ b from rfl, BitVec.getLsbD_append]
  simp [hi]
  omega
```

and then the familiar shape, with a functional goal about the low bits:

```lean
theorem isZero_spec : Implements prog "is_zero" isZero_prototype := by
  refine Implements.intro (stack := 0) (spec := fun R ra => ?_)
  rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? rfl]
  rintro t ⟨-, hdf, hmem⟩
  sym => kstep; tactic =>
  refine Eventually.done _ ⟨?_, ⟨?_, hdf, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩, ?_⟩
  · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
  · simp (config := { zetaDelta := true })
  · exact Owned.intro hmem (Int.toBytes_length _ _)
  · simp (config := { zetaDelta := true }) [argRegs, isZero_prototype]
    simp only [Holds, SysVScalar.width, SysVScalar.encode, setWidth_replaceLow]
    -- `sete` stores the zero flag of `testl`, which only looks at the low 32 bits of `rdi`.
    rw [show BitVec.ofNat 32 t.regs.rdi.toNat = t.regs.rdi.toUInt32.toBitVec by
          simp [UInt64.toBitVec_toUInt32]; rfl,
        show (t.regs.rdi.toUInt32.toBitVec == 0#32) = (t.regs.rdi.toUInt32 == 0) from rfl]
    cases t.regs.rdi.toUInt32 == 0 <;> rfl
```

```lean -keep
@[asm_extern isZero_spec] def isZero := isZero_prototype
```

```lean -show
end Manual.Examples.IsZero
```

# SipHash-1-3: 86 instructions of compiler output
%%%
tag := "siphash"
%%%

This example, SipHash-1-3 exactly as a C compiler printed it, is coming soon.
