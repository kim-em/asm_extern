/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

import Kraken.X64.Parser
public import AsmExtern

/-! # More scalar signatures (`docs/soundness.md` §10)

One routine per kind of scalar signature of the integer profile other than the unsigned integer
types: enumerations (a user-defined one and `Ordering`), an erased `Prop` argument, single-field
structures and `Subtype` (as argument and as result), the signed integer types and `ISize`, and
`Char`; and one float-profile routine with arguments on the stack (`docs/stack.md`). Each is proved with
`asm_vcgen`. `Main` calls each one from compiled Lean code, and
`tests/signatures/run.sh` calls them from C through the C prototypes. -/

open Kraken.X64 Kraken.X64.Stack AsmExtern

public section

namespace AsmExternTests.Signatures

/-! ## Enumerations -/

/-- A user-defined enumeration: passed as its constructor index, in a `uint8_t`. -/
inductive Color | red | green | blue
  deriving DecidableEq, Repr, Inhabited

instance : SysVScalar Color := .enum Color 8 Color.ctorIdx

def next_prototype (c : Color) : Color :=
  match c with
  | .red => .green | .green => .blue | .blue => .red

def nextProg : Program := ⸨prog|
color_next:
  movzbl %dil, %eax
  incl %eax
  xorl %ecx, %ecx
  cmpl $3, %eax
  cmovel %ecx, %eax
  ret⸩

theorem next_spec : Implements nextProg "color_next" next_prototype := by
  asm_vcgen

@[asm_extern next_spec] def next := next_prototype

/-- `Ordering` has an instance in the library (`instSysVScalarOrdering`): `lt`, `eq` and `gt` are
`0`, `1` and `2`, and `swap` is `2 - i`. -/
def swap_prototype (o : Ordering) : Ordering := o.swap

def swapProg : Program := ⸨prog|
ordering_swap:
  movb $2, %al
  subb %dil, %al
  ret⸩

theorem swap_spec : Implements swapProg "ordering_swap" swap_prototype := by
  asm_vcgen

@[asm_extern swap_spec] def swap := swap_prototype

/-! ## An erased `Prop` argument

The hypothesis `h` costs nothing at the ABI: `low32` is `uint64_t (uint64_t)` in C. It is available
in the proof, where it is needed: `movl` keeps only the low 32 bits. -/

set_option linter.unusedVariables false in
def low32_prototype (x : UInt64) (h : x.toNat < 2 ^ 32) : UInt64 := x

def low32Prog : Program := ⸨prog|
low32:
  movl %edi, %eax
  ret⸩

theorem low32_spec : Implements low32Prog "low32" low32_prototype := by
  asm_vcgen
  simp only [low32_prototype]
  apply BitVec.eq_of_toNat_eq
  simp at h ⊢
  omega

@[asm_extern low32_spec] def low32 := low32_prototype

/-! ## Single-field structures and `Subtype` -/

/-- A structure with one field: passed as the field. -/
structure Meters where
  val : UInt64
  deriving DecidableEq, Repr, Inhabited

instance : SysVScalar Meters := .ofField Meters.val

def addM_prototype (a b : Meters) : Meters := ⟨a.val + b.val⟩

def addMProg : Program := ⸨prog|
meters_add:
  movq %rdi, %rax
  addq %rsi, %rax
  ret⸩

theorem addM_spec : Implements addMProg "meters_add" addM_prototype := by
  asm_vcgen

@[asm_extern addM_spec] def addM := addM_prototype

/-- A `Subtype` argument carries its property: as for `low32`, but in the argument's type. -/
def subLow32_prototype (x : {x : UInt64 // x.toNat < 2 ^ 32}) : UInt64 := x.val

theorem subLow32_spec : Implements low32Prog "low32" subLow32_prototype := by
  asm_vcgen
  have h := x.property
  simp only [subLow32_prototype]
  apply BitVec.eq_of_toNat_eq
  simp at h ⊢
  omega

@[asm_extern subLow32_spec] def subLow32 := subLow32_prototype

/-- A `Subtype` result: the register holds the value, and the property is part of the
prototype. -/
def clamp_prototype (x : UInt64) : {y : UInt64 // y ≤ 255} :=
  if h : x ≤ 255 then ⟨x, h⟩ else ⟨255, by decide⟩

def clampProg : Program := ⸨prog|
clamp255:
  movl $255, %eax
  cmpq %rax, %rdi
  cmovbeq %rdi, %rax
  ret⸩

theorem clamp_spec : Implements clampProg "clamp255" clamp_prototype := by
  asm_vcgen
  have h255 : (255 : UInt64).toBitVec = 255#64 := rfl
  simp only [clamp_prototype, UInt64.le_iff_toBitVec_le, h255]
  split <;> split <;> rename_i h1 h2 <;>
    simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h1 <;>
    first | rfl | (exfalso; bv_omega) | (simp only [h255]; bv_omega)

@[asm_extern clamp_spec] def clamp := clamp_prototype

/-! ## Signed integers -/

def neg8_prototype (x : Int8) : Int8 := -x

def neg8Prog : Program := ⸨prog|
neg8:
  movl %edi, %eax
  negb %al
  ret⸩

theorem neg8_spec : Implements neg8Prog "neg8" neg8_prototype := by
  asm_vcgen

@[asm_extern neg8_spec] def neg8 := neg8_prototype

def add16_prototype (x y : Int16) : Int16 := x + y

def add16Prog : Program := ⸨prog|
add16:
  movl %edi, %eax
  addw %si, %ax
  ret⸩

theorem add16_spec : Implements add16Prog "add16" add16_prototype := by
  asm_vcgen

@[asm_extern add16_spec] def add16 := add16_prototype

def sub32_prototype (x y : Int32) : Int32 := x - y

def sub32Prog : Program := ⸨prog|
sub32:
  movl %edi, %eax
  subl %esi, %eax
  ret⸩

theorem sub32_spec : Implements sub32Prog "sub32" sub32_prototype := by
  asm_vcgen

@[asm_extern sub32_spec] def sub32 := sub32_prototype

/-- An arithmetic shift: `>>>` on `Int64` is `sar`. -/
def sar1_prototype (x : Int64) : Int64 := x >>> 1

def sar1Prog : Program := ⸨prog|
sar1:
  movq %rdi, %rax
  sarq $1, %rax
  ret⸩

theorem sar1_spec : Implements sar1Prog "sar1" sar1_prototype := by
  asm_vcgen

@[asm_extern sar1_spec] def sar1 := sar1_prototype

/-- `ISize` is encoded through its sign extension to 64 bits, so, as for `USize`
(`USizeRoutines`), a proof without the premise `System.Platform.numBits = 64` holds at both
platform widths; the routines must mean the same at both. The sign extension itself does. -/
def isizeToInt64_prototype (x : ISize) : Int64 := x.toInt64

def movqProg : Program := ⸨prog|
movq:
  movq %rdi, %rax
  ret⸩

theorem isizeToInt64_spec : Implements movqProg "movq" isizeToInt64_prototype := by
  asm_vcgen

@[asm_extern isizeToInt64_spec] def isizeToInt64 := isizeToInt64_prototype

/-! ## `Char` -/

def charVal_prototype (c : Char) : UInt32 := c.val

def movlProg : Program := ⸨prog|
charval:
  movl %edi, %eax
  ret⸩

theorem charVal_spec : Implements movlProg "charval" charVal_prototype := by
  asm_vcgen

@[asm_extern charVal_spec] def charVal := charVal_prototype

/-! ## Arguments on the stack

Six integer arguments in registers, eight `Float`s in `xmm0`-`xmm7`, and then three on the
stack, in argument order: `x8` at `8(%rsp)`, `a6` at `16(%rsp)` and `a7` (a `UInt8`, whose word
has unspecified upper bits) at `24(%rsp)`. -/

set_option linter.unusedVariables false in
def stackMix_prototype (a0 a1 a2 a3 a4 a5 : UInt64) (x0 x1 x2 x3 x4 x5 x6 x7 x8 : Float)
    (a6 : UInt64) (a7 : UInt8) : UInt64 :=
  a6 + a7.toUInt64

def stackMixProg : Program := ⸨prog|
stack_mix:
  movq 16(%rsp), %rax
  movq 24(%rsp), %rcx
  movzbl %cl, %ecx
  addq %rcx, %rax
  ret⸩

theorem stackMix_spec :
    ImplementsFloat (stackArgs := 3) stackMixProg "stack_mix" stackMix_prototype := by
  asm_vcgen
  rw [ha7]
  simp only [stackMix_prototype, UInt64.toBitVec_add, UInt8.toBitVec_toUInt64]
  rw [BitVec.add_comm]
  congr 1

@[asm_extern stackMix_spec] def stackMix := stackMix_prototype

end AsmExternTests.Signatures
