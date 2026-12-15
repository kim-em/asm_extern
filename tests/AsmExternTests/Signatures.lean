/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

import Kraken.X64.Parser
public import AsmExtern

/-! # More scalar signatures (`docs/soundness.md` §10)

One routine per kind of signature beyond the plain integers: enumerations
(a user-defined one and `Ordering`), an erased `Prop` argument, single-field structures and
`Subtype` (as argument and as result), the signed integer types and `ISize`, and `Char`; and one
routine with arguments on the stack (`docs/stack.md`). Each is proved with
`asm_exec`. `Main` calls each one from compiled Lean code, and
`tests/signatures/run.sh` calls them from C through the C prototypes. -/

open Kraken.X64 Kraken.X64.Stack AsmExtern

public section

namespace AsmExternTests.Signatures

/-! ## Enumerations -/

/-- A user-defined enumeration: passed as its constructor index, in a `uint8_t`. -/
inductive Color | red | green | blue
  deriving DecidableEq, Repr, Inhabited

instance : SysVScalar Color := .enum Color 8 Color.ctorIdx

def next.prototype (c : Color) : Color :=
  match c with
  | .red => .green | .green => .blue | .blue => .red

def next.prog : Program := ⸨prog|
color_next:
  movzbl %dil, %eax
  incl %eax
  xorl %ecx, %ecx
  cmpl $3, %eax
  cmovel %ecx, %eax
  ret⸩

theorem next.spec : Implements next.prog "color_next" next.prototype := by
  asm_exec

@[asm_extern next.spec] def next := next.prototype

/-- `Ordering` has an instance in the library (`instSysVScalarOrdering`): `lt`, `eq` and `gt` are
`0`, `1` and `2`, and `swap` is `2 - i`. -/
def swap.prototype (o : Ordering) : Ordering := o.swap

def swap.prog : Program := ⸨prog|
ordering_swap:
  movb $2, %al
  subb %dil, %al
  ret⸩

theorem swap.spec : Implements swap.prog "ordering_swap" swap.prototype := by
  asm_exec

@[asm_extern swap.spec] def swap := swap.prototype

/-! ## An erased `Prop` argument

The hypothesis `h` costs nothing at the ABI: `low32` is `uint64_t (uint64_t)` in C. It is available
in the proof, where it is needed: `movl` keeps only the low 32 bits. -/

set_option linter.unusedVariables false in
def low32.prototype (x : UInt64) (h : x.toNat < 2 ^ 32) : UInt64 := x

def low32Prog : Program := ⸨prog|
low32:
  movl %edi, %eax
  ret⸩

theorem low32.spec : Implements low32Prog "low32" low32.prototype := by
  asm_exec
  simp only [low32.prototype]
  apply BitVec.eq_of_toNat_eq
  simp at h ⊢
  lia

@[asm_extern low32.spec] def low32 := low32.prototype

/-! ## Single-field structures and `Subtype` -/

/-- A structure with one field: passed as the field. -/
structure Meters where
  val : UInt64
  deriving DecidableEq, Repr, Inhabited

instance : SysVScalar Meters := .ofField Meters.val

def addM.prototype (a b : Meters) : Meters := ⟨a.val + b.val⟩

def addM.prog : Program := ⸨prog|
meters_add:
  movq %rdi, %rax
  addq %rsi, %rax
  ret⸩

theorem addM.spec : Implements addM.prog "meters_add" addM.prototype := by
  asm_exec

@[asm_extern addM.spec] def addM := addM.prototype

/-- A `Subtype` argument carries its property: as for `low32`, but in the argument's type. -/
def subLow32.prototype (x : {x : UInt64 // x.toNat < 2 ^ 32}) : UInt64 := x.val

theorem subLow32.spec : Implements low32Prog "low32" subLow32.prototype := by
  asm_exec
  have h := x.property
  simp only [subLow32.prototype]
  apply BitVec.eq_of_toNat_eq
  simp at h ⊢
  lia

@[asm_extern subLow32.spec] def subLow32 := subLow32.prototype

/-- A `Subtype` result: the register holds the value, and the property is part of the
prototype. -/
def clamp.prototype (x : UInt64) : {y : UInt64 // y ≤ 255} :=
  if h : x ≤ 255 then ⟨x, h⟩ else ⟨255, by decide⟩

def clamp.prog : Program := ⸨prog|
clamp255:
  movl $255, %eax
  cmpq %rax, %rdi
  cmovbeq %rdi, %rax
  ret⸩

theorem clamp.spec : Implements clamp.prog "clamp255" clamp.prototype := by
  asm_exec
  have h255 : (255 : UInt64).toBitVec = 255#64 := rfl
  simp only [clamp.prototype, UInt64.le_iff_toBitVec_le, h255]
  split <;> split <;> rename_i h1 h2 <;>
    simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h1 <;>
    first | rfl | (exfalso; bv_omega) | (simp only [h255]; bv_omega)

@[asm_extern clamp.spec] def clamp := clamp.prototype

/-! ## Signed integers -/

def neg8.prototype (x : Int8) : Int8 := -x

def neg8.prog : Program := ⸨prog|
neg8:
  movl %edi, %eax
  negb %al
  ret⸩

theorem neg8.spec : Implements neg8.prog "neg8" neg8.prototype := by
  asm_exec

@[asm_extern neg8.spec] def neg8 := neg8.prototype

def add16.prototype (x y : Int16) : Int16 := x + y

def add16.prog : Program := ⸨prog|
add16:
  movl %edi, %eax
  addw %si, %ax
  ret⸩

theorem add16.spec : Implements add16.prog "add16" add16.prototype := by
  asm_exec

@[asm_extern add16.spec] def add16 := add16.prototype

def sub32.prototype (x y : Int32) : Int32 := x - y

def sub32.prog : Program := ⸨prog|
sub32:
  movl %edi, %eax
  subl %esi, %eax
  ret⸩

theorem sub32.spec : Implements sub32.prog "sub32" sub32.prototype := by
  asm_exec

@[asm_extern sub32.spec] def sub32 := sub32.prototype

/-- An arithmetic shift: `>>>` on `Int64` is `sar`. -/
def sar1.prototype (x : Int64) : Int64 := x >>> 1

def sar1.prog : Program := ⸨prog|
sar1:
  movq %rdi, %rax
  sarq $1, %rax
  ret⸩

theorem sar1.spec : Implements sar1.prog "sar1" sar1.prototype := by
  asm_exec

@[asm_extern sar1.spec] def sar1 := sar1.prototype

/-- `ISize` is encoded through its sign extension to 64 bits, so, as for `USize`
(`USizeRoutines`), a proof without the premise `System.Platform.numBits = 64` holds at both
platform widths; the routines must mean the same at both. The sign extension itself does. -/
def isizeToInt64.prototype (x : ISize) : Int64 := x.toInt64

def isizeToInt64.prog : Program := ⸨prog|
movq:
  movq %rdi, %rax
  ret⸩

theorem isizeToInt64.spec : Implements isizeToInt64.prog "movq" isizeToInt64.prototype := by
  asm_exec

@[asm_extern isizeToInt64.spec] def isizeToInt64 := isizeToInt64.prototype

/-! ## `Char` -/

def charVal.prototype (c : Char) : UInt32 := c.val

def charVal.prog : Program := ⸨prog|
charval:
  movl %edi, %eax
  ret⸩

theorem charVal.spec : Implements charVal.prog "charval" charVal.prototype := by
  asm_exec

@[asm_extern charVal.spec] def charVal := charVal.prototype

/-! ## Arguments on the stack

Six integer arguments in registers, eight `Float`s in `xmm0`-`xmm7`, and then three on the
stack, in argument order: `x8` at `8(%rsp)`, `a6` at `16(%rsp)` and `a7` (a `UInt8`, whose word
has unspecified upper bits) at `24(%rsp)`. -/

set_option linter.unusedVariables false in
def stackMix.prototype (a0 a1 a2 a3 a4 a5 : UInt64) (x0 x1 x2 x3 x4 x5 x6 x7 x8 : Float)
    (a6 : UInt64) (a7 : UInt8) : UInt64 :=
  a6 + a7.toUInt64

def stackMix.prog : Program := ⸨prog|
stack_mix:
  movq 16(%rsp), %rax
  movq 24(%rsp), %rcx
  movzbl %cl, %ecx
  addq %rcx, %rax
  ret⸩

theorem stackMix.spec :
    Implements (stackArgs := 3) stackMix.prog "stack_mix" stackMix.prototype := by
  asm_exec
  rw [ha7]
  simp only [stackMix.prototype, UInt64.toBitVec_add, UInt8.toBitVec_toUInt64]
  rw [BitVec.add_comm]
  congr 1

@[asm_extern stackMix.spec] def stackMix := stackMix.prototype

end AsmExternTests.Signatures
