/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExtern

/-! # Integer instructions with a memory source

`add`, `adc`, `sub`, `sbb`, `and`, `or`, `xor`, `cmp`, `test` and `imul` with a memory source read a
constant (`constOps`, `carryOps`), the stack (`stackOps`) and a borrowed object (`sizeOps`).
`allForms` has every form of the access rule at the widths it admits; the rejections below give the
emitter's reasons. -/

open Kraken.X64 Kraken.X64.Stack AsmExtern

public section

namespace AsmExternTests.AluMem

/-- The constants of `constOps`: four 32-bit words at `.LT`. -/
def table : Program :=
  [.label ".LT", .byteArray ⟨#[0x0f, 0x0f, 0x0f, 0x0f, 0x00, 0x00, 0x00, 0x80,
    0x01, 0x00, 0x00, 0x00, 0x10, 0x00, 0x00, 0x00]⟩]

-- A constant from `L(%rip)`, and from offsets of its address in a register.
asm_extern def constOps (x : UInt32) : UInt32 :=
    ((((x &&& 0x0f0f0f0f) ||| 0x80000000) ^^^ 1) + 16) - 1
  implemented_by (⸨prog|
constOps:
  movl %edi, %eax
  andl .LT(%rip), %eax
  leaq .LT(%rip), %rcx
  orl 4(%rcx), %eax
  xorl 8(%rcx), %eax
  addl 12(%rcx), %eax
  subl 8(%rcx), %eax
  ret
⸩ ++ table) at "constOps"
  proof by
    asm_exec
    have k0 : BitVec.ofInt 32 (Int.ofBytes (List.take 4 (List.drop 0 [15, 15, 15, 15, 0, 0, 0, 128,
      1, 0, 0, 0, 16, 0, 0, 0]))) = 0x0f0f0f0f#32 := by decide
    have k4 : BitVec.ofInt 32 (Int.ofBytes (List.take 4 (List.drop 4 [15, 15, 15, 15, 0, 0, 0, 128,
      1, 0, 0, 0, 16, 0, 0, 0]))) = 0x80000000#32 := by decide
    have k8 : BitVec.ofInt 32 (Int.ofBytes (List.take 4 (List.drop 8 [15, 15, 15, 15, 0, 0, 0, 128,
      1, 0, 0, 0, 16, 0, 0, 0]))) = 1#32 := by decide
    have k12 : BitVec.ofInt 32 (Int.ofBytes (List.take 4 (List.drop 12 [15, 15, 15, 15, 0, 0, 0, 128,
      1, 0, 0, 0, 16, 0, 0, 0]))) = 16#32 := by decide
    rw [k0, k4, k8, k12]
    simp [constOps.prototype]
    ac_rfl


/-- The constants of `carryOps`: the 64-bit words 5 and 3 at `.LC`. -/
def carryTable : Program :=
  [.label ".LC", .byteArray ⟨#[5, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0]⟩]

-- `adc` and `sbb` from constants, each after an `xor` that clears CF.
asm_extern def carryOps (x : UInt64) : UInt64 := x + 5 - 3
  implemented_by (⸨prog|
carryOps:
  movq %rdi, %rax
  leaq .LC(%rip), %rcx
  xorl %edx, %edx
  adcq (%rcx), %rax
  xorl %edx, %edx
  sbbq 8(%rcx), %rax
  ret
⸩ ++ carryTable) at "carryOps"
  proof by
    asm_exec
    have k0 : BitVec.ofInt 64 (Int.ofBytes (List.take 8 (List.drop 0
      [5, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0]))) = 5#64 := by decide
    have k8 : BitVec.ofInt 64 (Int.ofBytes (List.take 8 (List.drop 8
      [5, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0]))) = 3#64 := by decide
    rw [k0, k8]
    simp [carryOps.prototype, BitVec.add_comm]


-- Eight integer arguments, the last two on the stack: `cmp`, `imul`, `add` and `xor` read them,
-- and a red-zone slot written by the routine.
asm_extern def stackOps (a0 a1 _a2 _a3 _a4 _a5 a6 a7 : UInt64) : UInt64 :=
    if a1 < a6 then a0 * a6 + a7 else (a0 ^^^ a7) * 5
  implemented_by ⸨prog|
stackOps:
  movq %rdi, -8(%rsp)
  cmpq 8(%rsp), %rsi
  jae .Lge
  imulq 8(%rsp), %rdi
  addq 16(%rsp), %rdi
  movq %rdi, %rax
  ret
.Lge:
  movq 16(%rsp), %rax
  xorq -8(%rsp), %rax
  imulq $5, %rax, %rax
  ret
⸩ at "stackOps" (stack := 8)
  proof by
    asm_exec
    all_goals
      simp only [BitVec.unsigned, AsmExtern.Exec.borrow_eq, Bool.not_eq_true', decide_eq_false_iff_not]
        at hb₁
      subst_vars
      simp_all [stackOps.prototype, UInt64.lt_iff_toBitVec_lt]
    · rw [ite_eq_right (BitVec.not_lt.mpr hb₁)]
      simp [BitVec.xor_comm]
    · exact BitVec.add_comm _ _


-- The size field of a borrowed `ByteArray`, read by `imul`, `test` and `add`.
asm_extern def sizeOps (b : @& ByteArray) : UInt64 :=
    if b.size % 2 = 1 then 3 * b.size.toUInt64 else b.size.toUInt64 + b.size.toUInt64
  implemented_by ⸨prog|
sizeOps:
  imulq $3, 8(%rdi), %rax
  testq $1, 8(%rdi)
  jne .Ldone
  movq 8(%rdi), %rax
  addq 8(%rdi), %rax
.Ldone:
  ret
⸩ at "sizeOps"
  proof by
    asm_exec
    have hodd : (BitVec.ofNat 64 b.size &&& 1#64 = 0#64) ↔ ¬b.size % 2 = 1 := by
      rw [← BitVec.toNat_inj]
      simp [Nat.and_one_is_mod, Nat.mod_mod_of_dvd]
    simp only [hodd, sizeOps.prototype]
    have e : (UInt64.ofNat b.size).toBitVec = BitVec.ofNat 64 b.size := rfl
    by_cases h : b.size % 2 = 1 <;> simp [h, e, BitVec.mul_comm]


/-! ## Every form -/

/-- Each integer row with a memory source: `add`, `adc`, `sub`, `sbb`, `and`, `or` and `xor` into a
register;
`cmp` with the memory operand on either side and `test` with it as the destination, against a
register or an immediate; two- and three-operand `imul`. The operands are a constant, the
reservation, a stack argument, and indexed addresses at widths 8, 16, 32 and 64. -/
def allForms : Program := ⸨prog|
f:
  movq %rdi, -8(%rsp)
  addb (%rdi), %al
  subw 2(%rdi), %cx
  andl 4(%rdi,%rsi,4), %edx
  orq -8(%rsp), %r8
  xorq .LT(%rip), %r11
  addq 8(%rsp), %rax
  adcq (%rdi), %rax
  adcb 1(%rdi), %cl
  sbbl 4(%rdi,%rsi,4), %edx
  sbbw .LT(%rip), %cx
  adcq 16(%rsp), %r8
  sbbq -8(%rsp), %r9
  cmpq (%rdi), %rax
  cmpl %eax, (%rdi)
  cmpb $2, 28(%rdi)
  cmpw $62, 42(%rdi)
  testq %rax, (%rdi)
  testb $1, 16(%rsp)
  imulw (%rdi), %ax
  imull 4(%rdi), %r9d
  imulq 8(%rsp), %rax
  imulq $7, 8(%rsp), %r10
  imulw $3, (%rdi), %cx
  ret
.LT:⸩ ++ [.byteArray ⟨#[1, 2, 3, 4, 5, 6, 7, 8]⟩]

theorem allForms_admits : Profile.admits allForms "f" [] 8 2 = true := by decide +kernel

/-! ## Rejections -/

/-- `test` with the memory operand as its source. -/
def testSrc : Program := ⸨prog| f: testq (%rdi), %rax; ret⸩

/-- `adc` and `sbb` into memory (read-modify-write). -/
def adcRmw : Program := ⸨prog| f: adcq %rax, (%rdi); ret⸩
def sbbRmw : Program := ⸨prog| f: sbbl $1, -8(%rsp); ret⸩

/-- A load into `rsp`. -/
def rspDst : Program := ⸨prog| f: addq 8(%rsp), %rsp; ret⸩

/-- A load past the stack arguments. -/
def pastArgs : Program := ⸨prog| f: addq 24(%rsp), %rax; ret⸩

/-- A load below the reservation. -/
def belowRes : Program := ⸨prog| f: cmpq -16(%rsp), %rax; ret⸩

/-- An 8-byte load of a 4-byte constant. -/
def pastConst : Program :=
  ⸨prog| f: addq .LT(%rip), %rax; ret; .LT:⸩ ++ [.byteArray ⟨#[1, 2, 3, 4]⟩]

/-- A memory destination (read-modify-write). -/
def rmw : Program := ⸨prog| f: addq %rax, -8(%rsp); ret⸩

theorem rejected :
    [testSrc, adcRmw, sbbRmw, rspDst, pastArgs, belowRes, pastConst, rmw].all
      (fun p => !Profile.admits p "f" [] 8 1) = true := by decide +kernel

/-- The emitter's reasons, which `@[asm_extern]` reports. -/
def reason (p : Program) (stack args : Nat) : String :=
  match Emit.admitProgram p "f" [] stack args with
  | .error m => m
  | .ok _ => "admitted"

/-- info: "admitted" -/
#guard_msgs in
#eval reason allForms 8 2

/-- info: "directive 1: `test` with a memory operand takes it as its destination (`test %reg, mem`)" -/
#guard_msgs in
#eval reason testSrc 0 0

/-- info: "directive 1: memory destinations are not allowed" -/
#guard_msgs in
#eval reason adcRmw 0 0

/-- info: "directive 1: memory destinations are not allowed" -/
#guard_msgs in
#eval reason sbbRmw 8 0

/-- info: "directive 1: `add` of `rsp` takes an integer immediate" -/
#guard_msgs in
#eval reason rspDst 0 1

/-- info: "directive 1: the 8-byte stack load at 24(%rsp), with `rsp` at the entry `rsp`, lies at entry offset 24, outside the reservation [0, 0) and the stack arguments [8, 16)" -/
#guard_msgs in
#eval reason pastArgs 0 1

/-- info: "directive 1: the 8-byte stack load at -16(%rsp), with `rsp` at the entry `rsp`, lies at entry offset -16, outside the reservation [-8, 0) and the stack arguments [8, 8)" -/
#guard_msgs in
#eval reason belowRes 8 0

/-- info: "directive 1: the 8-byte load at label `.LT` does not lie inside the constants" -/
#guard_msgs in
#eval reason pastConst 0 0

/-- info: "directive 1: memory destinations are not allowed" -/
#guard_msgs in
#eval reason rmw 8 0

end AsmExternTests.AluMem
