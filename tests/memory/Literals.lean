/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import AsmExtern

/-! Arithmetic with 64-bit literals through `asm_exec` and its closers, which `run.sh` checks stay
within the memory budget. Two things put such a literal in front of the kernel in unary:

- `BitVec.toNat_add`, `BitVec.toNat_sub` and `BitVec.toNat_mul` are `@[defeq]` lemmas. Used by
  `simp` on a term with a large literal, they leave the kernel a definitional check that unfolds
  the arithmetic on the literal. The cleanup does not use them.
- A named value `x + c` with `c` a literal: a later step's definitional check can put it in weak
  head normal form, and `Nat.add` recurses on its second argument. `asm_exec` writes such values
  as `c + x` (`addk`, `addr`). -/

open Kraken.X64 AsmExtern

def mulk.prog : Program := ⸨prog|
mulk:
  movabsq $0x100000001b3, %rax
  imulq %rdi, %rax
  ret⸩

def mulk.prototype (x : UInt64) : UInt64 := x * 0x100000001b3

theorem mulk.spec : Implements mulk.prog "mulk" mulk.prototype := by
  asm_exec
  all_goals asm_close

def addk.prog : Program := ⸨prog|
addk:
  movabsq $0xcbf29ce484222325, %rax
  addq %rdi, %rax
  ret⸩

def addk.prototype (x : UInt64) : UInt64 := 0xcbf29ce484222325 + x

theorem addk.spec : Implements addk.prog "addk" addk.prototype := by
  asm_exec
  all_goals asm_close

def addr.prog : Program := ⸨prog|
addr:
  movabsq $0xcbf29ce484222325, %rax
  addq %rdi, %rax
  movq %rax, %rcx
  addq %rcx, %rax
  ret⸩

def addr.prototype (x : UInt64) : UInt64 := (x + 0xcbf29ce484222325) + (x + 0xcbf29ce484222325)

theorem addr.spec : Implements addr.prog "addr" addr.prototype := by
  asm_exec
  all_goals asm_close

def subk.prog : Program := ⸨prog|
subk:
  movq %rdi, %rax
  movabsq $0xcbf29ce484222325, %rcx
  subq %rcx, %rax
  ret⸩

def subk.prototype (x : UInt64) : UInt64 := x - 0xcbf29ce484222325

theorem subk.spec : Implements subk.prog "subk" subk.prototype := by
  asm_exec
  all_goals asm_close

/-- A literal comparison closed by `asm_close`: the condition from the hypothesis, by `asm_ite`. -/
example (x : UInt64) (h : x.toNat < 0xcbf29ce484222325) :
    (if x.toNat < 0xcbf29ce484222325 then x * 0x100000001b3 else x - 0xcbf29ce484222325) =
      x * 0x100000001b3 := by
  asm_close
