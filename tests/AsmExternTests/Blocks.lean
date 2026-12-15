/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExtern

/-! # Block specs: `asm_vcgen` on `Block` goals, `asm_vcgen using`, and loops -/

open Kraken.X64 AsmExtern

namespace AsmExternTests.Blocks

/-! ## Blocks in sequence -/

def maxAddProg : Program := ⸨prog|
maxadd:
  movq %rdi, %rax
  cmpq %rsi, %rdi
  cmovbq %rsi, %rax
.Ladd:
  addq %rdx, %rax
  ret⸩

-- The first block ends at a label; `asm_vcgen` closes its postcondition.
#guard_msgs (drop info, check all) in
theorem max_blk [Kraken.WellFormedLayout maxAddProg] :
    Block maxAddProg "maxadd" [".Ladd"] (fun _ => True)
      (fun _ s s' => Writes s s'
        { s.regs with rax := if s.regs.rdi < s.regs.rsi then s.regs.rsi else s.regs.rdi }) := by
  asm_vcgen

-- The second block ends at the `ret`, which it does not run.
#guard_msgs (drop info, check all) in
theorem add_blk [Kraken.WellFormedLayout maxAddProg] :
    Block maxAddProg ".Ladd" [.ret] (fun _ => True)
      (fun _ s s' => Writes s s' { s.regs with rax := s.regs.rax + s.regs.rdx }) := by
  asm_vcgen

-- The two blocks, used where control reaches their starts, without running them again.
#guard_msgs (drop info, check all) in
theorem maxadd_blk [Kraken.WellFormedLayout maxAddProg] :
    Block maxAddProg "maxadd" [.ret] (fun _ => True)
      (fun _ s s' => s'.regs.rax =
        (if s.regs.rdi < s.regs.rsi then s.regs.rsi else s.regs.rdi) + s.regs.rdx) := by
  asm_vcgen using max_blk, add_blk

def maxadd_prototype (a b c : UInt64) : UInt64 := (if a < b then b else a) + c

-- A whole routine from its blocks.
#guard_msgs (drop info, check all) in
theorem maxadd_spec : Implements maxAddProg "maxadd" maxadd_prototype := by
  asm_vcgen using max_blk, add_blk

-- The same split at directive indices instead of labels (`.idx 4` is the `addq`).
#guard_msgs (drop info, check all) in
theorem max_blk_idx [Kraken.WellFormedLayout maxAddProg] :
    Block maxAddProg (.idx 1) [.idx 4] (fun _ => True)
      (fun _ s s' => Writes s s'
        { s.regs with rax := if s.regs.rdi < s.regs.rsi then s.regs.rsi else s.regs.rdi }) := by
  asm_vcgen

-- A block's postcondition at a `ret` gives the routine's `CallSpec` (`Block.callSpec`); here
-- from the block from the entry, with the frame (`Keeps`).
#guard_msgs (drop info, check all) in
theorem maxadd_keeps [Kraken.WellFormedLayout maxAddProg] :
    Block maxAddProg "maxadd" [.ret] (fun _ => True) (fun _ s s' => Keeps s s') := by
  asm_vcgen using max_blk, add_blk

/-! ## A postcondition that is not `Writes` -/

def addProg : Program := ⸨prog|
add3:
  movq %rdi, %rax
  movq %rsi, %r10
  addq %r10, %rax
.Lnext:
  addq %rdx, %rax
  ret⸩

-- The block says what it does to `rax` and `rdx`, and that it keeps the frame; it leaves `r10`
-- unspecified.
#guard_msgs (drop info, check all) in
theorem add2_blk [Kraken.WellFormedLayout addProg] :
    Block addProg "add3" [".Lnext"] (fun _ => True)
      (fun _ s s' => Keeps s s' ∧ s'.regs.rax = s.regs.rdi + s.regs.rsi ∧
        s'.regs.rdx = s.regs.rdx) := by
  asm_vcgen

def add3_prototype (a b c : UInt64) : UInt64 := a + b + c

-- After the block, the state is its fields, with the equations of the postcondition substituted.
#guard_msgs (drop info, check all) in
theorem add3_spec : Implements addProg "add3" add3_prototype := by
  asm_vcgen using add2_blk

/-! ## The goals it leaves -/

-- A postcondition that `asm_vcgen` does not close is left over the named values, as an
-- equation of bits.
#guard_msgs (drop info, check all) in
theorem add_twice [Kraken.WellFormedLayout maxAddProg] :
    Block maxAddProg ".Ladd" [.ret] (fun s => s.regs.rax = s.regs.rdx)
      (fun _ s s' => s'.regs.rax = 2 * s.regs.rdx) := by
  asm_vcgen
  guard_target = s.regs.rdx.toBitVec + s.regs.rax.toBitVec = 2#64 * s.regs.rdx.toBitVec
  rw [h_pre]
  bv_omega

-- A path that runs a `ret` that is not an exit is an error.
/--
error: asm_vcgen: a path of the block does not reach one of its exits: it runs a `ret` that is not an exit, or leaves the program.
-/
#guard_msgs (drop info, error) in
example [Kraken.WellFormedLayout maxAddProg] :
    Block maxAddProg ".Ladd" [.label "maxadd"] (fun _ => True) (fun _ _ _ => True) := by
  asm_vcgen

/-! ## A loop, by an invariant -/

def sumTo : Nat → UInt64
  | 0 => 0
  | n + 1 => sumTo n + UInt64.ofNat (n + 1)

def sumProg : Program := ⸨prog|
sum:
  xorl %eax, %eax
.Lloop:
  testq %rdi, %rdi
  je .Ldone
  addq %rdi, %rax
  decq %rdi
  jmp .Lloop
.Ldone:
  ret⸩

/-- At the loop head with `a` iterations to go, from the state `s₀` at the first visit. -/
def SumInv (s₀ : MachineData) (a : Nat) (s : MachineData) : Prop :=
  a ≤ s₀.regs.rdi.toNat ∧
  Writes s₀ s { s₀.regs with rax := s₀.regs.rax + (sumTo s₀.regs.rdi.toNat - sumTo a), rdi := UInt64.ofNat a }

/-- After the loop. -/
def SumPost (s₀ s' : MachineData) : Prop :=
  Writes s₀ s' { s₀.regs with rax := s₀.regs.rax + sumTo s₀.regs.rdi.toNat, rdi := 0 }

-- The loop body, from the head back to it or out of the loop.
#guard_msgs (drop info, check all) in
theorem sum_body [Kraken.WellFormedLayout sumProg] (s₀ : MachineData) (a : Nat) :
    Block sumProg ".Lloop" [".Lloop", ".Ldone"] (SumInv s₀ a)
      (fun e _ s' => (e = ".Lloop" ∧ ∃ a', a' < a ∧ SumInv s₀ a' s') ∨
        (e ∈ [Exit.label ".Ldone"] ∧ SumPost s₀ s')) := by
  unfold SumInv SumPost
  asm_vcgen
  · have hlt := s₀.regs.rdi.toNat_lt
    have : a = 0 := by
      rw [← UInt64.toBitVec_ofNat 0, UInt64.toBitVec_inj, UInt64.ofNat_eq_iff_mod_eq_toNat] at hb₁
      simp at hb₁
      omega
    subst this
    simp [sumTo]
  · have ha : a ≠ 0 := by rintro rfl; exact hb₁ rfl
    obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
    refine ⟨b, by omega, by omega, ?_, ?_⟩
    · simp only [sumTo, UInt64.toBitVec_add]
      bv_omega
    · rw [← UInt64.toBitVec_ofNat 1, ← UInt64.toBitVec_sub, UInt64.toBitVec_inj, UInt64.ofNat_add]
      simp

/-- The loop, from its body (`Block.loop`). -/
theorem sum_loop [Kraken.WellFormedLayout sumProg] :
    Block sumProg ".Lloop" [".Ldone"] (fun _ => True) (fun _ s₀ s' => SumPost s₀ s') :=
  Block.loop SumInv (· < ·) Nat.lt_wfRel.wf
    (fun s _ => ⟨s.regs.rdi.toNat, Nat.le_refl _, by simp [Writes]⟩) sum_body

def sum_prototype (n : UInt64) : UInt64 := sumTo n.toNat

-- The routine, with the loop as a block spec.
#guard_msgs (drop info, check all) in
theorem sum_spec : Implements sumProg "sum" sum_prototype := by
  asm_vcgen using sum_loop

/-! ## Loads from the constants -/

def constProg : Program := ⸨prog|
second:
  leaq .LT(%rip), %rcx
  movl 4(%rcx), %eax
.Lend:
  ret
.LT:
⸩ ++ ([.byteArray ⟨#[0xff, 0xff, 0xff, 0xff, 10, 0, 0, 0]⟩] : Program)

-- A precondition `(Consts p ⋆ R) s.dmem`: loads from the constants read their bytes.
#guard_msgs (drop info, check all) in
theorem second_blk [Kraken.WellFormedLayout constProg] (R : Mem 64 → Prop) :
    Block constProg "second" [".Lend"] (fun s => (Consts constProg ⋆ R) s.dmem)
      (fun _ _ s' => s'.regs.rax.toUInt32 = 10) := by
  asm_vcgen

end AsmExternTests.Blocks
