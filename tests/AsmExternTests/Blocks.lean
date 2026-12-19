/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExtern

/-! # Block specs: `asm_exec` on `Block` goals, `asm_exec using`, and loops -/

open Kraken.X64 AsmExtern

namespace AsmExternTests.Blocks

/-! ## Blocks in sequence -/

def maxadd.prog : Program := ⸨prog|
maxadd:
  movq %rdi, %rax
  cmpq %rsi, %rdi
  cmovbq %rsi, %rax
.Ladd:
  addq %rdx, %rax
  ret⸩

-- The first block ends at a label; `asm_exec` closes its postcondition.
#guard_msgs (drop info, check all) in
theorem max_blk [Kraken.WellFormedLayout maxadd.prog] :
    Block maxadd.prog "maxadd" [".Ladd"] (fun _ => True)
      (fun _ s s' => Writes s s'
        { s.regs with rax := if s.regs.rdi < s.regs.rsi then s.regs.rsi else s.regs.rdi }) := by
  asm_exec

-- The second block ends at the `ret`, which it does not run.
#guard_msgs (drop info, check all) in
theorem add_blk [Kraken.WellFormedLayout maxadd.prog] :
    Block maxadd.prog ".Ladd" [.ret] (fun _ => True)
      (fun _ s s' => Writes s s' { s.regs with rax := s.regs.rax + s.regs.rdx }) := by
  asm_exec

-- The two blocks, used where control reaches their starts, without running them again.
#guard_msgs (drop info, check all) in
theorem maxadd_blk [Kraken.WellFormedLayout maxadd.prog] :
    Block maxadd.prog "maxadd" [.ret] (fun _ => True)
      (fun _ s s' => s'.regs.rax =
        (if s.regs.rdi < s.regs.rsi then s.regs.rsi else s.regs.rdi) + s.regs.rdx) := by
  asm_exec using max_blk, add_blk

def maxadd.prototype (a b c : UInt64) : UInt64 := (if a < b then b else a) + c

-- A whole routine from its blocks.
#guard_msgs (drop info, check all) in
theorem maxadd.spec : Implements maxadd.prog "maxadd" maxadd.prototype := by
  asm_exec using max_blk, add_blk

-- The same split at directive indices instead of labels (`.idx 4` is the `addq`).
#guard_msgs (drop info, check all) in
theorem max_blk_idx [Kraken.WellFormedLayout maxadd.prog] :
    Block maxadd.prog (.idx 1) [.idx 4] (fun _ => True)
      (fun _ s s' => Writes s s'
        { s.regs with rax := if s.regs.rdi < s.regs.rsi then s.regs.rsi else s.regs.rdi }) := by
  asm_exec

-- A block's postcondition at a `ret` gives the routine's `CallSpec` (`Block.callSpec`); here
-- from the block from the entry, with the frame (`Keeps`).
#guard_msgs (drop info, check all) in
theorem maxadd_keeps [Kraken.WellFormedLayout maxadd.prog] :
    Block maxadd.prog "maxadd" [.ret] (fun _ => True) (fun _ s s' => Keeps s s') := by
  asm_exec using max_blk, add_blk

/-! ## A postcondition that is not `Writes` -/

def add3.prog : Program := ⸨prog|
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
theorem add2_blk [Kraken.WellFormedLayout add3.prog] :
    Block add3.prog "add3" [".Lnext"] (fun _ => True)
      (fun _ s s' => Keeps s s' ∧ s'.regs.rax = s.regs.rdi + s.regs.rsi ∧
        s'.regs.rdx = s.regs.rdx) := by
  asm_exec

def add3.prototype (a b c : UInt64) : UInt64 := a + b + c

-- After the block, the state is its fields, with the equations of the postcondition substituted.
#guard_msgs (drop info, check all) in
theorem add3.spec : Implements add3.prog "add3" add3.prototype := by
  asm_exec using add2_blk

/-! ## The goals it leaves -/

-- A postcondition that `asm_exec` does not close is left over the named values, as an
-- equation of bits.
/-- `rax` is `rdx`, under a name the closers do not unfold. -/
def raxIsRdx (s : MachineData) : Prop := s.regs.rax = s.regs.rdx

#guard_msgs (drop info, check all) in
theorem add_twice [Kraken.WellFormedLayout maxadd.prog] :
    Block maxadd.prog ".Ladd" [.ret] (fun s => raxIsRdx s)
      (fun _ s s' => s'.regs.rax = 2 * s.regs.rdx) := by
  asm_exec
  guard_target = s.regs.rdx.toBitVec + s.regs.rax.toBitVec = 2#64 * s.regs.rdx.toBitVec
  rw [raxIsRdx] at h_pre
  rw [h_pre]
  lia

-- A path that runs a `ret` that is not an exit is an error.
/--
error: asm_exec: a path of the block does not reach one of its exits: it runs a `ret` that is not an exit, or leaves the program.
-/
#guard_msgs (drop info, error) in
example [Kraken.WellFormedLayout maxadd.prog] :
    Block maxadd.prog ".Ladd" [.label "maxadd"] (fun _ => True) (fun _ _ _ => True) := by
  asm_exec

/-! ## A loop, from one iteration -/

def sumTo : Nat → UInt64
  | 0 => 0
  | n + 1 => sumTo n + UInt64.ofNat (n + 1)

def sum.prog : Program := ⸨prog|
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

/-- What the loop computes from a state at its head: the registers at the end, and the vector
registers, which it leaves alone. -/
def SumV (s : MachineData) : Reg64s × RegZmms :=
  ({ s.regs with rax := s.regs.rax + sumTo s.regs.rdi.toNat, rdi := 0 }, s.zmms)

/-- After the loop. -/
def SumPost (s₀ s' : MachineData) : Prop :=
  Writes s₀ s' { s₀.regs with rax := s₀.regs.rax + sumTo s₀.regs.rdi.toNat, rdi := 0 }

-- The loop body, from the head back to it or out of the loop.
#guard_msgs (drop info, check all) in
theorem sum_body [Kraken.WellFormedLayout sum.prog] :
    Block sum.prog ".Lloop" [".Lloop", ".Ldone"] (fun _ => True) (fun e s s' => Keeps s s' ∧
      (e = ".Lloop" → True ∧ s'.regs.rdi.toNat < s.regs.rdi.toNat ∧ SumV s' = SumV s) ∧
      (e ≠ ".Lloop" → s'.regs = (SumV s).1 ∧ s'.zmms = (SumV s).2)) := by
  unfold SumV
  asm_exec
  · have h0 : s.regs.rdi = 0 := UInt64.toBitVec_inj.mp hb₁
    obtain ⟨⟨⟩⟩ := s
    simp_all [sumTo]
  · have hne : s.regs.rdi.toNat ≠ 0 := fun h => hb₁ (BitVec.eq_of_toNat_eq (by simpa using h))
    obtain ⟨n, hn⟩ : ∃ n, s.regs.rdi.toNat = n + 1 := ⟨_, (Nat.succ_pred_eq_of_ne_zero hne).symm⟩
    have h1 : ({ toBitVec := rdi₁ } : UInt64).toNat = n := by
      rw [hrdi₁]; change (s.regs.rdi.toBitVec - 1#64).toNat = n; asm_lia
    rw [h1, hn, sumTo]
    simp only [UInt64.toBitVec_add]
    asm_lia

/-- The loop, from its body (`Block.loop`). -/
theorem sum_loop [Kraken.WellFormedLayout sum.prog] :
    Block sum.prog ".Lloop" [".Ldone"] (fun _ => True) (fun _ s₀ s' => SumPost s₀ s') :=
  (Block.loop (fun s => s.regs.rdi.toNat) SumV (fun _ s' v => s'.regs = v.1 ∧ s'.zmms = v.2)
    sum_body).mono (fun _ h => h) fun _ _ _ _ _ ⟨hk, hr, hz⟩ => ⟨hr, hz, hk.2.2.1, hk.2.2.2⟩

def sum.prototype (n : UInt64) : UInt64 := sumTo n.toNat

-- The routine, with the loop as a block spec.
#guard_msgs (drop info, check all) in
theorem sum.spec : Implements sum.prog "sum" sum.prototype := by
  asm_exec using sum_loop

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
  asm_exec

end AsmExternTests.Blocks
