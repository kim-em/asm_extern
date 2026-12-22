/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExtern

/-! # `asm_exec` on checked blocks: stores, and a loop that stores

On a goal `BlockC rd wr p start exits P Q`, `asm_exec` checks each data request against the spans
`rd` and `wr`, and runs a store to the bytes of a separating fact of the precondition. A load
after a store at the same offset and width reads the stored value (`st_blk`).

The worked example is `copy`, which copies `n` limbs from `x` (`rsi`) to `r` (`rdi`). An
iteration of its loop is a checked block by `asm_exec` (`copy_body`), the loop is
`BlockC.loopMem` of it (`copy_loop`), and with the block from the entry (`copy_entry`) it gives a
`CallSpecC` whose read span is `x`'s limbs and the return slot and whose write span is exactly
`r`'s limbs (`copy_spec`). With a write span one limb short, the same proof of the iteration
fails, at the span condition of the store of the last limb. -/

open Kraken.X64 Kraken.X64.Stack Kraken.Stack AsmExtern

namespace AsmExternTests.CheckedExec

/-! ## A store, then a load -/

/-- Stores `rax` at offset 8 of the 16 bytes at `rdi`, and loads it back into `rcx`. -/
def st.prog : Program := ⸨prog|
f:
  movq %rax, 8(%rdi)
  movq 8(%rdi), %rcx
.Lend:
  ret⸩

-- The load reads the stored value; the store and the load lie in the write span.
#guard_msgs (drop info, check all) in
theorem st_blk [Kraken.WellFormedLayout st.prog] (r : BitVec 64) (bs : List UInt8)
    (R : Mem 64 → Prop) :
    BlockC (fun _ => False) (Region r 16) st.prog "f" [".Lend"]
      (fun s => s.regs.rdi.toBitVec = r ∧ bs.length = 16 ∧
        (Eq (bs.At s.regs.rdi.toBitVec) ⋆ R) s.dmem)
      (fun _ s s' => KeepsOut (Region r 16) s s' ∧ s'.regs.rcx = s.regs.rax) := by
  asm_exec

/-! ## A limb copy -/

/-- Copies the `rdx` limbs at `rsi` to `rdi`. -/
def copy.prog : Program := ⸨prog|
copy:
  xorl %ecx, %ecx
.Lloop:
  cmpq %rdx, %rcx
  je .Ldone
  movq (%rsi,%rcx,8), %rax
  movq %rax, (%rdi,%rcx,8)
  incq %rcx
  jmp .Lloop
.Ldone:
  ret⸩

theorem copy_admits : Profile.admits copy.prog "copy" [] 0 0 true = true := by decide +kernel

/-- The read span: `x`'s `n` limbs, and the return slot at `sp`. -/
abbrev rdS (x : BitVec 64) (n : Nat) (sp : BitVec 64) : BitVec 64 → Prop :=
  fun a => Region x (8 * n) a ∨ Region sp 8 a

/-- The write span: `r`'s `n` limbs. -/
abbrev wrS (r : BitVec 64) (n : Nat) : BitVec 64 → Prop := Region r (8 * n)

/-- At the head of the loop: `rcx` limbs copied. The frame `F` holds the rest of memory. -/
def Inv (r x : BitVec 64) (n : Nat) (xb rb : List UInt8) (F : Mem 64 → Prop) (s : MachineData) :
    Prop :=
  s.regs.rdi.toBitVec = r ∧ s.regs.rsi.toBitVec = x ∧ s.regs.rdx.toNat = n ∧
    s.regs.rcx.toNat ≤ n ∧
    (Eq ((xb.take (8 * s.regs.rcx.toNat) ++ rb.drop (8 * s.regs.rcx.toNat)).At
      s.regs.rdi.toBitVec) ⋆ Eq (xb.At s.regs.rsi.toBitVec) ⋆ F) s.dmem

/-- A limb read and written back, as its bytes. -/
theorem toBytes_word {bs : List UInt8} (h : bs.length = 8) :
    Int.toBytes 8 (BitVec.ofInt 64 (Int.ofBytes bs)).toInt = bs := by
  rw [BitVec.toInt_ofInt]
  exact Int.toBytes_bmod_ofBytes 8 bs h

/-- The bytes of `r` after the store of limb `i` of `x`, with limbs `[0, i)` already copied. -/
theorem copy_bytes {n i : Nat} (xb rb : List UInt8) (hx : xb.length = 8 * n) (hi : i < n) :
    (xb.take (8 * i) ++ rb.drop (8 * i)).take (8 * i) ++
        (Int.toBytes 8 (BitVec.ofInt 64 (Int.ofBytes ((xb.drop (8 * i)).take 8))).toInt ++
          (xb.take (8 * i) ++ rb.drop (8 * i)).drop (8 * i + 8)) =
      xb.take (8 * (i + 1)) ++ rb.drop (8 * (i + 1)) := by
  have hl : (xb.take (8 * i)).length = 8 * i := by simp only [List.length_take]; lia
  have h8 : ((xb.drop (8 * i)).take 8).length = 8 := by
    simp only [List.length_take, List.length_drop]; lia
  have hd : (xb.take (8 * i) ++ rb.drop (8 * i)).drop (8 * i + 8) = rb.drop (8 * (i + 1)) := by
    rw [List.drop_append, List.drop_eq_nil_of_le (by rw [hl]; lia), List.nil_append,
      hl, List.drop_drop]
    congr 1
    lia
  rw [List.take_left' hl, toBytes_word h8, hd, show 8 * (i + 1) = 8 * i + 8 by lia, List.take_add,
    List.append_assoc]

set_option hygiene false in
/-- The goals that `asm_exec` leaves for an iteration of the loop, after it has checked each load
and store against the spans: the bytes of `r` on the way back to the head and at the exit. A
macro, so that the tests with a short write span below run exactly this proof. -/
local macro "copy_body_post" : tactic => `(tactic| (
  · have hi : s.regs.rcx.toNat < n := by asm_lia
    have h1 : ({ toBitVec := rcx₁ } : UInt64).toNat = s.regs.rcx.toNat + 1 := by
      rw [hrcx₁]; change (s.regs.rcx.toBitVec + 1#64).toNat = _; asm_lia
    rw [h1, ← copy_bytes xb rb hx hi]
    exact h_pre₅
  · have hc : 8 * s.regs.rcx.toNat = xb.length := by asm_lia
    rw [← h_pre₁, ← h_pre₂]
    rwa [hc, List.take_length, List.drop_eq_nil_of_le (by lia), List.append_nil] at h_pre₅))

-- An iteration of the loop.
#guard_msgs (drop info, check all) in
theorem copy_body [Kraken.WellFormedLayout copy.prog] (r x sp : BitVec 64) (n : Nat)
    (xb rb : List UInt8) (F : Mem 64 → Prop) (hx : xb.length = 8 * n) (hr : rb.length = 8 * n)
    (hn : 8 * n < 2 ^ 64) :
    BlockC (rdS x n sp) (wrS r n) copy.prog ".Lloop" [.label ".Lloop", .ret] (Inv r x n xb rb F)
      (fun e s s' => KeepsOut (wrS r n) s s' ∧
        (e = ".Lloop" → Inv r x n xb rb F s' ∧
          n - s'.regs.rcx.toNat < n - s.regs.rcx.toNat ∧ () = ()) ∧
        (e ≠ ".Lloop" → (Eq (xb.At r) ⋆ Eq (xb.At x) ⋆ F) s'.dmem)) := by
  unfold Inv
  asm_exec
  copy_body_post

/-- With a write span one limb short of `r`, the same proof fails: the store of the last limb
leaves its span condition, `(rcx * 8).toNat + 8 ≤ 8 * n - 8`, as a goal tagged `span`, which
does not hold when `rcx = n - 1`. -/
example : True := by
  fail_if_success
    have : ∀ [Kraken.WellFormedLayout copy.prog] (r x sp : BitVec 64) (n : Nat)
        (xb rb : List UInt8) (F : Mem 64 → Prop), xb.length = 8 * n → rb.length = 8 * n →
        8 * n < 2 ^ 64 →
        BlockC (rdS x n sp) (Region r (8 * n - 8)) copy.prog ".Lloop" [.label ".Lloop", .ret]
          (Inv r x n xb rb F)
          (fun e s s' => KeepsOut (Region r (8 * n - 8)) s s' ∧
            (e = ".Lloop" → Inv r x n xb rb F s' ∧
              n - s'.regs.rcx.toNat < n - s.regs.rcx.toNat ∧ () = ()) ∧
            (e ≠ ".Lloop" → (Eq (xb.At r) ⋆ Eq (xb.At x) ⋆ F) s'.dmem)) := by
      intro _ r x sp n xb rb F hx hr hn
      unfold Inv
      asm_exec
      copy_body_post
  trivial

/-- With the short write span and a hypothesis that each limb store fits in it (false for
`n > 0`), the same proof goes through once the `span` goal is closed from it: the span
condition of the last store is what fails above. -/
example [Kraken.WellFormedLayout copy.prog] (r x sp : BitVec 64) (n : Nat)
    (xb rb : List UInt8) (F : Mem 64 → Prop) (hx : xb.length = 8 * n) (hr : rb.length = 8 * n)
    (hn : 8 * n < 2 ^ 64) (hfit : ∀ i < n, 8 * i + 8 ≤ 8 * n - 8) :
    BlockC (rdS x n sp) (Region r (8 * n - 8)) copy.prog ".Lloop" [.label ".Lloop", .ret]
      (Inv r x n xb rb F)
      (fun e s s' => KeepsOut (Region r (8 * n - 8)) s s' ∧
        (e = ".Lloop" → Inv r x n xb rb F s' ∧
          n - s'.regs.rcx.toNat < n - s.regs.rcx.toNat ∧ () = ()) ∧
        (e ≠ ".Lloop" → (Eq (xb.At r) ⋆ Eq (xb.At x) ⋆ F) s'.dmem)) := by
  unfold Inv
  asm_exec
  case span =>
    guard_target =ₛ (s.regs.rcx.toBitVec * 8#64).toNat + 8 ≤ 8 * n - 8
    have := hfit s.regs.rcx.toNat (by asm_lia)
    asm_lia
  copy_body_post

/-- The loop, from one iteration (`BlockC.loopMem`). -/
theorem copy_loop [Kraken.WellFormedLayout copy.prog] (r x sp : BitVec 64) (n : Nat)
    (xb rb : List UInt8) (F : Mem 64 → Prop) (hx : xb.length = 8 * n) (hr : rb.length = 8 * n)
    (hn : 8 * n < 2 ^ 64) :
    BlockC (rdS x n sp) (wrS r n) copy.prog ".Lloop" [.ret] (Inv r x n xb rb F)
      (fun _ s₀ s' => KeepsOut (wrS r n) s₀ s' ∧ (Eq (xb.At r) ⋆ Eq (xb.At x) ⋆ F) s'.dmem) :=
  BlockC.loopMem (fun s => n - s.regs.rcx.toNat) (fun _ => ())
    (fun _ s' _ => (Eq (xb.At r) ⋆ Eq (xb.At x) ⋆ F) s'.dmem)
    (copy_body r x sp n xb rb F hx hr hn)

-- From the entry to the loop.
#guard_msgs (drop info, check all) in
theorem copy_entry [Kraken.WellFormedLayout copy.prog] (r x sp : BitVec 64) (n : Nat)
    (xb rb : List UInt8) (F : Mem 64 → Prop) :
    BlockC (rdS x n sp) (wrS r n) copy.prog "copy" [".Lloop"]
      (fun s => s.regs.rdi.toBitVec = r ∧ s.regs.rsi.toBitVec = x ∧ s.regs.rdx.toNat = n ∧
        (Eq (rb.At s.regs.rdi.toBitVec) ⋆ Eq (xb.At s.regs.rsi.toBitVec) ⋆ F) s.dmem)
      (fun _ s s' => KeepsOut (wrS r n) s s' ∧ Inv r x n xb rb F s') := by
  unfold Inv
  asm_exec

/-- The routine: it reads only `x`'s `n` limbs and its return slot, writes only `r`'s `n` limbs,
and returns with `r` holding the bytes of `x`. -/
theorem copy_spec [Kraken.WellFormedLayout copy.prog] (r x : BitVec 64) (n : Nat)
    (xb rb : List UInt8) (R : Mem 64 → Prop) (ra : Int64) (hx : xb.length = 8 * n)
    (hr : rb.length = 8 * n) (hn : 8 * n < 2 ^ 64) :
    CallSpecC copy.prog "copy" ra (fun t => (rdS x n t.regs.rsp.toBitVec, wrS r n))
      (fun t => t.regs.rdi.toBitVec = r ∧ t.regs.rsi.toBitVec = x ∧ t.regs.rdx.toNat = n ∧
        t.df = false ∧ (Eq (rb.At r) ⋆ Eq (xb.At x) ⋆
          (RetCell ra t.regs.rsp.toBitVec ⋆ (Reserve 0 t.regs.rsp.toBitVec ⋆ R))) t.dmem)
      (fun t s => SysV.Ret 0 (Eq (xb.At r) ⋆ Eq (xb.At x) ⋆ R) ra t s ∧ True) := by
  refine BlockC.callSpec (spans := fun t => (rdS x n t.regs.rsp.toBitVec, wrS r n))
    (R' := fun _ => Eq (xb.At r) ⋆ Eq (xb.At x) ⋆ R) (G := fun _ _ => True) (k := 0) (by decide)
    (fun t ht => ?_) (fun t ht => ht.2.2.2.1)
    (fun t _ i hi => Or.inl (Or.inr ((region_add_iff _ (by decide) (by lia)).mpr hi))) _
  obtain ⟨h1, h2, h3, -, hm⟩ := ht
  let F := RetCell ra t.regs.rsp.toBitVec ⋆ (Reserve 0 t.regs.rsp.toBitVec ⋆ R)
  refine ((copy_entry r x t.regs.rsp.toBitVec n xb rb F).seq
    (copy_loop r x t.regs.rsp.toBitVec n xb rb F hx hr hn) fun _ _ _ h => h.2).mono
    (fun s hs => ?_) ?_
  · subst hs
    exact ⟨h1, h2, h3, h1 ▸ h2 ▸ hm⟩
  rintro e - s s' rfl ⟨s₁, ⟨hk₁, -⟩, hk₂, hm₂⟩
  obtain ⟨hsp, hsaved, hdf, -⟩ := hk₁.trans hk₂
  refine ⟨hsp, hsaved, hdf, ?_, fun _ _ _ _ => trivial⟩
  have he : (Eq (xb.At r) ⋆ Eq (xb.At x) ⋆
      (RetCell ra s.regs.rsp.toBitVec ⋆ (Reserve 0 s.regs.rsp.toBitVec ⋆ R))) =
      (RetCell ra s.regs.rsp.toBitVec ⋆ (Reserve 0 s.regs.rsp.toBitVec ⋆
        (Eq (xb.At r) ⋆ Eq (xb.At x) ⋆ R))) := by ac_rfl
  exact he ▸ hm₂

end AsmExternTests.CheckedExec
