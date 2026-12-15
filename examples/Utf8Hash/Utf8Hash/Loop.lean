/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import Utf8Hash.Blocks

/-!
# The blocks composed

One character from `.Lone` (`dec_blk`), one iteration from `.Lloop` (`iter_blk`), each by
`asm_exec using` the block specs of `Utf8Hash.Blocks`, and the loop (`loop_blk`) by
`Block.loop`.
-/

open Kraken.X64 AsmExtern

theorem Utf8.mk_toNat (x : BitVec 64) : ({ toBitVec := x } : UInt64).toNat = x.toNat := rfl

/-- The goals of the blocks that compose others: the facts the inner blocks give, as `Nat`
comparisons, and the model functions with the branches they decide. -/
macro "compose_close" : tactic => `(tactic| (
  simp (config := { failIfUnchanged := false }) (disch := lia) only [UInt32.lt_iff_toNat_lt,
    UInt32.le_iff_toNat_le, UInt32.reduceToNat, BitVec.lt_def, UInt64.toNat_toBitVec,
    Utf8.byte_toBitVec, UInt32.toNat_toBitVec, BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow,
    Utf8.add_toNat, Utf8.mk_toNat] at *
  all_goals simp (config := { failIfUnchanged := false }) (disch := lia) only [Utf8.decode,
    Utf8.width, ite_eq_left, ite_eq_right, UInt64.toNat_add, UInt64.reduceToNat, Nat.reduceMod,
    UInt32.lt_iff_toNat_lt, UInt32.le_iff_toNat_le, UInt32.reduceToNat]
  all_goals first | assumption | lia | (simp_all; done)))

namespace Utf8

/-! The loop, one iteration at a time. -/

theorem loop_done {bs : List UInt8} {p h : UInt64} {i : Nat} (hl : bs.length ≤ i) :
    loop bs p i h = h := by
  rw [loop, ite_eq_left hl]

theorem loop_fast {bs : List UInt8} {p h : UInt64} {i : Nat} (hf : fast bs i = true) :
    loop bs p i h = loop bs p (i + 16) (hash8 bs (i + 8) p (hash8 bs i p h)) := by
  have hl : ¬ bs.length ≤ i := by simp [fast] at hf; lia
  rw [loop, ite_eq_right hl, ite_eq_left hf]

theorem loop_mix {bs : List UInt8} {p h : UInt64} {i : Nat} {c : UInt32} (hl : i < bs.length)
    (hf : fast bs i = false) (hc : decode bs i = some c) :
    loop bs p i h = loop bs p (i + width (byte bs i)) (mixp p h c) := by
  rw [loop, ite_eq_right (by lia), ite_eq_right (by simp [hf])]
  split <;> simp_all

theorem loop_bad {bs : List UInt8} {p h : UInt64} {i : Nat} (hl : i < bs.length)
    (hf : fast bs i = false) (hc : decode bs i = none) : loop bs p i h = 0 := by
  rw [loop, ite_eq_right (by lia), ite_eq_right (by simp [hf])]
  split <;> simp_all

theorem decode_le {bs : List UInt8} {i : Nat} {c : UInt32} (hl : i < bs.length)
    (h : decode bs i = some c) : i + width (byte bs i) ≤ bs.length := by
  simp only [decode, two, three, four] at h
  simp only [width]
  repeat' split at h
  all_goals first | (simp at h; done) | skip
  all_goals (repeat' split) <;> first | lia | (simp_all; done) |
    (simp_all [UInt32.lt_iff_toNat_lt, UInt32.le_iff_toNat_le]; lia)

theorem fast_short {bs : List UInt8} {i : Nat} (h : bs.length < i + 16) : fast bs i = false := by
  simp [fast]; lia

theorem fast_le {bs : List UInt8} {i : Nat} (hf : fast bs i = true) : i + 16 ≤ bs.length := by
  simp [fast] at hf; lia

/-- `x + 16` does not wrap, for an index `x` at least 16 bytes before the end of the bytes. -/
theorem add16_lt {x n : Nat} (hx : x + 16 ≤ n) (hn : n + 32 ≤ 2 ^ 64) : x + 16 < 2 ^ 64 := by
  lia

theorem toNat_add16 {x : UInt64} (h : x.toNat + 16 < 2 ^ 64) : (x + 16).toNat = x.toNat + 16 := by
  simp [UInt64.toNat_add]; lia

end Utf8

open Utf8 in
theorem dec_blk [Kraken.WellFormedLayout utf8hash.prog] (bs : List UInt8) (R : Mem 64 → Prop) :
    Block utf8hash.prog ".Lone" [".Ldone", ".Lmix", ".Lbad"]
      (fun s => (Eq (bs.At (s.regs.rdi.toBitVec + 24)) ⋆ R) s.dmem ∧
        s.regs.rcx.toNat = bs.length ∧ s.regs.rdx.toNat ≤ bs.length ∧ bs.length + 32 ≤ 2 ^ 64)
      (fun e s s' => Keeps s s' ∧ s'.regs.rdi = s.regs.rdi ∧ s'.regs.rcx = s.regs.rcx ∧
        s'.regs.r8 = s.regs.r8 ∧ s'.regs.rax = s.regs.rax ∧
        (e = ".Ldone" → bs.length ≤ s.regs.rdx.toNat) ∧
        (e = ".Lmix" → s.regs.rdx.toNat < bs.length ∧
          (decode bs s.regs.rdx.toNat).map UInt32.toUInt64 = some s'.regs.rsi ∧
          s'.regs.rdx.toNat = s.regs.rdx.toNat + width (byte bs s.regs.rdx.toNat)) ∧
        (e = ".Lbad" → s.regs.rdx.toNat < bs.length ∧ decode bs s.regs.rdx.toNat = none)) := by
  asm_exec using multi_blk bs R, threeA_blk bs R, threeB_blk, fourA_blk bs R, fourB_blk bs R
  all_goals compose_close

open Utf8 in
theorem iter_blk [Kraken.WellFormedLayout utf8hash.prog] (bs : List UInt8) (R : Mem 64 → Prop) :
    Block utf8hash.prog ".Lloop" [".Lloop", ".Ldone", ".Lbad"]
      (fun s => (Eq (bs.At (s.regs.rdi.toBitVec + 24)) ⋆ R) s.dmem ∧
        s.regs.rcx.toNat = bs.length ∧ s.regs.rdx.toNat ≤ bs.length ∧ bs.length + 32 ≤ 2 ^ 64)
      (fun e s s' => Keeps s s' ∧ s'.regs.rdi = s.regs.rdi ∧ s'.regs.rcx = s.regs.rcx ∧
        s'.regs.r8 = s.regs.r8 ∧
        (e = ".Lloop" → s.regs.rdx.toNat < s'.regs.rdx.toNat ∧ s'.regs.rdx.toNat ≤ bs.length ∧
          loop bs s.regs.r8 s.regs.rdx.toNat s.regs.rax =
            loop bs s.regs.r8 s'.regs.rdx.toNat s'.regs.rax) ∧
        (e = ".Ldone" → loop bs s.regs.r8 s.regs.rdx.toNat s.regs.rax = s'.regs.rax) ∧
        (e = ".Lbad" → loop bs s.regs.r8 s.regs.rdx.toNat s.regs.rax = 0)) := by
  asm_exec using test_blk bs R, hashA_blk bs R, hashB_blk bs R, dec_blk bs R, mix_blk
  -- Whether the bytes at `rdx` take the fast path, from the conditions of the test.
  all_goals first
    | (have hl : bs.length < s.regs.rdx.toNat + 16 := by asm_lia
       have hf : fast bs s.regs.rdx.toNat = false := fast_short hl)
    | have hf : fast bs s.regs.rdx.toNat = false := by
        have hi : s.regs.rdx.toNat + 16 ≤ bs.length := by asm_lia
        rw [or16_eq bs _ (add16_lt hi h_pre₄)] at hb₂
        simp only [fast, hi, decide_true, Bool.true_and, beq_eq_false_iff_ne, ne_eq]
        intro h; apply hb₂; simpa using congrArg UInt32.toBitVec h
    | have hf : fast bs s.regs.rdx.toNat = true := by
        have hi : s.regs.rdx.toNat + 16 ≤ bs.length := by asm_lia
        rw [or16_eq bs _ (add16_lt hi h_pre₄)] at hb₂
        simp only [fast, hi, decide_true, Bool.true_and, beq_iff_eq]
        exact UInt32.toBitVec_inj.1 (by simpa using hb₂)
    | skip
  -- Then one iteration of `loop`, by its path.
  all_goals first
    | (rw [toNat_add16 (add16_lt (fast_le hf) h_pre₄)]
       first | (rw [loop_fast hf]; done) | (have := fast_le hf; lia))
    | (have hd : bs.length ≤ s.regs.rdx.toNat := by assumption
       rw [loop_done hd])
    | (obtain ⟨c, hc, hrsi⟩ := Option.map_eq_some_iff.1 ‹Option.map UInt32.toUInt64 _ = some _›
       have hl : s.regs.rdx.toNat < bs.length := by assumption
       have hw := decode_le hl hc
       have hp := width_pos (byte bs s.regs.rdx.toNat)
       -- `lia` runs out of heartbeats here, where `omega` fails at once.
       first | omega | (rw [loop_mix hl hf hc]; subst hrsi; congr 2; lia))
    | (have hl : s.regs.rdx.toNat < bs.length := by assumption
       rw [loop_bad hl hf ‹_›]; rfl)

namespace Utf8

/-- The invariant at `.Lloop`, for the state `s₀` at the first visit, with `a` bytes left: what
the iteration needs (the bytes at `rdi + 24`, their number in `rcx`, the index `rdx` inside them),
and the hash that `loop` gives from here is the one it gives from `s₀`. -/
def LoopInv (bs : List UInt8) (R : Mem 64 → Prop) (s₀ : MachineData) (a : Nat)
    (s : MachineData) : Prop :=
  ((Eq (bs.At (s.regs.rdi.toBitVec + 24)) ⋆ R) s.dmem ∧
    s.regs.rcx.toNat = bs.length ∧ s.regs.rdx.toNat ≤ bs.length ∧ bs.length + 32 ≤ 2 ^ 64) ∧
  a = bs.length - s.regs.rdx.toNat ∧ Keeps s₀ s ∧
    s.regs.rdi = s₀.regs.rdi ∧ s.regs.rcx = s₀.regs.rcx ∧ s.regs.r8 = s₀.regs.r8 ∧
    loop bs s₀.regs.r8 s₀.regs.rdx.toNat s₀.regs.rax = loop bs s.regs.r8 s.regs.rdx.toNat s.regs.rax

end Utf8

open Utf8 in
/-- The loop, from one iteration (`Block.loop`), with the number of bytes left as the measure:
the hash in `rax` at `.Ldone`, and `0` from `loop` at `.Lbad`. -/
theorem loop_blk [Kraken.WellFormedLayout utf8hash.prog] (bs : List UInt8) (R : Mem 64 → Prop) :
    Block utf8hash.prog ".Lloop" [".Ldone", ".Lbad"]
      (fun s => (Eq (bs.At (s.regs.rdi.toBitVec + 24)) ⋆ R) s.dmem ∧
        s.regs.rcx.toNat = bs.length ∧ s.regs.rdx.toNat ≤ bs.length ∧ bs.length + 32 ≤ 2 ^ 64)
      (fun e s₀ s' => Keeps s₀ s' ∧
        (e = ".Ldone" → loop bs s₀.regs.r8 s₀.regs.rdx.toNat s₀.regs.rax = s'.regs.rax) ∧
        (e = ".Lbad" → loop bs s₀.regs.r8 s₀.regs.rdx.toNat s₀.regs.rax = 0)) := by
  refine Block.loop (LoopInv bs R) (· < ·) Nat.lt_wfRel.wf
    (fun s hs => ⟨_, hs, rfl, Keeps.refl s, rfl, rfl, rfl, rfl⟩) fun s₀ a => ?_
  refine (iter_blk bs R).mono (fun s h => h.1) ?_
  rintro e he s s' ⟨⟨hmem, hcx0, _, hn⟩, ha, hk, hdi, hcx, h8, hl⟩ ⟨hk', hdi', hcx', h8', hL, hD, hB⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl
  · obtain ⟨hlt, hle, hl'⟩ := hL rfl
    refine .inl ⟨rfl, bs.length - s'.regs.rdx.toNat, (by lia), ⟨?_, ?_, hle, hn⟩, rfl,
      hk.trans hk', hdi'.trans hdi, hcx'.trans hcx, h8'.trans h8, ?_⟩
    · rw [hk'.2.2.2, hdi']; exact hmem
    · rw [hcx']; exact hcx0
    · rw [hl, hl', h8']
  · refine .inr ⟨(by simp), hk.trans hk', fun _ => ?_, fun h => absurd h (by decide)⟩
    rw [hl]; exact hD rfl
  · refine .inr ⟨(by simp), hk.trans hk', fun h => absurd h (by decide), fun _ => ?_⟩
    rw [hl]; exact hB rfl
