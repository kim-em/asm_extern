/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExtern

/-!
# The first difference of two `ByteArray`s, sixteen bytes at a time

`mismatch16.prototype a b` is the index of the first byte at which `a` and `b` differ, within the
bytes of their whole common 16-byte blocks, or the number of those bytes if there is none.
`mismatch16.c` computes it with SSE2 intrinsics, and `mismatch16.s` is clang's output for it,
unedited: each iteration loads sixteen bytes of each array (`movdqu`), compares them byte by byte
(`pcmpeqb`), gathers the comparison into a 16-bit mask (`pmovmskb`), and on a difference finds
the lowest clear bit of the mask (`notl`, `bsfw`).

The proof is compositional (manual, "Proving large routines"):

* the byte lemmas: the lanes of a 16-byte load are its bytes, and bit `j` of the mask is whether
  the bytes at `j` are equal;
* `iter_blk`, one iteration from `.LBB0_3`, back to it or to a `ret`, by `asm_exec`;
* `loop_blk`, the loop by `Block.loop`, and the routine by `asm_exec using loop_blk`.
-/

open Kraken.X64 AsmExtern

public section

namespace Mismatch

/-! ## The prototype -/

/-- The first index `j` with `i ≤ j < n` at which `xs` and `ys` differ, or `n` if there is none. -/
def firstDiff (xs ys : Array UInt8) (n i : Nat) : Nat :=
  if i < n then if xs[i]? = ys[i]? then firstDiff xs ys n (i + 1) else i else n
termination_by n - i

/-- The number of bytes of the whole 16-byte blocks that `a` and `b` have in common. -/
def blocks (a b : @& ByteArray) : Nat := min a.size b.size / 16 * 16

/-- The index of the first byte at which `a` and `b` differ, within their whole common 16-byte
blocks, or the number of bytes of those blocks if there is none. -/
def mismatch16.prototype (a b : @& ByteArray) : UInt64 :=
  .ofNat (firstDiff a.data b.data (blocks a b) 0)

#guard mismatch16.prototype ByteArray.empty ByteArray.empty == 0
#guard mismatch16.prototype ⟨#[1, 2, 3]⟩ ⟨#[1, 2, 4]⟩ == 0
#guard mismatch16.prototype ⟨(List.replicate 20 7).toArray⟩ ⟨(List.replicate 20 7).toArray⟩ == 16
#guard mismatch16.prototype ⟨(List.replicate 40 7).toArray⟩
  ⟨((List.replicate 37 7 ++ [8, 7, 7] : List UInt8)).toArray⟩ == 32
#guard mismatch16.prototype ⟨(List.replicate 40 7).toArray⟩
  ⟨((List.replicate 21 7 ++ [8] ++ List.replicate 18 7 : List UInt8)).toArray⟩ == 21

/-! ## The assembly -/

/-- clang's output for `mismatch16.c`, unedited. -/
def prog : Program := include_asm "mismatch16.s"

/-! ## The model, step by step -/

theorem firstDiff_ge {xs ys : Array UInt8} {n i : Nat} (h : n ≤ i) : firstDiff xs ys n i = n := by
  rw [firstDiff, ite_eq_right (by lia)]

/-- Equal bytes from `i` to `i + k` are skipped. -/
theorem firstDiff_skip {xs ys : List UInt8} {n : Nat} :
    ∀ (k i : Nat), i + k ≤ n → (∀ j < k, xs[i + j]? = ys[i + j]?) →
      firstDiff xs.toArray ys.toArray n i = firstDiff xs.toArray ys.toArray n (i + k)
  | 0, i, _, _ => rfl
  | k + 1, i, hk, h => by
    rw [firstDiff, ite_eq_left (by lia), ite_eq_left (by simpa using h 0 (by lia))]
    rw [firstDiff_skip k (i + 1) (by lia) fun j hj => by
      simpa [Nat.add_assoc, Nat.add_comm 1] using h (j + 1) (by lia)]
    congr 1; lia

/-- The first difference, past equal bytes. -/
theorem firstDiff_found {xs ys : List UInt8} {n i j : Nat} (hj : i + j < n)
    (heq : ∀ j' < j, xs[i + j']? = ys[i + j']?) (hne : xs[i + j]? ≠ ys[i + j]?) :
    firstDiff xs.toArray ys.toArray n i = i + j := by
  rw [firstDiff_skip j i (by lia) heq, firstDiff, ite_eq_left hj,
    ite_eq_right (by simpa using hne)]

/-! ## Bytes and lanes -/

theorem getLsbD_ofLanes_aux {w c : Nat} (hc : 0 < c) (f : Nat → BitVec c) (n : Nat)
    (acc : BitVec w) (j : Nat) :
    ((List.range n).foldl (fun acc i => acc ||| ((f i).setWidth w <<< (c * i))) acc).getLsbD j =
      (acc.getLsbD j || (decide (j < w) && decide (j < c * n) && (f (j / c)).getLsbD (j % c))) := by
  induction n generalizing acc with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, BitVec.getLsbD_or,
      ih, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
    by_cases h1 : j < c * n
    · have : j < c * (n + 1) := by rw [Nat.mul_succ]; lia
      simp [h1, this]
    · have hq : c * n ≤ j := by lia
      by_cases h2 : j < c * (n + 1)
      · have hd : j / c = n := by
          rw [Nat.div_eq_iff hc]; constructor <;> (rw [Nat.mul_comm]; lia)
        have hm : j % c = j - c * n := by
          rw [Nat.mod_eq_sub_mul_div, hd, Nat.mul_comm]
        simp only [h1, h2, hd, hm, decide_true, decide_false, Bool.and_true, Bool.false_and,
          Bool.and_false, Bool.or_false]
        by_cases hw : j < w
        · simp [hw, show j - c * n < w by lia]
        · simp [hw]
      · simp [h1, h2]
        intro _ _ h
        rw [BitVec.getLsbD_of_ge _ _ (by rw [Nat.mul_succ] at h2; lia)] at h
        cases h

theorem getLsbD_ofLanes {w c : Nat} (hc : 0 < c) (f : Nat → BitVec c) (j : Nat) :
    (BitVec.ofLanes w c f).getLsbD j =
      (decide (j < w) && decide (j < c * (w / c)) && (f (j / c)).getLsbD (j % c)) := by
  simp [BitVec.ofLanes, getLsbD_ofLanes_aux hc]

theorem lane_ofLanes {w c : Nat} (hc : 0 < c) (f : Nat → BitVec c) {i : Nat}
    (hi : c * (i + 1) ≤ w) : (BitVec.ofLanes w c f).lane c i = f i := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have hw : i < w / c := by
    rw [Nat.lt_div_iff_mul_lt hc]; rw [Nat.mul_succ] at hi; rw [Nat.mul_comm]; lia
  have h1 : c * i + k < c * (w / c) := by
    have := Nat.mul_le_mul_left c (show i + 1 ≤ w / c by lia); rw [Nat.mul_succ] at this; lia
  have h2 : (c * i + k) / c = i := by
    rw [Nat.div_eq_iff hc]; constructor <;> (rw [Nat.mul_comm]; lia)
  have h3 : (c * i + k) % c = k := by
    rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk]
  simp only [BitVec.lane, BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and,
    getLsbD_ofLanes hc, h2, h3]
  simp [show c * i + k < w by rw [Nat.mul_succ] at hi; lia, h1]

/-- Bit `j` of the `pmovmskb` mask of a `pcmpeqb` comparison: whether byte `j` of the two
operands is equal. -/
theorem getLsbD_byteMask_cmpeqBytes (a b : BitVec 128) {j : Nat} (hj : j < 16) :
    (a.cmpeqBytes b).byteMask.getLsbD j = decide (a.lane 8 j = b.lane 8 j) := by
  simp only [BitVec.byteMask, getLsbD_ofLanes (show 0 < 1 by decide)]
  rw [BitVec.cmpeqBytes, lane_ofLanes (by decide) _ (by lia)]
  simp only [show j < 128 / 8 by lia, decide_true, Bool.true_and, Nat.div_one, Nat.mod_one]
  split <;> simp_all <;> rfl

theorem Int.ofBytes_eq_natCast (bs : List UInt8) : Int.ofBytes bs = (Nat.ofBytes bs : Int) := by
  induction bs with
  | nil => rfl
  | cons b bs ih => rw [Int.ofBytes_cons, Nat.ofBytes_cons, ih]; lia

theorem ofBytes_div_mod (bs : List UInt8) {j : Nat} (hj : j < bs.length) :
    Nat.ofBytes bs / 256 ^ j % 256 = bs[j].toNat := by
  induction bs generalizing j with
  | nil => simp at hj
  | cons b bs ih =>
    have hb := b.toNat_lt
    rw [Nat.ofBytes_cons]
    cases j with
    | zero => simp
    | succ j =>
      rw [Nat.pow_succ, Nat.mul_comm (256 ^ j), ← Nat.div_div_eq_div_mul,
        show (Nat.ofBytes bs * 256 + b.toNat) / 256 = Nat.ofBytes bs by lia]
      exact ih (by simp at hj; lia)

/-- Byte `j` of a load of the bytes `bs` is `bs[j]`. -/
theorem lane_ofInt_ofBytes {w : Nat} (bs : List UInt8) {j : Nat} (hj : j < bs.length)
    (hw : 8 * (j + 1) ≤ w) :
    (BitVec.ofInt w (Int.ofBytes bs)).lane 8 j = bs[j].toBitVec := by
  apply BitVec.eq_of_toNat_eq
  rw [Int.ofBytes_eq_natCast, BitVec.ofInt_natCast]
  simp only [BitVec.lane, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, UInt8.toNat_toBitVec]
  rw [Nat.shiftRight_eq_div_pow, ← ofBytes_div_mod bs hj,
    show 2 ^ w = 2 ^ (8 * j) * 2 ^ (w - 8 * j) by rw [← Nat.pow_add]; congr 1; lia,
    Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by lia)), Nat.pow_mul]

/-- Byte `j` of the 16-byte load at offset `i` of `xs`. -/
theorem lane_load {xs : List UInt8} {i j : Nat} (hi : i + 16 ≤ xs.length) (hj : j < 16) :
    (BitVec.ofInt 128 (Int.ofBytes ((xs.drop i).take 16))).lane 8 j =
      (xs[i + j]?.getD 0).toBitVec := by
  rw [lane_ofInt_ofBytes _ (by simp; lia) (by lia)]
  simp [List.getElem_take, List.getElem_drop, List.getElem?_eq_getElem (show i + j < xs.length by lia)]

/-- The mask of two 16-byte loads at offset `i`: bit `j` is whether the bytes at `i + j` are
equal. -/
theorem mask_bit {xs ys : List UInt8} {i j : Nat} (hx : i + 16 ≤ xs.length) (hy : i + 16 ≤ ys.length)
    (hj : j < 16) :
    ((BitVec.ofInt 128 (Int.ofBytes ((ys.drop i).take 16))).cmpeqBytes
      (BitVec.ofInt 128 (Int.ofBytes ((xs.drop i).take 16)))).byteMask.getLsbD j =
      decide (xs[i + j]? = ys[i + j]?) := by
  rw [getLsbD_byteMask_cmpeqBytes _ _ hj, lane_load hy hj, lane_load hx hj,
    List.getElem?_eq_getElem (show i + j < xs.length by lia),
    List.getElem?_eq_getElem (show i + j < ys.length by lia)]
  simp only [Option.getD_some, Option.some.injEq]
  exact decide_eq_decide.2 ⟨fun h => (UInt8.toBitVec_inj.1 h).symm,
    fun h => congrArg UInt8.toBitVec h.symm⟩

/-- The mask of the two 16-byte loads at offset `i` of `ys` and `xs`, as the routine computes it. -/
def mask (xs ys : List UInt8) (i : Nat) : BitVec 16 :=
  ((BitVec.ofInt 128 (Int.ofBytes ((ys.drop i).take 16))).cmpeqBytes
    (BitVec.ofInt 128 (Int.ofBytes ((xs.drop i).take 16)))).byteMask

/-- All sixteen bytes at `i` are equal exactly when the mask is all ones. -/
theorem mask_eq_iff {xs ys : List UInt8} {i : Nat} (hx : i + 16 ≤ xs.length)
    (hy : i + 16 ≤ ys.length) :
    mask xs ys i = 65535#16 ↔ ∀ j < 16, xs[i + j]? = ys[i + j]? := by
  have h1 : (65535#16 : BitVec 16) = BitVec.allOnes 16 := rfl
  rw [h1]
  constructor
  · intro h j hj
    have : (mask xs ys i).getLsbD j = _ := mask_bit hx hy hj
    rw [h, BitVec.getLsbD_allOnes] at this
    simpa [hj] using this.symm
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    rw [show (mask xs ys i).getLsbD j = _ from mask_bit hx hy hj, BitVec.getLsbD_allOnes]
    simp [hj, h j hj]

/-- When the mask is not all ones, its lowest clear bit `c` is the first difference in the
block: the bytes below it are equal, and those at it differ. -/
theorem mask_ne {xs ys : List UInt8} {i : Nat} (hx : i + 16 ≤ xs.length)
    (hy : i + 16 ≤ ys.length) (hne : mask xs ys i ≠ 65535#16) :
    (~~~mask xs ys i).ctz.toNat < 16 ∧
      (∀ j < (~~~mask xs ys i).ctz.toNat, xs[i + j]? = ys[i + j]?) ∧
      xs[i + (~~~mask xs ys i).ctz.toNat]? ≠ ys[i + (~~~mask xs ys i).ctz.toNat]? := by
  have h0 : ~~~mask xs ys i ≠ 0#16 := by
    intro h; apply hne
    rw [← BitVec.not_not (b := mask xs ys i), h]; rfl
  have hc : (~~~mask xs ys i).ctz.toNat < 16 := by
    have := BitVec.ctz_lt_iff_ne_zero.2 h0
    rw [BitVec.lt_def] at this
    simpa using this
  refine ⟨hc, fun j hj => ?_, ?_⟩
  · have hb := BitVec.getLsbD_false_of_lt_ctz hj
    rw [BitVec.getLsbD_not] at hb
    have hm : (mask xs ys i).getLsbD j = _ := mask_bit hx hy (show j < 16 by lia)
    simp only [show j < 16 by lia, decide_true, Bool.true_and, Bool.not_eq_false'] at hb
    rw [hb] at hm
    exact of_decide_eq_true hm.symm
  · have hb := BitVec.getLsbD_true_ctz_of_ne_zero h0
    rw [BitVec.getLsbD_not] at hb
    have hm : (mask xs ys i).getLsbD _ = _ := mask_bit hx hy hc
    simp only [hc, decide_true, Bool.true_and, Bool.not_eq_true'] at hb
    rw [hb] at hm
    exact of_decide_eq_false hm.symm

theorem sub_eq_zero16 {a b : BitVec 16} (h : a - b = 0#16) : a = b := by
  have := congrArg (· + b) h
  simp only [BitVec.sub_add_cancel, BitVec.zero_add] at this
  exact this

/-! ## The blocks -/

/-- What an iteration needs: the bytes of both arrays at `rdi + 24` and `rsi + 24`, the number `n`
of bytes of whole blocks in `rax`, and the index `rcx`, a multiple of 16, below it. -/
def Pre (xs ys : List UInt8) (Rx Ry : Mem 64 → Prop) (n : Nat) (s : MachineData) : Prop :=
  (Eq (xs.At (s.regs.rdi.toBitVec + 24)) ⋆ Rx) s.dmem ∧
  (Eq (ys.At (s.regs.rsi.toBitVec + 24)) ⋆ Ry) s.dmem ∧
  s.regs.rax.toNat = n ∧ n ≤ xs.length ∧ n ≤ ys.length ∧ n % 16 = 0 ∧
  s.regs.rcx.toNat % 16 = 0 ∧ s.regs.rcx.toNat < n ∧ xs.length + 32 ≤ 2 ^ 64 ∧
  ys.length + 32 ≤ 2 ^ 64

/-- One iteration from `.LBB0_3`: on to the next block, with the first difference unchanged, or
to a `ret` with the first difference in `rax`. -/
theorem iter_blk [Kraken.WellFormedLayout prog] (xs ys : List UInt8) (Rx Ry : Mem 64 → Prop)
    (n : Nat) :
    Block prog ".LBB0_3" [".LBB0_3", .ret] (Pre xs ys Rx Ry n)
      (fun e s s' => Keeps s s' ∧
        (e = ".LBB0_3" → s'.regs.rdi = s.regs.rdi ∧ s'.regs.rsi = s.regs.rsi ∧
          s'.regs.rax = s.regs.rax ∧ s'.regs.rcx.toNat = s.regs.rcx.toNat + 16 ∧
          s'.regs.rcx.toNat < n) ∧
        (e = ".LBB0_3" → firstDiff xs.toArray ys.toArray n s.regs.rcx.toNat =
          firstDiff xs.toArray ys.toArray n (s.regs.rcx.toNat + 16)) ∧
        (e = .ret → s'.regs.rax = .ofNat (firstDiff xs.toArray ys.toArray n s.regs.rcx.toNat))) := by
  asm_exec
  all_goals have hi16 : s.regs.rcx.toNat + 16 ≤ n := by lia
  · -- A difference in the block: its index is `rcx` plus the lowest clear bit of the mask.
    have hne : mask xs ys s.regs.rcx.toNat ≠ 65535#16 := fun h => hb₁ (by
      change mask xs ys s.regs.rcx.toNat - 65535#16 = 0#16; rw [h]; rfl)
    obtain ⟨hc, heq, hdiff⟩ := mask_ne (by lia) (by lia) hne
    have h16 : BitVec.setWidth 16 v_1 = ~~~mask xs ys s.regs.rcx.toNat := by
      rw [hv_1]; apply BitVec.eq_of_getLsbD_eq; intro j hj; simp [hj, mask]
    have h0 : ~~~mask xs ys s.regs.rcx.toNat ≠ 0#16 := fun h => hne (by
      rw [← BitVec.not_not (b := mask xs ys s.regs.rcx.toNat), h]; rfl)
    rw [hrcx₁, h16, ite_eq_right h0, firstDiff_found (by lia) heq hdiff]
    simp only [AsmExtern.Exec.setWidth_replaceLow_16]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_or, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (show (~~~mask xs ys s.regs.rcx.toNat).ctz.toNat < 2 ^ 32 by lia),
      Nat.mod_eq_of_lt (show (~~~mask xs ys s.regs.rcx.toNat).ctz.toNat < 2 ^ 64 by lia)]
    have hr : s.regs.rcx.toBitVec.toNat = 2 ^ 4 * (s.regs.rcx.toNat / 16) := by
      change s.regs.rcx.toNat = _; lia
    rw [hr, ← Nat.two_pow_add_eq_or_of_lt (show _ < 2 ^ 4 by lia), ← hr]
    change _ = (s.regs.rcx.toNat + _) % _
    lia
  · -- No difference: on to the next block.
    exact firstDiff_skip 16 _ (by lia) ((mask_eq_iff (by lia) (by lia)).1
      (sub_eq_zero16 (Decidable.of_not_not hb₁)))
  · -- No difference, and the last block: the result is `n`, in `rax`.
    have hle : n ≤ s.regs.rcx.toNat + 16 := by
      rw [hrcx₂, BitVec.lt_def, BitVec.toNat_add] at hb₃
      change ¬(16 + s.regs.rcx.toNat) % 2 ^ 64 < s.regs.rax.toNat at hb₃
      lia
    rw [firstDiff_skip 16 _ (by lia) ((mask_eq_iff (by lia) (by lia)).1
      (sub_eq_zero16 (Decidable.of_not_not hb₁))), firstDiff_ge (by lia), ← h_pre₃]
    simp

/-- The invariant at `.LBB0_3`, for the state `s₀` at the first visit, with `a` bytes left: what
the iteration needs, and the first difference from here is the one from `s₀`. -/
def LoopInv (xs ys : List UInt8) (Rx Ry : Mem 64 → Prop) (n : Nat) (s₀ : MachineData) (a : Nat)
    (s : MachineData) : Prop :=
  Pre xs ys Rx Ry n s ∧ a = n - s.regs.rcx.toNat ∧ Keeps s₀ s ∧
    firstDiff xs.toArray ys.toArray n s₀.regs.rcx.toNat = firstDiff xs.toArray ys.toArray n s.regs.rcx.toNat

/-- The loop, from one iteration (`Block.loop`), with the number of bytes left as the measure:
the first difference from `rcx` in `rax` at the `ret`. -/
theorem loop_blk [Kraken.WellFormedLayout prog] (xs ys : List UInt8) (Rx Ry : Mem 64 → Prop)
    (n : Nat) :
    Block prog ".LBB0_3" [.ret] (Pre xs ys Rx Ry n)
      (fun _ s₀ s' => Keeps s₀ s' ∧
        s'.regs.rax = .ofNat (firstDiff xs.toArray ys.toArray n s₀.regs.rcx.toNat)) := by
  refine Block.loop (LoopInv xs ys Rx Ry n) (· < ·) Nat.lt_wfRel.wf
    (fun s hs => ⟨_, hs, rfl, Keeps.refl s, rfl⟩) fun s₀ a => ?_
  refine (iter_blk xs ys Rx Ry n).mono (fun s h => h.1) ?_
  rintro e he s s' ⟨hp, ha, hk, hl⟩ ⟨hk', hL, hF, hR⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · obtain ⟨hdi, hsi, hax, hcx, hlt⟩ := hL rfl
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, -, h9, h10⟩ := hp
    refine .inl ⟨rfl, n - s'.regs.rcx.toNat, by lia,
      ⟨?_, ?_, by rw [hax]; exact h3, h4, h5, h6, by rw [hcx]; lia, hlt, h9, h10⟩, rfl,
      hk.trans hk', by rw [hl, hF rfl, hcx]⟩
    · rw [hk'.2.2.2, hdi]; exact h1
    · rw [hk'.2.2.2, hsi]; exact h2
  · exact .inr ⟨by simp, hk.trans hk', by rw [hl]; exact hR rfl⟩

/-! ## The routine -/

/-- `andq $-16` clears the low four bits. -/
theorem and_neg16 (x : BitVec 64) : (x &&& 18446744073709551600#64).toNat = x.toNat / 16 * 16 := by
  have h : (18446744073709551600#64 : BitVec 64) = ~~~(BitVec.ofNat 64 (2 ^ 4 - 1)) := by decide
  have e : x &&& 18446744073709551600#64 = BitVec.ofNat 64 (x.toNat / 2 ^ 4 * 2 ^ 4) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [h, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat,
      Nat.testBit_two_pow_sub_one, Nat.testBit_mul_two_pow, Nat.testBit_div_two_pow]
    by_cases h4 : 4 ≤ i
    · simp [hi, h4, show ¬ i < 4 by lia, show i - 4 + 4 = i by lia, BitVec.getElem_eq_testBit_toNat]
    · simp [hi, h4, show i < 4 by lia]
  rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := x.isLt; lia)]

/-- The prologue's `cmpq`, `cmovbq` and `andq $-16`: the whole blocks of the smaller size. -/
theorem min_and (p q : Nat) (hp : p < 2 ^ 64) (hq : q < 2 ^ 64) :
    ((if BitVec.ofNat 64 p < BitVec.ofNat 64 q then BitVec.ofNat 64 p else BitVec.ofNat 64 q) &&&
      18446744073709551600#64).toNat = min p q / 16 * 16 := by
  rw [and_neg16]
  split
  · rename_i h
    rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp,
      Nat.mod_eq_of_lt hq] at h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp, Nat.min_eq_left (by lia)]
  · rename_i h
    rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp,
      Nat.mod_eq_of_lt hq] at h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq, Nat.min_eq_right (by lia)]

theorem mismatch16.spec : Implements prog "mismatch16" mismatch16.prototype := by
  asm_exec using loop_blk a.data.toList b.data.toList R_a₂ R_b₂ (blocks a b)
  all_goals asm_exec_norm
  all_goals simp only [List.drop_zero, AsmExtern.Exec.toBytes_take,
    AsmExtern.Exec.ofInt_ofBytes_toBytes, BitVec.ofInt_natCast, Array.length_toList] at *
  all_goals have ha : a.size < 2 ^ 64 := by lia
  all_goals have hb : b.size < 2 ^ 64 := by lia
  all_goals first
    | exact min_and _ _ ha hb
    | (unfold blocks; lia)
    | skip
  · -- At least one block: `rcx = 0` is below their bytes.
    have h := min_and _ _ ha hb
    have h0 : ¬((if BitVec.ofNat 64 a.size < BitVec.ofNat 64 b.size then BitVec.ofNat 64 a.size
        else BitVec.ofNat 64 b.size) &&& 18446744073709551600#64).toNat = 0 :=
      fun h0 => hb₁ (BitVec.eq_of_toNat_eq (by rw [h0]; rfl))
    simp only [BitVec.xor_self, BitVec.setWidth_zero]
    change 0 < blocks a b
    unfold blocks
    lia
  · -- No block: the result is `0`.
    have h := min_and _ _ ha hb
    rw [← hrax₂, hb₁] at h
    have h0 : blocks a b = 0 := by unfold blocks; simp at h; lia
    rw [mismatch16.prototype, firstDiff_ge (by lia), h0]
    rfl

/-- The program is admitted by the profile (also checked by `@[asm_extern]`). -/
theorem mismatch16_admits : Profile.admits prog "mismatch16" = true := by decide +kernel

end Mismatch

/-! ## The binding -/

/-- The index of the first byte at which two `ByteArray`s differ, within their whole common
16-byte blocks, computed by the verified SSE2 loop. -/
@[asm_extern Mismatch.mismatch16.spec] def ByteArray.mismatch16 := Mismatch.mismatch16.prototype
