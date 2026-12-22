/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExtern

/-!
# Limbs of a `ByteArray`, for the in-place examples `addN` and `subN`

The prototypes of `addN` (`AddN.lean`) and `subN` (`SubN.lean`) are `go op` for a limb operation
`op`, `addLimb` or `subLimb`; their programs differ only in the arithmetic instruction of the loop.
This module has what their proofs share: the limbs of a prototype's result as bytes (`upTo`,
`proto_eq`), the byte encodings of a limb, the spans of the body and the loop invariant (`LoopInv`),
the reordering of the entry frame, and the objects of the non-vacuity states.
-/

open Kraken.X64 Kraken.X64.Stack Kraken.Stack AsmExtern

@[expose] public section

namespace AsmExternTests.Limbs

/-! ## Limbs -/

/-- Limb `i` of `x`: the little-endian value of the bytes `[8 i, 8 i + 8)` of `x`, where a byte
past the end reads as 0. -/
def limb (x : ByteArray) (i : Nat) : UInt64 :=
  (x.extract (8 * i) (8 * i + 8)).data.foldr (fun b acc => acc * 256 + b.toUInt64) 0

/-- The `k` low bytes of `v`, little-endian. -/
def leBytes : Nat → UInt64 → List UInt8
  | 0, _ => []
  | k + 1, v => v.toUInt8 :: leBytes k (v >>> 8)

/-- `r` with limb `i` set to `v`, if limb `i` lies inside `r`; otherwise `r`. -/
def setLimb (r : ByteArray) (i : Nat) (v : UInt64) : ByteArray :=
  if 8 * i + 8 ≤ r.size then ByteArray.copySlice ⟨(leBytes 8 v).toArray⟩ 0 r (8 * i) 8 else r

/-- One limb of a sum: `a + b + c` modulo `2 ^ 64`, and the carry out. -/
def addLimb (a b : UInt64) (c : Bool) : UInt64 × Bool :=
  let s₁ := a + b
  let s := s₁ + c.toUInt64
  (s, s₁ < a || s < s₁)

/-- One limb of a difference: `a - b - c` modulo `2 ^ 64`, and the borrow out. -/
def subLimb (a b : UInt64) (c : Bool) : UInt64 × Bool :=
  let d₁ := a - b
  let d := d₁ - c.toUInt64
  (d, a < b || d₁ < c.toUInt64)

/-- Limbs `i` to `n - 1` of `x op y` with the carry `c` into limb `i`, written into `r`, and the
carry out of limb `n - 1` written into limb `n`. -/
def go (op : UInt64 → UInt64 → Bool → UInt64 × Bool) (x y : ByteArray) (n i : Nat) (c : Bool)
    (r : ByteArray) : ByteArray :=
  if i < n then
    let q := op (limb x i) (limb y i) c
    go op x y n (i + 1) q.2 (setLimb r i q.1)
  else setLimb r n c.toUInt64
termination_by n - i

/-! ## Limbs as the routines read and write them -/

/-- The limbs of the result: the bytes of limbs `0` to `i - 1` of `x op y` with carry `c` into
limb 0, and the carry out of limb `i - 1`. -/
def upTo (op : UInt64 → UInt64 → Bool → UInt64 × Bool) (x y : ByteArray) (c : Bool) :
    Nat → List UInt8 × Bool
  | 0 => ([], c)
  | i + 1 =>
    let p := upTo op x y c i
    let q := op (limb x i) (limb y i) p.2
    (p.1 ++ leBytes 8 q.1, q.2)

theorem length_leBytes (k : Nat) (v : UInt64) : (leBytes k v).length = k := by
  induction k generalizing v <;> simp [leBytes, *]

theorem length_upTo (op : UInt64 → UInt64 → Bool → UInt64 × Bool) (x y : ByteArray) (c : Bool)
    (i : Nat) : (upTo op x y c i).1.length = 8 * i := by
  induction i with
  | zero => rfl
  | succ i ih => simp [upTo, ih, length_leBytes]; lia

/-- Horner's rule over bytes, in `UInt64`, is `Int.ofBytes` modulo `2 ^ 64`. -/
theorem foldr_toBitVec (l : List UInt8) :
    (l.foldr (fun b acc => acc * 256 + b.toUInt64) (0 : UInt64)).toBitVec =
      BitVec.ofInt 64 (Int.ofBytes l) := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [List.foldr_cons, Int.ofBytes_cons, UInt64.toBitVec_add, UInt64.toBitVec_mul, ih,
      BitVec.ofInt_add, BitVec.ofInt_mul]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp

/-- Limb `i` of `x`, as the eight-byte load at offset `8 i` of its data reads it. -/
theorem limb_toBitVec (x : ByteArray) (i : Nat) :
    (limb x i).toBitVec = BitVec.ofInt 64 (Int.ofBytes ((x.data.toList.drop (8 * i)).take 8)) := by
  rw [limb, ByteArray.data_extract, ← Array.foldr_toList, foldr_toBitVec, Array.toList_extract]
  simp [List.extract]

/-- `leBytes`, as Kraken's bytes of a natural number. -/
theorem leBytes_nat (k : Nat) (v : UInt64) : leBytes k v = Nat.toBytes k v.toNat := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih =>
    rw [leBytes, Nat.toBytes, ih]
    congr 1
    · apply UInt8.toNat_inj.mp
      simp [Nat.take]
    · congr 1
      simp [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]

theorem toBytes_natCast (k n : Nat) : Int.toBytes k (n : Int) = Nat.toBytes k n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [Int.toBytes, Nat.toBytes, ← ih]
    congr 2

/-- The eight bytes of `v` are what an eight-byte store of `v` writes. -/
theorem leBytes_eq (v : UInt64) : leBytes 8 v = Int.toBytes 8 v.toBitVec.toInt := by
  rw [← Int.toBytes_emod, leBytes_nat, ← toBytes_natCast]
  congr 1
  simp only [Int.take]
  rw [BitVec.toInt_eq_toNat_cond]
  have := v.toBitVec.isLt
  split <;> simp <;> lia

/-- The carry out of a limb: the sum does not fit in 64 bits. -/
theorem addLimb_carry (a b : UInt64) (c : Bool) :
    (addLimb a b c).2 = decide (2 ^ 64 ≤ a.toNat + b.toNat + c.toNat) := by
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  have hc : c.toUInt64.toNat = c.toNat := by cases c <;> rfl
  have hcl : c.toNat ≤ 1 := by cases c <;> decide
  rw [Bool.eq_iff_iff]
  simp only [addLimb, Bool.or_eq_true, decide_eq_true_eq]
  rw [UInt64.lt_iff_toNat_lt, UInt64.lt_iff_toNat_lt, UInt64.toNat_add, UInt64.toNat_add,
    UInt64.toNat_add, hc]
  lia

/-- The bits of a limb of the sum, in the order the routine adds them. -/
theorem addLimb_toBitVec (a b : UInt64) (c : Bool) :
    (addLimb a b c).1.toBitVec = b.toBitVec + a.toBitVec + BitVec.ofNat 64 c.toNat := by
  simp only [addLimb, UInt64.toBitVec_add, BitVec.add_comm a.toBitVec]
  congr 1
  cases c <;> rfl

/-- The borrow out of a limb: `a` is below `b + c`. -/
theorem subLimb_borrow (a b : UInt64) (c : Bool) :
    (subLimb a b c).2 = decide (a.toNat < b.toNat + c.toNat) := by
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  have hc : c.toUInt64.toNat = c.toNat := by cases c <;> rfl
  have hcl : c.toNat ≤ 1 := by cases c <;> decide
  rw [Bool.eq_iff_iff]
  simp only [subLimb, Bool.or_eq_true, decide_eq_true_eq]
  rw [UInt64.lt_iff_toNat_lt, UInt64.lt_iff_toNat_lt, UInt64.toNat_sub, hc]
  lia

/-- The bits of a limb of the difference, in the order the routine subtracts them. -/
theorem subLimb_toBitVec (a b : UInt64) (c : Bool) :
    (subLimb a b c).1.toBitVec = a.toBitVec - b.toBitVec - BitVec.ofNat 64 c.toNat := by
  simp only [subLimb, UInt64.toBitVec_sub]
  congr 1
  cases c <;> rfl

/-- The carry flag after `sbbq`, as the routine stores it with `adcq $0`. -/
theorem borrow_flag (d : Bool) :
    (({ toBitVec := 0#64 + BitVec.ofNat 64 d.toNat } : UInt64) != 0) = d := by
  cases d <;> rfl

/-- The bytes of `r` after a store of eight bytes at offset `N`, the length of the limbs before
it. -/
theorem splice (pre rest bs : List UInt8) {N : Nat} (hp : pre.length = N) :
    (pre ++ rest).take N ++ (bs ++ (pre ++ rest).drop (N + 8)) = pre ++ bs ++ rest.drop 8 := by
  subst hp
  simp [List.drop_append]

/-- The bytes of `setLimb`. -/
theorem setLimb_data (L : List UInt8) {i : Nat} (v : UInt64) (hi : 8 * i + 8 ≤ L.length) :
    setLimb ⟨L.toArray⟩ i v = ⟨(L.take (8 * i) ++ leBytes 8 v ++ L.drop (8 * i + 8)).toArray⟩ := by
  unfold setLimb
  split
  · simp only [ByteArray.copySlice, ByteArray.mk.injEq]
    apply Array.toList_inj.mp
    simp [length_leBytes, List.extract, List.take_of_length_le]
  · simp [ByteArray.size] at *; lia

/-- `go op` from limb `i`, with the limbs below `i` already written, is the whole result. -/
theorem go_upTo (op : UInt64 → UInt64 → Bool → UInt64 × Bool) (x y : ByteArray) (c : Bool)
    (n : Nat) (rb : List UInt8) (hrb : rb.length = 8 * (n + 1)) (i : Nat) (hi : i ≤ n) :
    go op x y n i (upTo op x y c i).2 ⟨((upTo op x y c i).1 ++ rb.drop (8 * i)).toArray⟩ =
      ⟨((upTo op x y c n).1 ++ leBytes 8 (upTo op x y c n).2.toUInt64).toArray⟩ := by
  have hl := length_upTo op x y c i
  induction h : n - i generalizing i with
  | zero =>
    obtain rfl : i = n := by lia
    rw [go]
    simp only [Nat.lt_irrefl, ↓reduceIte]
    rw [setLimb_data _ _ (by simp [hl]; lia)]
    simp [hl, List.drop_append, hrb]
    lia
  | succ k ih =>
    rw [go]
    simp only [show i < n by lia, ↓reduceIte]
    rw [setLimb_data _ _ (by simp [hl]; lia),
      ← ih (i + 1) (by lia) (length_upTo op x y c (i + 1)) (by lia)]
    have h8 : 8 * (i + 1) = 8 * i + 8 := by lia
    simp [hl, List.drop_append, upTo, List.drop_eq_nil_of_le, h8]

/-- A prototype `go op x y (r.size / 8 - 1) 0 c` on a copy of `r`, when `r` holds `n + 1` limbs. -/
theorem proto_eq (op : UInt64 → UInt64 → Bool → UInt64 × Bool) (r x y : ByteArray) (c : Bool)
    (n : Nat) (hr : r.size = 8 * (n + 1)) :
    (go op x y (r.size / 8 - 1) 0 c (r.extract 0 r.size)).data.toList =
      (upTo op x y c n).1 ++ leBytes 8 (upTo op x y c n).2.toUInt64 := by
  obtain ⟨⟨rb⟩⟩ := r
  have hn : (8 * (n + 1)) / 8 - 1 = n := by lia
  simp only [ByteArray.size, Array.size] at hr
  have := go_upTo op x y c n rb hr 0 (Nat.zero_le _)
  simp only [upTo, List.nil_append, Nat.mul_zero, List.drop_zero] at this
  rw [ByteArray.extract_zero_size]
  simp only [ByteArray.size, Array.size, hr, hn, this]

/-- The size of such a prototype's result is that of `r`. -/
theorem proto_size (op : UInt64 → UInt64 → Bool → UInt64 × Bool) (r x y : ByteArray) (c : Bool)
    (n : Nat) (hr : r.size = 8 * (n + 1)) :
    (go op x y (r.size / 8 - 1) 0 c (r.extract 0 r.size)).size = r.size := by
  have := congrArg List.length (proto_eq op r x y c n hr)
  simp only [Array.length_toList, ByteArray.size_data, List.length_append, length_upTo,
    length_leBytes] at this
  lia

/-! ## The spans of the body -/

/-- The read span of the body: `m_size` of `r`, `x` and `y`, and the data of `x` and `y`. -/
abbrev rdS (p px py : BitVec 64) (x y : ByteArray) : BitVec 64 → Prop := fun a =>
  Region (p + 8) 8 a ∨ Region (px + 8) 8 a ∨ Region (py + 8) 8 a ∨ Region (px + 24) x.size a ∨
    Region (py + 24) y.size a

/-- The write span of the body: the data of `r`. -/
abbrev wrS (p : BitVec 64) (r : ByteArray) : BitVec 64 → Prop := Region (p + 24) r.size

/-- The span condition of an eight-byte load of `m_size`. -/
theorem span_size {b a : BitVec 64} (h : a = b) : SpanAt (Region (b + 8) 8) (a + 8) 8 :=
  region_span (by subst h; simp)

theorem mod8_of_and {n : Nat} (h : BitVec.ofNat 64 n &&& 7#64 = 0#64) : n % 8 = 0 := by
  have := congrArg BitVec.toNat h
  rw [BitVec.toNat_and, show (7#64).toNat = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    BitVec.toNat_ofNat] at this
  simp at this
  lia

/-- The footprint of a `ByteArray` at `p`: `m_size` and the data. -/
abbrev Foot (p : BitVec 64) (b : ByteArray) (a : BitVec 64) : Prop :=
  Region (p + 8) 8 a ∨ Region (p + 24) b.size a

theorem foot_mem {p : BitVec 64} {b : ByteArray} {m : Mem 64} (h : ByteArray.At p b m)
    {a : BitVec 64} (ha : Foot p b a) : a ∈ m :=
  ha.elim h.mem_size h.mem_data

theorem bne_toBitVec (a : UInt64) : (a.toBitVec != 0#64) = (a != 0) := by
  rw [Bool.eq_iff_iff]
  simp [← UInt64.toBitVec_inj]

/-- The carry flag after `adcq`, as the routine stores it with `adcq $0`: the sum does not fit in
64 bits. -/
theorem carry_flag (A B : BitVec 64) (c : Bool) :
    (({ toBitVec := 0#64 + BitVec.ofNat 64 (((B + A + BitVec.ofNat 64 c.toNat).toNat : Int) !=
        (B.toNat : Int) + A.toNat + c.toNat).toNat } : UInt64) != 0) =
      decide (2 ^ 64 ≤ A.toNat + B.toNat + c.toNat) := by
  have hcl : c.toNat ≤ 1 := by cases c <;> decide
  have hA := A.isLt
  have hB := B.isLt
  have hs : ((B + A + BitVec.ofNat 64 c.toNat).toNat : Int) =
      ((B.toNat : Int) + A.toNat + c.toNat) % 18446744073709551616 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    lia
  rw [hs, Bool.eq_iff_iff]
  by_cases h : 2 ^ 64 ≤ A.toNat + B.toNat + c.toNat
  · have : ((B.toNat : Int) + A.toNat + c.toNat) % 18446744073709551616 ≠
        (B.toNat : Int) + A.toNat + c.toNat := by lia
    rw [bne_iff_ne.mpr this]; simp [h]; decide
  · have : ((B.toNat : Int) + A.toNat + c.toNat) % 18446744073709551616 =
        (B.toNat : Int) + A.toNat + c.toNat := by lia
    simp [h, this]

/-- The span condition of the eight-byte load at byte offset `i` of the data at `b + 24`. -/
theorem span_limb {b a i : BitVec 64} {len : Nat} (h : a = b) (hi : i.toNat + 8 ≤ len) :
    SpanAt (Region (b + 24) len) (a + i + 24) 8 := by
  subst h
  refine region_span ?_
  have : a + i + 24 - (a + 24) = i := by bv_omega
  rw [this]
  exact hi

/-- `limb_toBitVec`, at a byte offset `k = 8 i`. -/
theorem limb_toBitVec' (x : ByteArray) {k i : Nat} (h : k = 8 * i) :
    BitVec.ofInt 64 (Int.ofBytes ((x.data.toList.drop k).take 8)) = (limb x i).toBitVec := by
  rw [limb_toBitVec, h]


/-- The loop invariant: the byte offset `r10 = 8 i` of limb `i`, with `i ≤ n` and `r11 = 8 n`; the
limbs `[0, i)` of the result written at `d = rcx`, followed by the rest of `r`'s original bytes
`rb`; the carry into limb `i` in `r9` (as `r9 ≠ 0`); and the objects `x` at `rsi` and `y` at
`rdx`. -/
def LoopInv (op : UInt64 → UInt64 → Bool → UInt64 × Bool) (d px py : BitVec 64) (x y : ByteArray)
    (n : Nat) (c₀ : Bool) (rb : List UInt8) (F : Mem 64 → Prop) (s : MachineData) : Prop :=
  s.regs.rcx.toBitVec = d ∧ s.regs.rsi.toBitVec = px ∧ s.regs.rdx.toBitVec = py ∧
    s.regs.r11.toNat = 8 * n ∧ s.regs.r10.toNat ≤ 8 * n ∧ s.regs.r10.toNat % 8 = 0 ∧
    s.regs.rcx.toBitVec.toNat + 8 * (n + 1) ≤ 2 ^ 47 ∧
    ((upTo op x y c₀ (s.regs.r10.toNat / 8)).1 ++ rb.drop s.regs.r10.toNat).length = 8 * (n + 1) ∧
    ((s.regs.r9 != 0) = (upTo op x y c₀ (s.regs.r10.toNat / 8)).2) ∧
    ByteArray.At s.regs.rsi.toBitVec x s.dmem ∧ ByteArray.At s.regs.rdx.toBitVec y s.dmem ∧
    (Eq (((upTo op x y c₀ (s.regs.r10.toNat / 8)).1 ++ rb.drop s.regs.r10.toNat).At
      s.regs.rcx.toBitVec) ⋆ F) s.dmem

/-! ## The entry frame, reordered -/

theorem sep_rc {A B C D E X : Mem 64 → Prop} {m : Mem 64} (h : m =⋆ A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ X))))) :
    m =⋆ E ⋆ (A ⋆ (B ⋆ (C ⋆ (D ⋆ X)))) := by
  have e : (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ X))))) = (E ⋆ (A ⋆ (B ⋆ (C ⋆ (D ⋆ X))))) := by ac_rfl
  exact e ▸ h

theorem sep_entry {K S C A Rc D W : Mem 64 → Prop} {m : Mem 64}
    (h : m =⋆ K ⋆ (S ⋆ (C ⋆ (A ⋆ (Rc ⋆ (D ⋆ W)))))) : m =⋆ D ⋆ (S ⋆ (K ⋆ (C ⋆ (A ⋆ (Rc ⋆ W))))) := by
  have e : (K ⋆ (S ⋆ (C ⋆ (A ⋆ (Rc ⋆ (D ⋆ W)))))) = (D ⋆ (S ⋆ (K ⋆ (C ⋆ (A ⋆ (Rc ⋆ W)))))) := by
    ac_rfl
  exact e ▸ h

theorem sep_last {A B C D E X W : Mem 64 → Prop} {m : Mem 64}
    (h : m =⋆ X ⋆ (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ W)))))) : ∃ m', W m' ∧ Part m' m := by
  have e : (X ⋆ (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ W)))))) = ((X ⋆ (A ⋆ (B ⋆ (C ⋆ (D ⋆ E))))) ⋆ W) := by
    ac_rfl
  exact Part.right (e ▸ h)

theorem ret_frame {D S K C A Rc W D' S' K' W' : Mem 64 → Prop} {m : Mem 64}
    (h : m =⋆ D ⋆ (S ⋆ (K ⋆ (C ⋆ (A ⋆ (Rc ⋆ W)))))) (hD : ∀ m, D m → D' m) (hS : ∀ m, S m → S' m)
    (hK : ∀ m, K m → K' m) (hW : ∀ m, W m → W' m) :
    m =⋆ K' ⋆ (S' ⋆ (C ⋆ (A ⋆ (Rc ⋆ (D' ⋆ W'))))) := by
  have e : (D ⋆ (S ⋆ (K ⋆ (C ⋆ (A ⋆ (Rc ⋆ W)))))) = (K ⋆ (S ⋆ (C ⋆ (A ⋆ (Rc ⋆ (D ⋆ W)))))) := by
    ac_rfl
  rw [e] at h
  open Std.ExtHashMap in
  exact sep_mono hK (fun _ h => sep_mono hS (fun _ h => sep_mono (fun _ h => h)
    (fun _ h => sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ h => h)
      (fun _ h => sep_mono hD hW h) h) h) h) h) h

/-! ## Non-vacuity -/

section NonVacuity
open Std.ExtHashMap LeanObjectModel

/-- The address of the borrowed arrays `x = y` of the non-vacuity states: 64 bytes above `r`. -/
def nvB : BitVec 64 := objAddr + 64

/-- The owned array of the non-vacuity states: eight zero bytes, one limb and the carry limb. -/
def nvR : ByteArray := ⟨#[0, 0, 0, 0, 0, 0, 0, 0]⟩

/-- `m_size` of `r` at `objAddr + 8` and of the empty `x = y` at `nvB + 8`. -/
def nvSize : Mem 64 := ((Int.toBytes 8 8).At (objAddr + 8)).union ((Int.toBytes 8 0).At (nvB + 8))

/-- The data of `r`. -/
def nvData : Mem 64 := nvR.data.toList.At (objAddr + 24)

/-- The count cell of `r`, holding `v`. -/
def nvRc (v : Int32) : Mem 64 := (Int.toBytes 4 v.toInt).At objAddr

/-- The memory of the objects, with the count `v`. -/
def nvMem (v : Int32) : Mem 64 := (nvRc v).union (nvData.union nvSize)

theorem nvSize_disjoint :
    ((Int.toBytes 8 8).At (objAddr + 8)).inter ((Int.toBytes 8 0).At (nvB + 8)) = ∅ := by
  rw [eq_empty_iff_forall_not_mem]; intro a
  rw [inter_eq, mem_inter_iff]
  simp only [objAddr, nvB, mem_At_iff, Int.toBytes_length]
  rintro ⟨⟨i, hi, rfl⟩, ⟨j, hj, h⟩⟩
  bv_omega

theorem nvData_disjoint : nvData.inter nvSize = ∅ := by
  rw [eq_empty_iff_forall_not_mem]; intro a
  rw [inter_eq, mem_inter_iff]
  simp only [nvData, nvSize, nvR, objAddr, nvB, union_eq, mem_union_iff, mem_At_iff,
    Int.toBytes_length]
  rintro ⟨⟨i, hi, rfl⟩, ⟨j, hj, h⟩ | ⟨j, hj, h⟩⟩
  all_goals (try simp at hi)
  all_goals bv_omega

theorem nvRc_disjoint (v : Int32) : (nvRc v).inter (nvData.union nvSize) = ∅ := by
  rw [eq_empty_iff_forall_not_mem]; intro a
  rw [inter_eq, mem_inter_iff]
  simp only [nvRc, nvData, nvSize, nvR, objAddr, nvB, union_eq, mem_union_iff, mem_At_iff,
    Int.toBytes_length]
  rintro ⟨⟨i, hi, rfl⟩, ⟨j, hj, h⟩ | ⟨j, hj, h⟩ | ⟨j, hj, h⟩⟩
  all_goals (try simp at hj)
  all_goals bv_omega

theorem nvMem_above (v : Int32) : ObjMemAbove (nvMem v) := by
  intro a ha
  simp only [nvMem, nvRc, nvData, nvSize, nvR, objAddr, nvB, union_eq, mem_union_iff,
    mem_At_iff, Int.toBytes_length] at ha
  rcases ha with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
  all_goals (try simp at hi)
  all_goals bv_omega

theorem nvSize_sep : nvSize =⋆ Eq ((Int.toBytes 8 8).At (objAddr + 8)) ⋆
    Eq ((Int.toBytes 8 0).At (nvB + 8)) :=
  sep_union_of_disjoint rfl nvSize_disjoint

theorem nv_empty : ByteArray.At nvB ByteArray.empty nvSize := by
  have h := nvSize_sep
  rw [sep_comm] at h
  refine ValueAt.byteArray_ofView (by decide) ?_ (by intro i h; simp at h)
  show BytesAt _ _ (LeanObjectModel.leBytes 8 0)
  rw [leBytes_eq_toBytes]
  exact bytesAt_of_sep h (by decide)

theorem nv_sizeAt : SizeAt objAddr nvR nvSize := by
  refine ⟨by decide, ?_⟩
  show BytesAt _ _ (LeanObjectModel.leBytes 8 8)
  rw [leBytes_eq_toBytes]
  exact bytesAt_of_sep nvSize_sep (by decide)

theorem nv_r : ByteArray.At objAddr nvR (nvData.union nvSize) := by
  have h := sep_union_of_disjoint (P := Eq nvData) rfl nvData_disjoint
  have h' := h
  rw [sep_comm] at h'
  refine SizeAt.byteArray_at nv_sizeAt ⟨_, h'⟩ ?_
  exact bytesAt_of_sep h (by decide)

end NonVacuity

end AsmExternTests.Limbs
