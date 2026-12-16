/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExtern.Spec
public import AsmExtern.FloatBridge

/-!
# The NaN rule in proofs: canonical results

A `Float32` or `Float` result must be exactly `toBits` of its value (`HoldsOut`;
manual, "Float results and the canonical NaN"), and `toBits (Float32.ofBits b)` is `canon b`
(`F32.toBits_ofBits`), so the functional goal of a float routine is about `canon`. This file
reduces such goals to two separate, simpler facts:

* **The value.** `F32.eq_toBits_iff`: the bits `r` a routine returns are `toBits y` exactly when
  `canon r = r` and `Float32.ofBits r = y`. The second is an equation between Lean values, which
  the bridge lemmas `FloatBridge.F32.ofBits_add`, … (`simp` lemmas here) prove for x86's
  operations on the bits, whatever NaN encodings the arguments have: no fact about `canon` of an
  argument is needed.
* **The encoding.** `canon r = r`: `r` is not a NaN pattern (`F32.canon_of_isNaNBits_eq_false`),
  or it is the canonical NaN (`F32.canon_nan`), or it is the bits of a Lean value
  (`F32.canon_toBits`). A routine that computes `canon s` by an integer test
  (`F32.canon_eq_ite`) satisfies `F32.eq_toBits_of_eq_canon`.

For a prototype given by a bit-level function `g` (`fun x => Float32.ofBits (g x.toBits)`), the
goal is `canon (g (canon b)) = g b`; `F32.toBits_ofBits_comp` reduces it to `canon (g b) = g b`
and `g (canon b) = g b`, and `F32.comp_canon_of_eq` proves the second for a `g` that reads its
argument only through `Float32.ofBits`. The same lemmas for `Float` are in `AsmExtern.F64`.
-/

@[expose] public section

namespace AsmExtern.F32

/-- Two `Float32`s with the same bits are equal. -/
theorem toBits_inj {x y : Float32} (h : x.toBits.toBitVec = y.toBits.toBitVec) : x = y := by
  rw [← ofBits_toBits x, ← ofBits_toBits y, UInt32.toBitVec_inj.mp h]

@[simp] theorem ofBits_ofBitVec_toBits (x : Float32) :
    Float32.ofBits (.ofBitVec x.toBits.toBitVec) = x := by
  rw [UInt32.ofBitVec_toBitVec, ofBits_toBits]

/-- `toBits_ofBits` on a `BitVec`. -/
theorem toBits_ofBits_ofBitVec (b : BitVec 32) :
    (Float32.ofBits (.ofBitVec b)).toBits.toBitVec = canon b := by
  rw [toBits_ofBits, UInt32.toBitVec_ofBitVec]

attribute [simp] canon_toBits

/-! ### `canon` -/

theorem canon_of_isNaNBits_eq_false {b : BitVec 32} (h : isNaNBits b = false) : canon b = b := by
  simp [canon, h]

theorem canon_of_isNaNBits {b : BitVec 32} (h : isNaNBits b = true) : canon b = 0x7fc00000#32 := by
  simp [canon, h]

@[simp] theorem isNaNBits_nan : isNaNBits 0x7fc00000#32 = true := by decide

@[simp] theorem canon_nan : canon 0x7fc00000#32 = 0x7fc00000#32 := by decide

@[simp] theorem canon_canon (b : BitVec 32) : canon (canon b) = canon b := by
  unfold canon; split <;> simp_all

/-- `canon b = b` unless `b` is a NaN pattern other than the canonical one. -/
theorem canon_eq_self_iff (b : BitVec 32) :
    canon b = b ↔ (isNaNBits b = true → b = 0x7fc00000#32) := by
  unfold canon
  cases h : isNaNBits b
  · simp only [Bool.false_eq_true, ite_false, false_implies]
  · simp only [ite_true, forall_const]
    exact eq_comm

/-- The bits of a Lean value are canonical. -/
theorem canon_of_eq_toBits {r : BitVec 32} {y : Float32} (h : r = y.toBits.toBitVec) :
    canon r = r := by
  rw [h, canon_toBits]

/-- The test a routine makes on the bits: `b` is a NaN pattern exactly when its magnitude is above
that of `+∞`. -/
theorem isNaNBits_eq_false_iff (b : BitVec 32) :
    isNaNBits b = false ↔ b &&& 0x7fffffff#32 ≤ 0x7f800000#32 := by
  rw [isNaNBits, ← BitVec.not_lt, decide_eq_false_iff_not]

/-- `canon` as the integer test and the load of the canonical NaN a routine makes. -/
theorem canon_eq_ite (b : BitVec 32) :
    canon b = if b &&& 0x7fffffff#32 ≤ 0x7f800000#32 then b else 0x7fc00000#32 := by
  unfold canon
  by_cases h : b &&& 0x7fffffff#32 ≤ 0x7f800000#32
  · simp only [h, (isNaNBits_eq_false_iff b).2 h, ite_true, Bool.false_eq_true, ite_false]
  · have : isNaNBits b = true := by
      cases hb : isNaNBits b
      · exact absurd ((isNaNBits_eq_false_iff b).1 hb) h
      · rfl
    simp only [h, this, ite_true, ite_false]

/-- A routine's canonicalization: an `if` on a test equivalent to "not a NaN pattern", which keeps
`r` or gives the canonical NaN, is `canon r`. -/
theorem ite_eq_canon {p : Prop} [Decidable p] {r n : BitVec 32}
    (hp : p ↔ r &&& 0x7fffffff#32 ≤ 0x7f800000#32) (hn : n = 0x7fc00000#32) :
    (if p then r else n) = canon r := by
  rw [canon_eq_ite, hn]
  by_cases h : p
  · simp only [h, hp.1 h, ite_true]
  · simp only [h, mt hp.2 h, ite_false]

/-! ### `Float32.ofBits` -/

@[simp] theorem ofBits_canon (b : BitVec 32) :
    Float32.ofBits (.ofBitVec (canon b)) = Float32.ofBits (.ofBitVec b) :=
  toBits_inj (by rw [toBits_ofBits_ofBitVec, toBits_ofBits_ofBitVec, canon_canon])

/-- `Float32.ofBits` identifies exactly the patterns with the same `canon`. -/
theorem ofBits_eq_ofBits_iff (a b : BitVec 32) :
    Float32.ofBits (.ofBitVec a) = Float32.ofBits (.ofBitVec b) ↔ canon a = canon b :=
  ⟨fun h => by rw [← toBits_ofBits_ofBitVec, h, toBits_ofBits_ofBitVec],
    fun h => toBits_inj (by rw [toBits_ofBits_ofBitVec, toBits_ofBits_ofBitVec, h])⟩

/-- Every NaN pattern denotes the same value as the canonical NaN. -/
theorem ofBits_of_isNaNBits {b : BitVec 32} (h : isNaNBits b = true) :
    Float32.ofBits (.ofBitVec b) = Float32.ofBits (.ofBitVec 0x7fc00000#32) := by
  rw [ofBits_eq_ofBits_iff, canon_of_isNaNBits h, canon_nan]

/-- Clearing the sign bit is `Float32.abs`, for every pattern (a NaN stays a NaN). -/
@[simp] theorem ofBits_and_abs (b : BitVec 32) :
    Float32.ofBits (.ofBitVec (b &&& 0x7fffffff#32)) = (Float32.ofBits (.ofBitVec b)).abs := by
  apply toBits_inj
  rw [toBits_abs, toBits_ofBits_ofBitVec, toBits_ofBits_ofBitVec]
  have hn : isNaNBits (b &&& 0x7fffffff#32) = isNaNBits b := by
    simp only [isNaNBits, BitVec.and_assoc, BitVec.and_self]
  unfold canon
  rw [hn]
  split
  · decide
  · rfl

/-- `ofBits_and_abs`, in the form `simp` gives it. -/
@[simp] theorem ofBits_and_abs' (u : UInt32) :
    Float32.ofBits (u &&& 0x7fffffff) = (Float32.ofBits u).abs := by
  have h := ofBits_and_abs u.toBitVec
  rwa [UInt32.ofBitVec_and, UInt32.ofBitVec_toBitVec] at h

/-! ### The reduction of the output obligation -/

/-- **The output rule, split.** The bits `r` are `toBits y` exactly when they are canonical and
denote `y`. -/
theorem eq_toBits_iff (r : BitVec 32) (y : Float32) :
    r = y.toBits.toBitVec ↔ canon r = r ∧ Float32.ofBits (.ofBitVec r) = y := by
  constructor
  · rintro rfl; exact ⟨canon_toBits y, ofBits_ofBitVec_toBits y⟩
  · rintro ⟨hc, rfl⟩; rw [toBits_ofBits_ofBitVec, hc]

theorem eq_toBits_of_canon {r : BitVec 32} {y : Float32} (hc : canon r = r)
    (hv : Float32.ofBits (.ofBitVec r) = y) : r = y.toBits.toBitVec :=
  (eq_toBits_iff r y).2 ⟨hc, hv⟩

/-- A routine that computes `canon s` returns `toBits y` for every `y` that `s` denotes: the value
is a fact about `s`, any NaN pattern included. -/
theorem eq_toBits_of_eq_canon {r s : BitVec 32} {y : Float32} (h : r = canon s)
    (hv : Float32.ofBits (.ofBitVec s) = y) : r = y.toBits.toBitVec := by
  rw [h, ← toBits_ofBits_ofBitVec, hv]

/-- `HoldsOut`, split as in `eq_toBits_iff`. -/
theorem holdsOut_iff (v : BitVec 128) (y : Float32) :
    HoldsOut v y ↔
      canon (v.setWidth 32) = v.setWidth 32 ∧ Float32.ofBits (.ofBitVec (v.setWidth 32)) = y :=
  eq_toBits_iff _ _

/-! ### Prototypes given by a bit-level function -/

/-- For `g` read through `Float32.ofBits`, `g (canon b) = g b`. -/
theorem comp_canon_of_eq {β : Sort _} {g : BitVec 32 → β} (H : Float32 → β)
    (h : ∀ b, g b = H (Float32.ofBits (.ofBitVec b))) (b : BitVec 32) : g (canon b) = g b := by
  rw [h, h, ofBits_canon]

/-- For `g` whose results are the bits of Lean values, `canon (g b) = g b`. -/
theorem canon_comp_of_eq {α : Sort _} {g : α → BitVec 32} (H : α → Float32)
    (h : ∀ a, g a = (H a).toBits.toBitVec) (a : α) : canon (g a) = g a :=
  canon_of_eq_toBits (h a)

/-- **A bit-level prototype.** The result of `fun x => Float32.ofBits (g x.toBits)` on the
argument pattern `b` has the bits `g b` when `g` returns canonical patterns and does not tell
NaN patterns apart. -/
theorem toBits_ofBits_comp {g : BitVec 32 → BitVec 32} (hout : ∀ b, canon (g b) = g b)
    (hin : ∀ b, g (canon b) = g b) (b : BitVec 32) :
    (Float32.ofBits
      (.ofBitVec (g (Float32.ofBits (.ofBitVec b)).toBits.toBitVec))).toBits.toBitVec = g b := by
  rw [toBits_ofBits_ofBitVec, toBits_ofBits_ofBitVec, hin, hout]

/-- The same, for two arguments. -/
theorem toBits_ofBits_comp₂ {g : BitVec 32 → BitVec 32 → BitVec 32}
    (hout : ∀ a b, canon (g a b) = g a b) (hin₁ : ∀ a b, g (canon a) b = g a b)
    (hin₂ : ∀ a b, g a (canon b) = g a b) (a b : BitVec 32) :
    (Float32.ofBits (.ofBitVec (g (Float32.ofBits (.ofBitVec a)).toBits.toBitVec
      (Float32.ofBits (.ofBitVec b)).toBits.toBitVec))).toBits.toBitVec = g a b := by
  rw [toBits_ofBits_ofBitVec, toBits_ofBits_ofBitVec, toBits_ofBits_ofBitVec, hin₁, hin₂, hout]

end AsmExtern.F32

/-! ### x86's operations on the bits, as Lean's on the values -/

attribute [simp] AsmExtern.FloatBridge.F32.ofBits_add AsmExtern.FloatBridge.F32.ofBits_sub
  AsmExtern.FloatBridge.F32.ofBits_mul AsmExtern.FloatBridge.F32.ofBits_div
  AsmExtern.FloatBridge.F32.ofBits_sqrt AsmExtern.FloatBridge.F32.ofBits_min
  AsmExtern.FloatBridge.F32.ofBits_max
  AsmExtern.FloatBridge.F64.ofBits_add AsmExtern.FloatBridge.F64.ofBits_sub
  AsmExtern.FloatBridge.F64.ofBits_mul AsmExtern.FloatBridge.F64.ofBits_div
  AsmExtern.FloatBridge.F64.ofBits_sqrt AsmExtern.FloatBridge.F64.ofBits_min
  AsmExtern.FloatBridge.F64.ofBits_max

-- Kraken's semantics computes a scalar operation at its precision `fw : FloatWidth`
-- (`FloatWidth.add`, …), defined by cases on `fw` as x86's binary32 or binary64 operation; at a
-- known precision, `simp` reduces it to that operation, which the lemmas above are about.
attribute [simp] FloatWidth.add FloatWidth.sub FloatWidth.mul FloatWidth.div FloatWidth.sqrt
  FloatWidth.min FloatWidth.max FloatWidth.convert FloatWidth.cmpRflags FloatWidth.ofInt32
  FloatWidth.ofInt64 FloatWidth.cvtt32 FloatWidth.cvtt64

namespace AsmExtern.F64

/-- Two `Float`s with the same bits are equal. -/
theorem toBits_inj {x y : Float} (h : x.toBits.toBitVec = y.toBits.toBitVec) : x = y := by
  rw [← ofBits_toBits x, ← ofBits_toBits y, UInt64.toBitVec_inj.mp h]

@[simp] theorem ofBits_ofBitVec_toBits (x : Float) :
    Float.ofBits (.ofBitVec x.toBits.toBitVec) = x := by
  rw [UInt64.ofBitVec_toBitVec, ofBits_toBits]

theorem toBits_ofBits_ofBitVec (b : BitVec 64) :
    (Float.ofBits (.ofBitVec b)).toBits.toBitVec = canon b := by
  rw [toBits_ofBits, UInt64.toBitVec_ofBitVec]

attribute [simp] canon_toBits

theorem canon_of_isNaNBits_eq_false {b : BitVec 64} (h : isNaNBits b = false) : canon b = b := by
  simp [canon, h]

theorem canon_of_isNaNBits {b : BitVec 64} (h : isNaNBits b = true) :
    canon b = 0x7ff8000000000000#64 := by
  simp [canon, h]

@[simp] theorem isNaNBits_nan : isNaNBits 0x7ff8000000000000#64 = true := by decide

@[simp] theorem canon_nan : canon 0x7ff8000000000000#64 = 0x7ff8000000000000#64 := by decide

@[simp] theorem canon_canon (b : BitVec 64) : canon (canon b) = canon b := by
  unfold canon; split <;> simp_all

theorem canon_eq_self_iff (b : BitVec 64) :
    canon b = b ↔ (isNaNBits b = true → b = 0x7ff8000000000000#64) := by
  unfold canon
  cases h : isNaNBits b
  · simp only [Bool.false_eq_true, ite_false, false_implies]
  · simp only [ite_true, forall_const]
    exact eq_comm

theorem canon_of_eq_toBits {r : BitVec 64} {y : Float} (h : r = y.toBits.toBitVec) :
    canon r = r := by
  rw [h, canon_toBits]

theorem isNaNBits_eq_false_iff (b : BitVec 64) :
    isNaNBits b = false ↔ b &&& 0x7fffffffffffffff#64 ≤ 0x7ff0000000000000#64 := by
  rw [isNaNBits, ← BitVec.not_lt, decide_eq_false_iff_not]

theorem canon_eq_ite (b : BitVec 64) :
    canon b = if b &&& 0x7fffffffffffffff#64 ≤ 0x7ff0000000000000#64 then b
      else 0x7ff8000000000000#64 := by
  unfold canon
  by_cases h : b &&& 0x7fffffffffffffff#64 ≤ 0x7ff0000000000000#64
  · simp only [h, (isNaNBits_eq_false_iff b).2 h, ite_true, Bool.false_eq_true, ite_false]
  · have : isNaNBits b = true := by
      cases hb : isNaNBits b
      · exact absurd ((isNaNBits_eq_false_iff b).1 hb) h
      · rfl
    simp only [h, this, ite_true, ite_false]

theorem ite_eq_canon {p : Prop} [Decidable p] {r n : BitVec 64}
    (hp : p ↔ r &&& 0x7fffffffffffffff#64 ≤ 0x7ff0000000000000#64)
    (hn : n = 0x7ff8000000000000#64) : (if p then r else n) = canon r := by
  rw [canon_eq_ite, hn]
  by_cases h : p
  · simp only [h, hp.1 h, ite_true]
  · simp only [h, mt hp.2 h, ite_false]

@[simp] theorem ofBits_canon (b : BitVec 64) :
    Float.ofBits (.ofBitVec (canon b)) = Float.ofBits (.ofBitVec b) :=
  toBits_inj (by rw [toBits_ofBits_ofBitVec, toBits_ofBits_ofBitVec, canon_canon])

theorem ofBits_eq_ofBits_iff (a b : BitVec 64) :
    Float.ofBits (.ofBitVec a) = Float.ofBits (.ofBitVec b) ↔ canon a = canon b :=
  ⟨fun h => by rw [← toBits_ofBits_ofBitVec, h, toBits_ofBits_ofBitVec],
    fun h => toBits_inj (by rw [toBits_ofBits_ofBitVec, toBits_ofBits_ofBitVec, h])⟩

theorem ofBits_of_isNaNBits {b : BitVec 64} (h : isNaNBits b = true) :
    Float.ofBits (.ofBitVec b) = Float.ofBits (.ofBitVec 0x7ff8000000000000#64) := by
  rw [ofBits_eq_ofBits_iff, canon_of_isNaNBits h, canon_nan]

@[simp] theorem ofBits_and_abs (b : BitVec 64) :
    Float.ofBits (.ofBitVec (b &&& 0x7fffffffffffffff#64)) = (Float.ofBits (.ofBitVec b)).abs := by
  apply toBits_inj
  rw [toBits_abs, toBits_ofBits_ofBitVec, toBits_ofBits_ofBitVec]
  have hn : isNaNBits (b &&& 0x7fffffffffffffff#64) = isNaNBits b := by
    simp only [isNaNBits, BitVec.and_assoc, BitVec.and_self]
  unfold canon
  rw [hn]
  split
  · decide
  · rfl

/-- `ofBits_and_abs`, in the form `simp` gives it. -/
@[simp] theorem ofBits_and_abs' (u : UInt64) :
    Float.ofBits (u &&& 0x7fffffffffffffff) = (Float.ofBits u).abs := by
  have h := ofBits_and_abs u.toBitVec
  rwa [UInt64.ofBitVec_and, UInt64.ofBitVec_toBitVec] at h

/-- Flipping the sign bit (`xorpd` with `0x8000000000000000`) is negation. -/
@[simp] theorem ofBits_xor_neg (b : BitVec 64) :
    Float.ofBits (.ofBitVec (b ^^^ 0x8000000000000000#64)) = -Float.ofBits (.ofBitVec b) := by
  apply toBits_inj
  rw [toBits_neg, toBits_ofBits_ofBitVec, toBits_ofBits_ofBitVec]
  unfold canon
  rw [isNaNBits_xor_sign]
  cases h : isNaNBits b
  · simp only [Bool.false_eq_true, ite_false, isNaNBits_xor_sign, h]
  · simp only [ite_true]; decide

/-- `isNaN` of the value of a pattern is `isNaNBits` of the pattern. -/
theorem isNaN_ofBits (b : BitVec 64) : (Float.ofBits (.ofBitVec b)).isNaN = isNaNBits b := by
  rw [isNaN_eq_isNaNBits, toBits_ofBits_ofBitVec]
  unfold canon
  split <;> simp_all

/-- The parity flag of `ucomisd`/`comisd`: set exactly when an operand is a NaN pattern. -/
theorem pf_cmpRflags (a b : BitVec 64) :
    (StatusFlags.ofRflags (FloatWidth.W64.cmpRflags a b)).pf =
      (isNaNBits a || isNaNBits b) := by
  rw [FloatWidth.cmpRflags, FloatBridge.F64.cmpRflags_eq, isNaN_ofBits, isNaN_ofBits]
  cases isNaNBits a || isNaNBits b
  · simp only [Bool.false_eq_true, ite_false]
    split
    · rfl
    · split <;> rfl
  · rw [ite_eq_left rfl]; rfl

theorem eq_toBits_iff (r : BitVec 64) (y : Float) :
    r = y.toBits.toBitVec ↔ canon r = r ∧ Float.ofBits (.ofBitVec r) = y := by
  constructor
  · rintro rfl; exact ⟨canon_toBits y, ofBits_ofBitVec_toBits y⟩
  · rintro ⟨hc, rfl⟩; rw [toBits_ofBits_ofBitVec, hc]

theorem eq_toBits_of_canon {r : BitVec 64} {y : Float} (hc : canon r = r)
    (hv : Float.ofBits (.ofBitVec r) = y) : r = y.toBits.toBitVec :=
  (eq_toBits_iff r y).2 ⟨hc, hv⟩

theorem eq_toBits_of_eq_canon {r s : BitVec 64} {y : Float} (h : r = canon s)
    (hv : Float.ofBits (.ofBitVec s) = y) : r = y.toBits.toBitVec := by
  rw [h, ← toBits_ofBits_ofBitVec, hv]

theorem holdsOut_iff (v : BitVec 128) (y : Float) :
    HoldsOut v y ↔
      canon (v.setWidth 64) = v.setWidth 64 ∧ Float.ofBits (.ofBitVec (v.setWidth 64)) = y :=
  eq_toBits_iff _ _

theorem comp_canon_of_eq {β : Sort _} {g : BitVec 64 → β} (H : Float → β)
    (h : ∀ b, g b = H (Float.ofBits (.ofBitVec b))) (b : BitVec 64) : g (canon b) = g b := by
  rw [h, h, ofBits_canon]

theorem canon_comp_of_eq {α : Sort _} {g : α → BitVec 64} (H : α → Float)
    (h : ∀ a, g a = (H a).toBits.toBitVec) (a : α) : canon (g a) = g a :=
  canon_of_eq_toBits (h a)

theorem toBits_ofBits_comp {g : BitVec 64 → BitVec 64} (hout : ∀ b, canon (g b) = g b)
    (hin : ∀ b, g (canon b) = g b) (b : BitVec 64) :
    (Float.ofBits (.ofBitVec (g (Float.ofBits (.ofBitVec b)).toBits.toBitVec))).toBits.toBitVec =
      g b := by
  rw [toBits_ofBits_ofBitVec, toBits_ofBits_ofBitVec, hin, hout]

theorem toBits_ofBits_comp₂ {g : BitVec 64 → BitVec 64 → BitVec 64}
    (hout : ∀ a b, canon (g a b) = g a b) (hin₁ : ∀ a b, g (canon a) b = g a b)
    (hin₂ : ∀ a b, g a (canon b) = g a b) (a b : BitVec 64) :
    (Float.ofBits (.ofBitVec (g (Float.ofBits (.ofBitVec a)).toBits.toBitVec
      (Float.ofBits (.ofBitVec b)).toBits.toBitVec))).toBits.toBitVec = g a b := by
  rw [toBits_ofBits_ofBitVec, toBits_ofBits_ofBitVec, toBits_ofBits_ofBitVec, hin₁, hin₂, hout]

end AsmExtern.F64
