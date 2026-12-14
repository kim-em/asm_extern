/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExternal.FloatBridge.Div
public import AsmExternal.FloatBridge.Cmp
public import AsmExternal.FloatBridge.Conv
public import AsmExternal.FloatBridge.Sqrt
public import X86Float.API
public import AsmExternal.ABI.FloatBits
public import X86Float.Theory.Compare
import all Init.Data.SInt.Float

@[expose] public section

/-!
# The bridge for `Float`

The binary64 counterpart of `AsmExternal.FloatBridge.Float32`, for `X86Float.F64` and Lean's
`Float`. NaN results are identified with the canonical NaN `0x7ff8000000000000`.
-/

open Float.Model UnpackedFloat
open X86Float

namespace AsmExternal.FloatBridge

theorem toX_binary64 (a : BitVec 64) : toX .binary64 a = a :=
  BitVec.eq_of_toNat_eq (toNat_toX .binary64 a)

theorem ofX_binary64 (a : BitVec 64) : ofX .binary64 a = a :=
  BitVec.eq_of_toNat_eq (toNat_ofX .binary64 a)

theorem model_ofBits64 (a : BitVec 64) :
    Float.Model.ofBits (UInt64.ofBitVec a) = Float.Model.pack (unpack .binary64 a) := rfl

theorem toModel_ofBits64 (u : UInt64) : (Float.ofBits u).toModel = Float.Model.ofBits u := rfl

theorem unpack_model_ofBits64 (a : BitVec 64) :
    (Float.Model.ofBits (UInt64.ofBitVec a)).unpack = unpack .binary64 a := by
  simp only [Float.Model.unpack, Float.Model.ofBits, Float.Model.pack, UInt64.toBitVec_ofBitVec]
  exact unpack_pack_unpack .binary64 a

theorem toModel_unpack64 (a : BitVec 64) :
    (Float.ofBits (.ofBitVec a)).toModel.unpack = unpack .binary64 a := by
  rw [toModel_ofBits64, unpack_model_ofBits64]

/-- Turns a generic `pack` statement into one about `Float.ofBits`. -/
theorem ofBits_eq_ofModel64 (u : UnpackedFloat) (r : BitVec 64)
    (h : pack .binary64 u = pack .binary64 (unpack .binary64 (ofX .binary64 r))) :
    Float.ofBits (.ofBitVec r) = Float.ofModel (Float.Model.pack u) := by
  show Float.ofModel _ = Float.ofModel _
  congr 1
  show Float.Model.ofBits (UInt64.ofBitVec r) = _
  rw [model_ofBits64]
  simp only [Float.Model.pack]
  congr 2
  rw [h, ofX_binary64]

/-- `addsd` computes Lean's `Float` addition, modulo the NaN encoding. -/
theorem F64.ofBits_add (a b : BitVec 64) :
    Float.ofBits (.ofBitVec (X86Float.F64.add a b)) =
      Float.ofBits (.ofBitVec a) + Float.ofBits (.ofBitVec b) := by
  show _ = Float.ofModel (Float.Model.pack (UnpackedFloat.add _ _ _))
  rw [toModel_unpack64, toModel_unpack64]
  apply ofBits_eq_ofModel64
  have h := pack_add .binary64 (by decide) a b
  rwa [toX_binary64, toX_binary64] at h

/-- `subsd` computes Lean's `Float` subtraction, modulo the NaN encoding. -/
theorem F64.ofBits_sub (a b : BitVec 64) :
    Float.ofBits (.ofBitVec (X86Float.F64.sub a b)) =
      Float.ofBits (.ofBitVec a) - Float.ofBits (.ofBitVec b) := by
  show _ = Float.ofModel (Float.Model.pack (UnpackedFloat.sub _ _ _))
  rw [toModel_unpack64, toModel_unpack64]
  apply ofBits_eq_ofModel64
  have h := pack_sub .binary64 (by decide) a b
  rwa [toX_binary64, toX_binary64] at h

/-- `mulsd` computes Lean's `Float` multiplication, modulo the NaN encoding. -/
theorem F64.ofBits_mul (a b : BitVec 64) :
    Float.ofBits (.ofBitVec (X86Float.F64.mul a b)) =
      Float.ofBits (.ofBitVec a) * Float.ofBits (.ofBitVec b) := by
  show _ = Float.ofModel (Float.Model.pack (UnpackedFloat.mul _ _ _))
  rw [toModel_unpack64, toModel_unpack64]
  apply ofBits_eq_ofModel64
  have h := pack_mul .binary64 (by decide) a b
  rwa [toX_binary64, toX_binary64] at h

/-- `divsd` computes Lean's `Float` division, modulo the NaN encoding. -/
theorem F64.ofBits_div (a b : BitVec 64) :
    Float.ofBits (.ofBitVec (X86Float.F64.div a b)) =
      Float.ofBits (.ofBitVec a) / Float.ofBits (.ofBitVec b) := by
  show _ = Float.ofModel (Float.Model.pack (UnpackedFloat.div _ _ _))
  rw [toModel_unpack64, toModel_unpack64]
  apply ofBits_eq_ofModel64
  have h := pack_div .binary64 (by decide) a b
  rwa [toX_binary64, toX_binary64] at h

/-- `sqrtsd` computes Lean's `Float.sqrt`, modulo the NaN encoding. -/
theorem F64.ofBits_sqrt (a : BitVec 64) :
    Float.ofBits (.ofBitVec (X86Float.F64.sqrt a)) = (Float.ofBits (.ofBitVec a)).sqrt := by
  show _ = Float.ofModel (Float.Model.pack (UnpackedFloat.sqrt _ _))
  rw [toModel_unpack64]
  apply ofBits_eq_ofModel64
  have h := pack_sqrt .binary64 (by decide) a
  rwa [toX_binary64] at h

/-! ### The same, on bits

With `AsmExternal.F64.toBits_ofBits`: the bits of Lean's result are those of x86's, with a NaN
replaced by the canonical NaN. -/

theorem F64.toBits_add (x y : Float) :
    (x + y).toBits.toBitVec =
      AsmExternal.F64.canon (X86Float.F64.add x.toBits.toBitVec y.toBits.toBitVec) := by
  have h := F64.ofBits_add x.toBits.toBitVec y.toBits.toBitVec
  simp only [UInt64.ofBitVec_toBitVec, AsmExternal.F64.ofBits_toBits] at h
  rw [← h, AsmExternal.F64.toBits_ofBits, UInt64.toBitVec_ofBitVec]

theorem F64.toBits_sub (x y : Float) :
    (x - y).toBits.toBitVec =
      AsmExternal.F64.canon (X86Float.F64.sub x.toBits.toBitVec y.toBits.toBitVec) := by
  have h := F64.ofBits_sub x.toBits.toBitVec y.toBits.toBitVec
  simp only [UInt64.ofBitVec_toBitVec, AsmExternal.F64.ofBits_toBits] at h
  rw [← h, AsmExternal.F64.toBits_ofBits, UInt64.toBitVec_ofBitVec]

theorem F64.toBits_mul (x y : Float) :
    (x * y).toBits.toBitVec =
      AsmExternal.F64.canon (X86Float.F64.mul x.toBits.toBitVec y.toBits.toBitVec) := by
  have h := F64.ofBits_mul x.toBits.toBitVec y.toBits.toBitVec
  simp only [UInt64.ofBitVec_toBitVec, AsmExternal.F64.ofBits_toBits] at h
  rw [← h, AsmExternal.F64.toBits_ofBits, UInt64.toBitVec_ofBitVec]

theorem F64.toBits_div (x y : Float) :
    (x / y).toBits.toBitVec =
      AsmExternal.F64.canon (X86Float.F64.div x.toBits.toBitVec y.toBits.toBitVec) := by
  have h := F64.ofBits_div x.toBits.toBitVec y.toBits.toBitVec
  simp only [UInt64.ofBitVec_toBitVec, AsmExternal.F64.ofBits_toBits] at h
  rw [← h, AsmExternal.F64.toBits_ofBits, UInt64.toBitVec_ofBitVec]

theorem F64.toBits_sqrt (x : Float) :
    x.sqrt.toBits.toBitVec = AsmExternal.F64.canon (X86Float.F64.sqrt x.toBits.toBitVec) := by
  have h := F64.ofBits_sqrt x.toBits.toBitVec
  simp only [UInt64.ofBitVec_toBitVec, AsmExternal.F64.ofBits_toBits] at h
  rw [← h, AsmExternal.F64.toBits_ofBits, UInt64.toBitVec_ofBitVec]

/-! ### Comparisons -/

theorem compare_ofBits64 (a b : BitVec 64) :
    X86Float.F64.cmp a b =
      toCmp ((Float.ofBits (.ofBitVec a)).toModel.unpack.compare
        (Float.ofBits (.ofBitVec b)).toModel.unpack) := by
  rw [toModel_unpack64, toModel_unpack64]
  have h := cmp_eq .binary64 a b
  rwa [toX_binary64, toX_binary64] at h

theorem lt_iff_toCmp64 (x y : Float) :
    x < y ↔ toCmp (x.toModel.unpack.compare y.toModel.unpack) = .lt := by
  change Float.lt x y = true ↔ _
  unfold Float.lt
  simp only [decide_eq_true_eq]
  change Float.Model.lt _ _ = true ↔ _
  simp only [Float.Model.lt, UnpackedFloat.lt]
  generalize UnpackedFloat.compare _ _ = o
  rcases o with _ | _ | _ | _ <;> simp [toCmp]

theorem le_iff_toCmp64 (x y : Float) :
    x ≤ y ↔ toCmp (x.toModel.unpack.compare y.toModel.unpack) = .lt ∨
      toCmp (x.toModel.unpack.compare y.toModel.unpack) = .eq := by
  change Float.le x y = true ↔ _
  unfold Float.le
  simp only [decide_eq_true_eq]
  change Float.Model.le _ _ = true ↔ _
  simp only [Float.Model.le, UnpackedFloat.le]
  generalize UnpackedFloat.compare _ _ = o
  rcases o with _ | _ | _ | _ <;> simp [toCmp, Ordering.isLE]

theorem beq_iff_toCmp64 (x y : Float) :
    (x == y) = true ↔ toCmp (x.toModel.unpack.compare y.toModel.unpack) = .eq := by
  change Float.Model.beq _ _ = true ↔ _
  simp only [Float.Model.beq, UnpackedFloat.beq]
  generalize UnpackedFloat.compare _ _ = o
  rcases o with _ | _ | _ | _ <;> simp [toCmp]

theorem unordered_iff_toCmp64 (x y : Float) :
    toCmp (x.toModel.unpack.compare y.toModel.unpack) = .unordered ↔ x.isNaN ∨ y.isNaN := by
  change _ ↔ (Float.Model.isNaN _ = true ∨ Float.Model.isNaN _ = true)
  simp only [Float.Model.isNaN]
  generalize x.toModel.unpack = u
  generalize y.toModel.unpack = v
  have h1 : ∀ o, toCmp o = .unordered ↔ o = none := by
    intro o; rcases o with _ | _ | _ | _ <;> simp [toCmp]
  rw [h1]
  unfold UnpackedFloat.compare
  split <;> simp_all [UnpackedFloat.isNaN]

/-- `ucomisd`/`comisd` report "below" (CF set, ZF clear) exactly when Lean's `<` holds. -/
theorem F64.lt_iff (a b : BitVec 64) :
    Float.ofBits (.ofBitVec a) < Float.ofBits (.ofBitVec b) ↔ X86Float.F64.cmp a b = .lt := by
  rw [compare_ofBits64, lt_iff_toCmp64]

theorem F64.le_iff (a b : BitVec 64) :
    Float.ofBits (.ofBitVec a) ≤ Float.ofBits (.ofBitVec b) ↔
      X86Float.F64.cmp a b = .lt ∨ X86Float.F64.cmp a b = .eq := by
  rw [compare_ofBits64, le_iff_toCmp64]

theorem F64.beq_iff (a b : BitVec 64) :
    (Float.ofBits (.ofBitVec a) == Float.ofBits (.ofBitVec b)) = true ↔
      X86Float.F64.cmp a b = .eq := by
  rw [compare_ofBits64, beq_iff_toCmp64]

theorem F64.cmp_unordered_iff (a b : BitVec 64) :
    X86Float.F64.cmp a b = .unordered ↔
      (Float.ofBits (.ofBitVec a)).isNaN ∨ (Float.ofBits (.ofBitVec b)).isNaN := by
  rw [compare_ofBits64, unordered_iff_toCmp64]

/-- The flags `ucomisd` and `comisd` write (ZF, PF, CF; OF, SF, AF cleared), in terms of Lean's
comparisons. -/
theorem F64.cmpRflags_eq (a b : BitVec 64) :
    X86Float.F64.cmpRflags a b = BitVec.ofNat 64
      (if (Float.ofBits (.ofBitVec a)).isNaN || (Float.ofBits (.ofBitVec b)).isNaN then 0x45
      else if Float.ofBits (.ofBitVec a) < Float.ofBits (.ofBitVec b) then 0x01
      else if (Float.ofBits (.ofBitVec a) == Float.ofBits (.ofBitVec b)) = true then 0x40
      else 0x00) := by
  have hu := F64.cmp_unordered_iff a b
  have hl := F64.lt_iff a b
  have he := F64.beq_iff a b
  simp only [X86Float.F64.cmpRflags]
  generalize X86Float.F64.cmp a b = c at hu hl he
  cases c <;> simp_all [Spec.Cmp.rflags]

/-- `minsd` returns its first operand if it is below the second, and the second otherwise. -/
theorem F64.ofBits_min (a b : BitVec 64) :
    Float.ofBits (.ofBitVec (X86Float.F64.min a b)) =
      if Float.ofBits (.ofBitVec a) < Float.ofBits (.ofBitVec b) then
        Float.ofBits (.ofBitVec a) else Float.ofBits (.ofBitVec b) := by
  have h : X86Float.F64.min a b = if X86Float.F64.cmp a b == .lt then a else b := rfl
  rw [h, apply_ite (fun z => Float.ofBits (UInt64.ofBitVec z))]
  congr 1
  rw [F64.lt_iff]; simp

/-- `maxsd` returns its first operand if it is above the second, and the second otherwise. -/
theorem F64.ofBits_max (a b : BitVec 64) :
    Float.ofBits (.ofBitVec (X86Float.F64.max a b)) =
      if Float.ofBits (.ofBitVec b) < Float.ofBits (.ofBitVec a) then
        Float.ofBits (.ofBitVec a) else Float.ofBits (.ofBitVec b) := by
  have h : X86Float.F64.max a b = if X86Float.F64.cmp a b == .gt then a else b := rfl
  rw [h, apply_ite (fun z => Float.ofBits (UInt64.ofBitVec z))]
  congr 1
  rw [F64.lt_iff]
  have : X86Float.F64.cmp b a = .lt ↔ X86Float.F64.cmp a b = .gt :=
    Spec.cmp_lt_iff_gt (f := X86Float.F64.fmt) b a
  rw [this]; simp

/-! ### Conversions to and from integers -/

/-- `cvtsi2sd` from a 32-bit register gives the bits of Lean's `Int32.toFloat`. -/
theorem F64.toBits_int32ToFloat (n : BitVec 32) :
    (Int32.ofBitVec n).toFloat.toBits.toBitVec = X86Float.F64.ofInt32 n :=
  BitVec.eq_of_toNat_eq (pack_ofInt .binary64 n.toInt)

/-- `cvtsi2sd` from a 64-bit register gives the bits of Lean's `Int64.toFloat`. -/
theorem F64.toBits_int64ToFloat (n : BitVec 64) :
    (Int64.ofBitVec n).toFloat.toBits.toBitVec = X86Float.F64.ofInt64 n :=
  BitVec.eq_of_toNat_eq (pack_ofInt .binary64 n.toInt)

theorem isNaN_ofBits64 (a : BitVec 64) :
    (Float.ofBits (.ofBitVec a)).isNaN = (decode (f := X86Float.F64.fmt) a).isNaN := by
  change (Float.ofBits (.ofBitVec a)).toModel.unpack.isNaN = _
  rw [toModel_unpack64, unpack_eq_ofValue, toX_binary64]
  exact isNaN_ofValue .binary64 _

theorem sign_decode_binary64 (a : BitVec 64) : (decode (f := X86Float.F64.fmt) a).sign = a.msb := by
  refine (Ref.decode_sign (f := X86Float.F64.fmt) a).trans ?_
  rw [BitVec.msb_eq_decide]
  simp only [Bits.sign]
  have := a.isLt
  change (a.toNat / 2 ^ 63 % 2 == 1) = decide (2 ^ 63 ≤ a.toNat)
  by_cases h : 2 ^ 63 ≤ a.toNat
  · simp only [h, decide_true]; simp only [beq_iff_eq]; omega
  · simp only [h, decide_false]; simp only [beq_eq_false_iff_ne]; omega

/-- In range, `cvttsd2si` to a 32-bit register computes Lean's `Float.toInt32`: both truncate
toward zero. -/
theorem F64.toInt32_ofBits (a : BitVec 64) (t : Int)
    (h : Spec.toInt? X86Float.F64.fmt (-2 ^ 31) (2 ^ 31 - 1) a = some t) :
    (Float.ofBits (.ofBitVec a)).toInt32.toInt = t ∧
      (Float.ofBits (.ofBitVec a)).toInt32.toBitVec = X86Float.F64.cvtt32 a := by
  have h' := toInt_unpack_some .binary64 _ _ _ a (by rw [toX_binary64]; exact h)
  change (Int32.ofIntClamp (UnpackedFloat.toInt _ _ (Float.ofBits (.ofBitVec a)).toModel.unpack)).toInt = t ∧
    (Int32.ofIntClamp (UnpackedFloat.toInt _ _ (Float.ofBits (.ofBitVec a)).toModel.unpack)).toBitVec = _
  rw [toModel_unpack64]
  obtain ⟨h1, h2, h3⟩ := h'
  rw [show Int32.minValue.toInt = -2 ^ 31 from rfl, show Int32.maxValue.toInt = 2 ^ 31 - 1 from rfl,
    h1]
  refine ⟨Int32.toInt_ofIntClamp (by rw [Int32.toInt_minValue]; omega)
    (by rw [Int32.toInt_maxValue]; omega), ?_⟩
  have hc : Int32.ofIntClamp t = Int32.ofInt t := by
    have hl : Int32.minValue.toInt ≤ t := by rw [Int32.toInt_minValue]; omega
    have hr : t ≤ Int32.maxValue.toInt := by rw [Int32.toInt_maxValue]; omega
    simp only [Int32.ofIntClamp, Int32.ofIntLE, hl, hr, ↓reduceDIte]
  rw [hc, Int32.toBitVec_ofInt]
  simp only [X86Float.F64.cvtt32, X86Float.F64.cvtt32With, Spec.cvtt]
  rw [show (-(2 ^ (32 - 1) : Int)) = -2 ^ 31 from rfl, show ((2 : Int) ^ (32 - 1) - 1) = 2 ^ 31 - 1 from rfl, h]

/-- Out of range (NaN, infinity, or a truncation outside `Int32`), `cvttsd2si` to a 32-bit register
gives the integer indefinite value `0x80000000`, while Lean's `Float.toInt32` gives `0` for a NaN
and otherwise saturates according to the sign. The two agree exactly for negative inputs. -/
theorem F64.toInt32_ofBits_of_none (a : BitVec 64)
    (h : Spec.toInt? X86Float.F64.fmt (-2 ^ 31) (2 ^ 31 - 1) a = none) :
    X86Float.F64.cvtt32 a = Spec.intIndefinite 32 ∧
      (Float.ofBits (.ofBitVec a)).toInt32 =
        if (Float.ofBits (.ofBitVec a)).isNaN then 0
        else if a.msb then Int32.minValue else Int32.maxValue := by
  refine ⟨?_, ?_⟩
  · simp only [X86Float.F64.cvtt32, X86Float.F64.cvtt32With, Spec.cvtt]
    rw [show (-(2 ^ (32 - 1) : Int)) = -2 ^ 31 from rfl,
      show ((2 : Int) ^ (32 - 1) - 1) = 2 ^ 31 - 1 from rfl, h]
  · have hn := toInt_unpack_none .binary64 (-2 ^ 31) (2 ^ 31 - 1) (by decide) (by decide) a
      (by rw [toX_binary64]; exact h)
    rw [toX_binary64] at hn
    change Int32.ofIntClamp (UnpackedFloat.toInt _ _ (Float.ofBits (.ofBitVec a)).toModel.unpack) = _
    rw [toModel_unpack64, isNaN_ofBits64, ← sign_decode_binary64,
      show Int32.minValue.toInt = -2 ^ 31 from rfl, show Int32.maxValue.toInt = 2 ^ 31 - 1 from rfl]
    obtain ⟨n1, n2, n3⟩ := hn
    change _ = if (decode (f := x86 .binary64) a).isNaN then 0
      else if (decode (f := x86 .binary64) a).sign then Int32.minValue else Int32.maxValue
    cases hN : (decode (f := x86 .binary64) a).isNaN
    · cases hS : (decode (f := x86 .binary64) a).sign
      · simp only [Bool.false_eq_true, ite_false]
        exact int32_ofIntClamp_ge _ (n3 hN hS)
      · simp only [Bool.false_eq_true, ite_false, ite_true]
        exact int32_ofIntClamp_le _ (n2 hN hS)
    · simp only [ite_true]
      rw [n1 hN]; decide

/-- In range, `cvttsd2si` to a 64-bit register computes Lean's `Float.toInt64`: both truncate
toward zero. -/
theorem F64.toInt64_ofBits (a : BitVec 64) (t : Int)
    (h : Spec.toInt? X86Float.F64.fmt (-2 ^ 63) (2 ^ 63 - 1) a = some t) :
    (Float.ofBits (.ofBitVec a)).toInt64.toInt = t ∧
      (Float.ofBits (.ofBitVec a)).toInt64.toBitVec = X86Float.F64.cvtt64 a := by
  have h' := toInt_unpack_some .binary64 _ _ _ a (by rw [toX_binary64]; exact h)
  change (Int64.ofIntClamp (UnpackedFloat.toInt _ _ (Float.ofBits (.ofBitVec a)).toModel.unpack)).toInt = t ∧
    (Int64.ofIntClamp (UnpackedFloat.toInt _ _ (Float.ofBits (.ofBitVec a)).toModel.unpack)).toBitVec = _
  rw [toModel_unpack64]
  obtain ⟨h1, h2, h3⟩ := h'
  rw [show Int64.minValue.toInt = -2 ^ 63 from rfl, show Int64.maxValue.toInt = 2 ^ 63 - 1 from rfl,
    h1]
  refine ⟨Int64.toInt_ofIntClamp (by rw [Int64.toInt_minValue]; omega)
    (by rw [Int64.toInt_maxValue]; omega), ?_⟩
  have hc : Int64.ofIntClamp t = Int64.ofInt t := by
    have hl : Int64.minValue.toInt ≤ t := by rw [Int64.toInt_minValue]; omega
    have hr : t ≤ Int64.maxValue.toInt := by rw [Int64.toInt_maxValue]; omega
    simp only [Int64.ofIntClamp, Int64.ofIntLE, hl, hr, ↓reduceDIte]
  rw [hc, Int64.toBitVec_ofInt]
  simp only [X86Float.F64.cvtt64, X86Float.F64.cvtt64With, Spec.cvtt]
  rw [show (-(2 ^ (64 - 1) : Int)) = -2 ^ 63 from rfl, show ((2 : Int) ^ (64 - 1) - 1) = 2 ^ 63 - 1 from rfl, h]

/-- Out of range (NaN, infinity, or a truncation outside `Int64`), `cvttsd2si` to a 64-bit register
gives the integer indefinite value `0x8000000000000000`, while Lean's `Float.toInt64` gives `0` for a NaN
and otherwise saturates according to the sign. The two agree exactly for negative inputs. -/
theorem F64.toInt64_ofBits_of_none (a : BitVec 64)
    (h : Spec.toInt? X86Float.F64.fmt (-2 ^ 63) (2 ^ 63 - 1) a = none) :
    X86Float.F64.cvtt64 a = Spec.intIndefinite 64 ∧
      (Float.ofBits (.ofBitVec a)).toInt64 =
        if (Float.ofBits (.ofBitVec a)).isNaN then 0
        else if a.msb then Int64.minValue else Int64.maxValue := by
  refine ⟨?_, ?_⟩
  · simp only [X86Float.F64.cvtt64, X86Float.F64.cvtt64With, Spec.cvtt]
    rw [show (-(2 ^ (64 - 1) : Int)) = -2 ^ 63 from rfl,
      show ((2 : Int) ^ (64 - 1) - 1) = 2 ^ 63 - 1 from rfl, h]
  · have hn := toInt_unpack_none .binary64 (-2 ^ 63) (2 ^ 63 - 1) (by decide) (by decide) a
      (by rw [toX_binary64]; exact h)
    rw [toX_binary64] at hn
    change Int64.ofIntClamp (UnpackedFloat.toInt _ _ (Float.ofBits (.ofBitVec a)).toModel.unpack) = _
    rw [toModel_unpack64, isNaN_ofBits64, ← sign_decode_binary64,
      show Int64.minValue.toInt = -2 ^ 63 from rfl, show Int64.maxValue.toInt = 2 ^ 63 - 1 from rfl]
    obtain ⟨n1, n2, n3⟩ := hn
    change _ = if (decode (f := x86 .binary64) a).isNaN then 0
      else if (decode (f := x86 .binary64) a).sign then Int64.minValue else Int64.maxValue
    cases hN : (decode (f := x86 .binary64) a).isNaN
    · cases hS : (decode (f := x86 .binary64) a).sign
      · simp only [Bool.false_eq_true, ite_false]
        exact int64_ofIntClamp_ge _ (n3 hN hS)
      · simp only [Bool.false_eq_true, ite_false, ite_true]
        exact int64_ofIntClamp_le _ (n2 hN hS)
    · simp only [ite_true]
      rw [n1 hN]; decide

end AsmExternal.FloatBridge
