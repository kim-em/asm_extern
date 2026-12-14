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
public import AsmExternal.ABI.Float32Bits
public import X86Float.Theory.Compare
import all Init.Data.SInt.Float32

@[expose] public section

/-!
# The bridge for `Float32`

Each theorem states, for bit patterns `a b : BitVec 32`, how Kraken's `X86Float.F32` operation
relates to Lean's `Float32` operation on `Float32.ofBits`. Since `Float32.ofBits` identifies all
NaNs, the arithmetic statements are bit-exact up to the NaN encoding: Lean's result is the
canonical NaN `0x7fc00000` whenever x86's result is any NaN. The conversions from integers are
bit-exact. The list of statements is published in `docs/floats.md`.
-/

open Float.Model UnpackedFloat
open X86Float

namespace AsmExternal.FloatBridge

theorem toX_binary32 (a : BitVec 32) : toX .binary32 a = a :=
  BitVec.eq_of_toNat_eq (toNat_toX .binary32 a)

theorem ofX_binary32 (a : BitVec 32) : ofX .binary32 a = a :=
  BitVec.eq_of_toNat_eq (toNat_ofX .binary32 a)

theorem model_ofBits (a : BitVec 32) :
    Float32.Model.ofBits (UInt32.ofBitVec a) = Float32.Model.pack (unpack .binary32 a) := rfl

theorem toModel_ofBits (u : UInt32) : (Float32.ofBits u).toModel = Float32.Model.ofBits u := rfl

theorem unpack_model_ofBits (a : BitVec 32) :
    (Float32.Model.ofBits (UInt32.ofBitVec a)).unpack = unpack .binary32 a := by
  simp only [Float32.Model.unpack, Float32.Model.ofBits, Float32.Model.pack, UInt32.toBitVec_ofBitVec]
  exact unpack_pack_unpack .binary32 a

theorem toModel_unpack (a : BitVec 32) :
    (Float32.ofBits (.ofBitVec a)).toModel.unpack = unpack .binary32 a := by
  rw [toModel_ofBits, unpack_model_ofBits]

/-- Turns a generic `pack` statement into one about `Float32.ofBits`. -/
theorem ofBits_eq_ofModel (u : UnpackedFloat) (r : BitVec 32)
    (h : pack .binary32 u = pack .binary32 (unpack .binary32 (ofX .binary32 r))) :
    Float32.ofBits (.ofBitVec r) = Float32.ofModel (Float32.Model.pack u) := by
  show Float32.ofModel _ = Float32.ofModel _
  congr 1
  show Float32.Model.ofBits (UInt32.ofBitVec r) = _
  rw [model_ofBits]
  simp only [Float32.Model.pack]
  congr 2
  rw [h, ofX_binary32]

/-- `addss` computes Lean's `Float32` addition, modulo the NaN encoding. -/
theorem F32.ofBits_add (a b : BitVec 32) :
    Float32.ofBits (.ofBitVec (X86Float.F32.add a b)) =
      Float32.ofBits (.ofBitVec a) + Float32.ofBits (.ofBitVec b) := by
  show _ = Float32.ofModel (Float32.Model.pack (UnpackedFloat.add _ _ _))
  rw [toModel_unpack, toModel_unpack]
  apply ofBits_eq_ofModel
  have h := pack_add .binary32 (by decide) a b
  rwa [toX_binary32, toX_binary32] at h

/-- `subss` computes Lean's `Float32` subtraction, modulo the NaN encoding. -/
theorem F32.ofBits_sub (a b : BitVec 32) :
    Float32.ofBits (.ofBitVec (X86Float.F32.sub a b)) =
      Float32.ofBits (.ofBitVec a) - Float32.ofBits (.ofBitVec b) := by
  show _ = Float32.ofModel (Float32.Model.pack (UnpackedFloat.sub _ _ _))
  rw [toModel_unpack, toModel_unpack]
  apply ofBits_eq_ofModel
  have h := pack_sub .binary32 (by decide) a b
  rwa [toX_binary32, toX_binary32] at h

/-- `mulss` computes Lean's `Float32` multiplication, modulo the NaN encoding. -/
theorem F32.ofBits_mul (a b : BitVec 32) :
    Float32.ofBits (.ofBitVec (X86Float.F32.mul a b)) =
      Float32.ofBits (.ofBitVec a) * Float32.ofBits (.ofBitVec b) := by
  show _ = Float32.ofModel (Float32.Model.pack (UnpackedFloat.mul _ _ _))
  rw [toModel_unpack, toModel_unpack]
  apply ofBits_eq_ofModel
  have h := pack_mul .binary32 (by decide) a b
  rwa [toX_binary32, toX_binary32] at h

/-- `divss` computes Lean's `Float32` division, modulo the NaN encoding. -/
theorem F32.ofBits_div (a b : BitVec 32) :
    Float32.ofBits (.ofBitVec (X86Float.F32.div a b)) =
      Float32.ofBits (.ofBitVec a) / Float32.ofBits (.ofBitVec b) := by
  show _ = Float32.ofModel (Float32.Model.pack (UnpackedFloat.div _ _ _))
  rw [toModel_unpack, toModel_unpack]
  apply ofBits_eq_ofModel
  have h := pack_div .binary32 (by decide) a b
  rwa [toX_binary32, toX_binary32] at h

/-- `sqrtss` computes Lean's `Float32.sqrt`, modulo the NaN encoding. -/
theorem F32.ofBits_sqrt (a : BitVec 32) :
    Float32.ofBits (.ofBitVec (X86Float.F32.sqrt a)) = (Float32.ofBits (.ofBitVec a)).sqrt := by
  show _ = Float32.ofModel (Float32.Model.pack (UnpackedFloat.sqrt _ _))
  rw [toModel_unpack]
  apply ofBits_eq_ofModel
  have h := pack_sqrt .binary32 (by decide) a
  rwa [toX_binary32] at h

/-! ### The same, on bits

With `AsmExternal.F32.toBits_ofBits`: the bits of Lean's result are those of x86's, with a NaN
replaced by the canonical NaN. -/

theorem F32.toBits_add (x y : Float32) :
    (x + y).toBits.toBitVec =
      AsmExternal.F32.canon (X86Float.F32.add x.toBits.toBitVec y.toBits.toBitVec) := by
  have h := F32.ofBits_add x.toBits.toBitVec y.toBits.toBitVec
  simp only [UInt32.ofBitVec_toBitVec, AsmExternal.F32.ofBits_toBits] at h
  rw [← h, AsmExternal.F32.toBits_ofBits, UInt32.toBitVec_ofBitVec]

theorem F32.toBits_sub (x y : Float32) :
    (x - y).toBits.toBitVec =
      AsmExternal.F32.canon (X86Float.F32.sub x.toBits.toBitVec y.toBits.toBitVec) := by
  have h := F32.ofBits_sub x.toBits.toBitVec y.toBits.toBitVec
  simp only [UInt32.ofBitVec_toBitVec, AsmExternal.F32.ofBits_toBits] at h
  rw [← h, AsmExternal.F32.toBits_ofBits, UInt32.toBitVec_ofBitVec]

theorem F32.toBits_mul (x y : Float32) :
    (x * y).toBits.toBitVec =
      AsmExternal.F32.canon (X86Float.F32.mul x.toBits.toBitVec y.toBits.toBitVec) := by
  have h := F32.ofBits_mul x.toBits.toBitVec y.toBits.toBitVec
  simp only [UInt32.ofBitVec_toBitVec, AsmExternal.F32.ofBits_toBits] at h
  rw [← h, AsmExternal.F32.toBits_ofBits, UInt32.toBitVec_ofBitVec]

theorem F32.toBits_div (x y : Float32) :
    (x / y).toBits.toBitVec =
      AsmExternal.F32.canon (X86Float.F32.div x.toBits.toBitVec y.toBits.toBitVec) := by
  have h := F32.ofBits_div x.toBits.toBitVec y.toBits.toBitVec
  simp only [UInt32.ofBitVec_toBitVec, AsmExternal.F32.ofBits_toBits] at h
  rw [← h, AsmExternal.F32.toBits_ofBits, UInt32.toBitVec_ofBitVec]

theorem F32.toBits_sqrt (x : Float32) :
    x.sqrt.toBits.toBitVec = AsmExternal.F32.canon (X86Float.F32.sqrt x.toBits.toBitVec) := by
  have h := F32.ofBits_sqrt x.toBits.toBitVec
  simp only [UInt32.ofBitVec_toBitVec, AsmExternal.F32.ofBits_toBits] at h
  rw [← h, AsmExternal.F32.toBits_ofBits, UInt32.toBitVec_ofBitVec]

/-! ### Comparisons -/

theorem compare_ofBits (a b : BitVec 32) :
    X86Float.F32.cmp a b =
      toCmp ((Float32.ofBits (.ofBitVec a)).toModel.unpack.compare
        (Float32.ofBits (.ofBitVec b)).toModel.unpack) := by
  rw [toModel_unpack, toModel_unpack]
  have h := cmp_eq .binary32 a b
  rwa [toX_binary32, toX_binary32] at h

theorem lt_iff_toCmp (x y : Float32) :
    x < y ↔ toCmp (x.toModel.unpack.compare y.toModel.unpack) = .lt := by
  change Float32.lt x y = true ↔ _
  unfold Float32.lt
  simp only [decide_eq_true_eq]
  change Float32.Model.lt _ _ = true ↔ _
  simp only [Float32.Model.lt, UnpackedFloat.lt]
  generalize UnpackedFloat.compare _ _ = o
  rcases o with _ | _ | _ | _ <;> simp [toCmp]

theorem le_iff_toCmp (x y : Float32) :
    x ≤ y ↔ toCmp (x.toModel.unpack.compare y.toModel.unpack) = .lt ∨
      toCmp (x.toModel.unpack.compare y.toModel.unpack) = .eq := by
  change Float32.le x y = true ↔ _
  unfold Float32.le
  simp only [decide_eq_true_eq]
  change Float32.Model.le _ _ = true ↔ _
  simp only [Float32.Model.le, UnpackedFloat.le]
  generalize UnpackedFloat.compare _ _ = o
  rcases o with _ | _ | _ | _ <;> simp [toCmp, Ordering.isLE]

theorem beq_iff_toCmp (x y : Float32) :
    (x == y) = true ↔ toCmp (x.toModel.unpack.compare y.toModel.unpack) = .eq := by
  change Float32.Model.beq _ _ = true ↔ _
  simp only [Float32.Model.beq, UnpackedFloat.beq]
  generalize UnpackedFloat.compare _ _ = o
  rcases o with _ | _ | _ | _ <;> simp [toCmp]

theorem unordered_iff_toCmp (x y : Float32) :
    toCmp (x.toModel.unpack.compare y.toModel.unpack) = .unordered ↔ x.isNaN ∨ y.isNaN := by
  change _ ↔ (Float32.Model.isNaN _ = true ∨ Float32.Model.isNaN _ = true)
  simp only [Float32.Model.isNaN]
  generalize x.toModel.unpack = u
  generalize y.toModel.unpack = v
  have h1 : ∀ o, toCmp o = .unordered ↔ o = none := by
    intro o; rcases o with _ | _ | _ | _ <;> simp [toCmp]
  rw [h1]
  unfold UnpackedFloat.compare
  split <;> simp_all [UnpackedFloat.isNaN]

/-- `ucomiss`/`comiss` report "below" (CF set, ZF clear) exactly when Lean's `<` holds. -/
theorem F32.lt_iff (a b : BitVec 32) :
    Float32.ofBits (.ofBitVec a) < Float32.ofBits (.ofBitVec b) ↔ X86Float.F32.cmp a b = .lt := by
  rw [compare_ofBits, lt_iff_toCmp]

theorem F32.le_iff (a b : BitVec 32) :
    Float32.ofBits (.ofBitVec a) ≤ Float32.ofBits (.ofBitVec b) ↔
      X86Float.F32.cmp a b = .lt ∨ X86Float.F32.cmp a b = .eq := by
  rw [compare_ofBits, le_iff_toCmp]

theorem F32.beq_iff (a b : BitVec 32) :
    (Float32.ofBits (.ofBitVec a) == Float32.ofBits (.ofBitVec b)) = true ↔
      X86Float.F32.cmp a b = .eq := by
  rw [compare_ofBits, beq_iff_toCmp]

theorem F32.cmp_unordered_iff (a b : BitVec 32) :
    X86Float.F32.cmp a b = .unordered ↔
      (Float32.ofBits (.ofBitVec a)).isNaN ∨ (Float32.ofBits (.ofBitVec b)).isNaN := by
  rw [compare_ofBits, unordered_iff_toCmp]

/-- The flags `ucomiss` and `comiss` write (ZF, PF, CF; OF, SF, AF cleared), in terms of Lean's
comparisons. -/
theorem F32.cmpRflags_eq (a b : BitVec 32) :
    X86Float.F32.cmpRflags a b = BitVec.ofNat 64
      (if (Float32.ofBits (.ofBitVec a)).isNaN || (Float32.ofBits (.ofBitVec b)).isNaN then 0x45
      else if Float32.ofBits (.ofBitVec a) < Float32.ofBits (.ofBitVec b) then 0x01
      else if (Float32.ofBits (.ofBitVec a) == Float32.ofBits (.ofBitVec b)) = true then 0x40
      else 0x00) := by
  have hu := F32.cmp_unordered_iff a b
  have hl := F32.lt_iff a b
  have he := F32.beq_iff a b
  simp only [X86Float.F32.cmpRflags]
  generalize X86Float.F32.cmp a b = c at hu hl he
  cases c <;> simp_all [Spec.Cmp.rflags]

/-- `minss` returns its first operand if it is below the second, and the second otherwise. -/
theorem F32.ofBits_min (a b : BitVec 32) :
    Float32.ofBits (.ofBitVec (X86Float.F32.min a b)) =
      if Float32.ofBits (.ofBitVec a) < Float32.ofBits (.ofBitVec b) then
        Float32.ofBits (.ofBitVec a) else Float32.ofBits (.ofBitVec b) := by
  have h : X86Float.F32.min a b = if X86Float.F32.cmp a b == .lt then a else b := rfl
  rw [h, apply_ite (fun z => Float32.ofBits (UInt32.ofBitVec z))]
  congr 1
  rw [F32.lt_iff]; simp

/-- `maxss` returns its first operand if it is above the second, and the second otherwise. -/
theorem F32.ofBits_max (a b : BitVec 32) :
    Float32.ofBits (.ofBitVec (X86Float.F32.max a b)) =
      if Float32.ofBits (.ofBitVec b) < Float32.ofBits (.ofBitVec a) then
        Float32.ofBits (.ofBitVec a) else Float32.ofBits (.ofBitVec b) := by
  have h : X86Float.F32.max a b = if X86Float.F32.cmp a b == .gt then a else b := rfl
  rw [h, apply_ite (fun z => Float32.ofBits (UInt32.ofBitVec z))]
  congr 1
  rw [F32.lt_iff]
  have : X86Float.F32.cmp b a = .lt ↔ X86Float.F32.cmp a b = .gt :=
    Spec.cmp_lt_iff_gt (f := X86Float.F32.fmt) b a
  rw [this]; simp

/-! ### Conversions to and from integers -/

/-- `cvtsi2ss` from a 32-bit register gives the bits of Lean's `Int32.toFloat32`. -/
theorem F32.toBits_int32ToFloat32 (n : BitVec 32) :
    (Int32.ofBitVec n).toFloat32.toBits.toBitVec = X86Float.F32.ofInt32 n :=
  BitVec.eq_of_toNat_eq (pack_ofInt .binary32 n.toInt)

/-- `cvtsi2ss` from a 64-bit register gives the bits of Lean's `Int64.toFloat32`. -/
theorem F32.toBits_int64ToFloat32 (n : BitVec 64) :
    (Int64.ofBitVec n).toFloat32.toBits.toBitVec = X86Float.F32.ofInt64 n :=
  BitVec.eq_of_toNat_eq (pack_ofInt .binary32 n.toInt)

theorem isNaN_ofBits (a : BitVec 32) :
    (Float32.ofBits (.ofBitVec a)).isNaN = (decode (f := X86Float.F32.fmt) a).isNaN := by
  change (Float32.ofBits (.ofBitVec a)).toModel.unpack.isNaN = _
  rw [toModel_unpack, unpack_eq_ofValue, toX_binary32]
  exact isNaN_ofValue .binary32 _

theorem sign_decode_binary32 (a : BitVec 32) : (decode (f := X86Float.F32.fmt) a).sign = a.msb := by
  refine (Ref.decode_sign (f := X86Float.F32.fmt) a).trans ?_
  rw [BitVec.msb_eq_decide]
  simp only [Bits.sign]
  have := a.isLt
  change (a.toNat / 2 ^ 31 % 2 == 1) = decide (2 ^ 31 ≤ a.toNat)
  by_cases h : 2 ^ 31 ≤ a.toNat
  · simp only [h, decide_true]; simp only [beq_iff_eq]; omega
  · simp only [h, decide_false]; simp only [beq_eq_false_iff_ne]; omega

/-- In range, `cvttss2si` to a 32-bit register computes Lean's `Float32.toInt32`: both truncate
toward zero. -/
theorem F32.toInt32_ofBits (a : BitVec 32) (t : Int)
    (h : Spec.toInt? X86Float.F32.fmt (-2 ^ 31) (2 ^ 31 - 1) a = some t) :
    (Float32.ofBits (.ofBitVec a)).toInt32.toInt = t ∧
      (Float32.ofBits (.ofBitVec a)).toInt32.toBitVec = X86Float.F32.cvtt32 a := by
  have h' := toInt_unpack_some .binary32 _ _ _ a (by rw [toX_binary32]; exact h)
  change (Int32.ofIntClamp (UnpackedFloat.toInt _ _ (Float32.ofBits (.ofBitVec a)).toModel.unpack)).toInt = t ∧
    (Int32.ofIntClamp (UnpackedFloat.toInt _ _ (Float32.ofBits (.ofBitVec a)).toModel.unpack)).toBitVec = _
  rw [toModel_unpack]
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
  simp only [X86Float.F32.cvtt32, X86Float.F32.cvtt32With, Spec.cvtt]
  rw [show (-(2 ^ (32 - 1) : Int)) = -2 ^ 31 from rfl, show ((2 : Int) ^ (32 - 1) - 1) = 2 ^ 31 - 1 from rfl, h]

/-- Out of range (NaN, infinity, or a truncation outside `Int32`), `cvttss2si` to a 32-bit register
gives the integer indefinite value `0x80000000`, while Lean's `Float32.toInt32` gives `0` for a NaN
and otherwise saturates according to the sign. The two agree exactly for negative inputs. -/
theorem F32.toInt32_ofBits_of_none (a : BitVec 32)
    (h : Spec.toInt? X86Float.F32.fmt (-2 ^ 31) (2 ^ 31 - 1) a = none) :
    X86Float.F32.cvtt32 a = Spec.intIndefinite 32 ∧
      (Float32.ofBits (.ofBitVec a)).toInt32 =
        if (Float32.ofBits (.ofBitVec a)).isNaN then 0
        else if a.msb then Int32.minValue else Int32.maxValue := by
  refine ⟨?_, ?_⟩
  · simp only [X86Float.F32.cvtt32, X86Float.F32.cvtt32With, Spec.cvtt]
    rw [show (-(2 ^ (32 - 1) : Int)) = -2 ^ 31 from rfl,
      show ((2 : Int) ^ (32 - 1) - 1) = 2 ^ 31 - 1 from rfl, h]
  · have hn := toInt_unpack_none .binary32 (-2 ^ 31) (2 ^ 31 - 1) (by decide) (by decide) a
      (by rw [toX_binary32]; exact h)
    rw [toX_binary32] at hn
    change Int32.ofIntClamp (UnpackedFloat.toInt _ _ (Float32.ofBits (.ofBitVec a)).toModel.unpack) = _
    rw [toModel_unpack, isNaN_ofBits, ← sign_decode_binary32,
      show Int32.minValue.toInt = -2 ^ 31 from rfl, show Int32.maxValue.toInt = 2 ^ 31 - 1 from rfl]
    obtain ⟨n1, n2, n3⟩ := hn
    change _ = if (decode (f := x86 .binary32) a).isNaN then 0
      else if (decode (f := x86 .binary32) a).sign then Int32.minValue else Int32.maxValue
    cases hN : (decode (f := x86 .binary32) a).isNaN
    · cases hS : (decode (f := x86 .binary32) a).sign
      · simp only [Bool.false_eq_true, ite_false]
        exact int32_ofIntClamp_ge _ (n3 hN hS)
      · simp only [Bool.false_eq_true, ite_false, ite_true]
        exact int32_ofIntClamp_le _ (n2 hN hS)
    · simp only [ite_true]
      rw [n1 hN]; decide

/-- In range, `cvttss2si` to a 64-bit register computes Lean's `Float32.toInt64`: both truncate
toward zero. -/
theorem F32.toInt64_ofBits (a : BitVec 32) (t : Int)
    (h : Spec.toInt? X86Float.F32.fmt (-2 ^ 63) (2 ^ 63 - 1) a = some t) :
    (Float32.ofBits (.ofBitVec a)).toInt64.toInt = t ∧
      (Float32.ofBits (.ofBitVec a)).toInt64.toBitVec = X86Float.F32.cvtt64 a := by
  have h' := toInt_unpack_some .binary32 _ _ _ a (by rw [toX_binary32]; exact h)
  change (Int64.ofIntClamp (UnpackedFloat.toInt _ _ (Float32.ofBits (.ofBitVec a)).toModel.unpack)).toInt = t ∧
    (Int64.ofIntClamp (UnpackedFloat.toInt _ _ (Float32.ofBits (.ofBitVec a)).toModel.unpack)).toBitVec = _
  rw [toModel_unpack]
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
  simp only [X86Float.F32.cvtt64, X86Float.F32.cvtt64With, Spec.cvtt]
  rw [show (-(2 ^ (64 - 1) : Int)) = -2 ^ 63 from rfl, show ((2 : Int) ^ (64 - 1) - 1) = 2 ^ 63 - 1 from rfl, h]

/-- Out of range (NaN, infinity, or a truncation outside `Int64`), `cvttss2si` to a 64-bit register
gives the integer indefinite value `0x8000000000000000`, while Lean's `Float32.toInt64` gives `0` for a NaN
and otherwise saturates according to the sign. The two agree exactly for negative inputs. -/
theorem F32.toInt64_ofBits_of_none (a : BitVec 32)
    (h : Spec.toInt? X86Float.F32.fmt (-2 ^ 63) (2 ^ 63 - 1) a = none) :
    X86Float.F32.cvtt64 a = Spec.intIndefinite 64 ∧
      (Float32.ofBits (.ofBitVec a)).toInt64 =
        if (Float32.ofBits (.ofBitVec a)).isNaN then 0
        else if a.msb then Int64.minValue else Int64.maxValue := by
  refine ⟨?_, ?_⟩
  · simp only [X86Float.F32.cvtt64, X86Float.F32.cvtt64With, Spec.cvtt]
    rw [show (-(2 ^ (64 - 1) : Int)) = -2 ^ 63 from rfl,
      show ((2 : Int) ^ (64 - 1) - 1) = 2 ^ 63 - 1 from rfl, h]
  · have hn := toInt_unpack_none .binary32 (-2 ^ 63) (2 ^ 63 - 1) (by decide) (by decide) a
      (by rw [toX_binary32]; exact h)
    rw [toX_binary32] at hn
    change Int64.ofIntClamp (UnpackedFloat.toInt _ _ (Float32.ofBits (.ofBitVec a)).toModel.unpack) = _
    rw [toModel_unpack, isNaN_ofBits, ← sign_decode_binary32,
      show Int64.minValue.toInt = -2 ^ 63 from rfl, show Int64.maxValue.toInt = 2 ^ 63 - 1 from rfl]
    obtain ⟨n1, n2, n3⟩ := hn
    change _ = if (decode (f := x86 .binary32) a).isNaN then 0
      else if (decode (f := x86 .binary32) a).sign then Int64.minValue else Int64.maxValue
    cases hN : (decode (f := x86 .binary32) a).isNaN
    · cases hS : (decode (f := x86 .binary32) a).sign
      · simp only [Bool.false_eq_true, ite_false]
        exact int64_ofIntClamp_ge _ (n3 hN hS)
      · simp only [Bool.false_eq_true, ite_false, ite_true]
        exact int64_ofIntClamp_le _ (n2 hN hS)
    · simp only [ite_true]
      rw [n1 hN]; decide

end AsmExternal.FloatBridge
