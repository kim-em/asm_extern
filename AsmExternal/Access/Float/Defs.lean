/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExternal.Access.Defs
public import AsmExternal.FloatProfile
import all Kraken.Separation

/-!
# The float access rule: reads of the constants

`docs/floats.md` §6.3. `SafeR ok P e` is `IntProfile.Safe P e` with reads allowed in spans that
satisfy `ok`; writes and `nonmem_*` effects are still forbidden. For the float profile, `ok` is
`InConsts base n`: every address of the span is one of the `n` constant bytes at `base` (addresses
modulo 2^64, so a span that `require_access` splits at 2^64 is covered piece by piece).

A constant load (`load_const`) reads `[L, L + k)`, with `L` a tail label at offset `o` and
`o + k ≤ n`. If data memory holds the constants (`HasConsts`), `Mem.loadInt` succeeds, so the load
issues exactly that read and no `nonmem_load`, and leaves the state as it was.
-/

open Kraken (Labels label!)
open Kraken.X64
open Std.ExtHashMap

@[expose] public section

namespace AsmExternal.FloatProfile

open IntProfile (Safe)

/-- `Safe` with reads allowed in `ok` spans; writes and `nonmem_*` are still forbidden. -/
def SafeR {Data : Type} (ok : Std.Rco Kraken.AddressBound → Prop)
    (P : Kraken.MachineState Data → Prop) : Kraken.Effects Data → Prop
  | .done st => P st
  | .require_read_access sp k => ok sp ∧ SafeR ok P (k ())
  | .require_write_access _ _ => False
  | .nonmem_load .. | .nonmem_store .. => False
  | .require_exec_access _ k => SafeR ok P (k ())
  | @Kraken.Effects.undefined _ α _ k => ∀ v : α, SafeR ok P (k v)
  | .unimplemented _ | .gp_unaligned .. | .divide_error | .unaligned_sp _ => True

section
variable {Data : Type} {ok : Std.Rco Kraken.AddressBound → Prop}
  {P : Kraken.MachineState Data → Prop}

@[simp] theorem safeR_done (st) : SafeR ok P (.done st) ↔ P st := .rfl
@[simp] theorem safeR_exec (p : Std.Rco Int64) (k : Unit → Kraken.Effects Data) :
    SafeR ok P (.require_exec_access p k) ↔ SafeR ok P (k ()) := .rfl
@[simp] theorem safeR_read (sp) (k : Unit → Kraken.Effects Data) :
    SafeR ok P (.require_read_access sp k) ↔ ok sp ∧ SafeR ok P (k ()) := .rfl

/-- `Safe` (no data request at all) implies `SafeR`. -/
theorem _root_.AsmExternal.IntProfile.Safe.safeR {e : Kraken.Effects Data} (h : Safe P e) :
    SafeR ok P e := by
  induction e with
  | done => exact h
  | require_exec_access _ k ih => exact ih () h
  | undefined k ih => exact fun v => ih v (h v)
  | require_read_access | require_write_access | nonmem_load | nonmem_store => exact h.elim
  | _ => trivial

theorem SafeR.mono {Q : Kraken.MachineState Data → Prop} (hPQ : ∀ st, P st → Q st)
    {e : Kraken.Effects Data} (h : SafeR ok P e) : SafeR ok Q e := by
  induction e with
  | done => exact hPQ _ h
  | require_read_access _ k ih => exact ⟨h.1, ih () h.2⟩
  | require_exec_access _ k ih => exact ih () h
  | undefined k ih => exact fun v => ih v (h v)
  | require_write_access | nonmem_load | nonmem_store => exact h.elim
  | _ => trivial

/-- Every successful leaf of a `SafeR` tree satisfies the predicate. -/
theorem SafeR.leaves {e : Kraken.Effects Data} (h : SafeR ok P e) : IntProfile.Leaves P e := by
  induction e with
  | done => exact h
  | require_read_access _ k ih => exact ih () h.2
  | require_exec_access _ k ih => exact ih () h
  | undefined k ih => exact fun v => ih v (h v)
  | require_write_access | nonmem_load | nonmem_store => exact h.elim
  | _ => trivial

end

/-- Every address of the span is one of the `n` bytes at `base` (modulo 2^64). -/
def InConsts (base : BitVec 64) (n : Nat) (sp : Std.Rco Kraken.AddressBound) : Prop :=
  ∀ a : Nat, sp.lower.val ≤ a → a < sp.upper.val → ∃ i < n, (base.toNat + i) % 2 ^ 64 = a

/-- Data memory holds the bytes `bs` at `base`. -/
def HasConsts (bs : List UInt8) (base : BitVec 64) (m : Mem 64) : Prop :=
  ∃ R : Mem 64 → Prop, m =⋆ Eq (bs.At base) ⋆ R

/-- The tail labels are where the layout puts them: at `base` plus their data offset. -/
def LabelsOK [Labels] (t : Program) (base : BitVec 64) : Prop :=
  ∀ l o, labelOffset t l = some o → (label! l).toBitVec = base + .ofNat 64 o

/-- The facts about the layout that the constant loads use. -/
def ConstsOK [Labels] (t : Program) (base : BitVec 64) : Prop :=
  LabelsOK t base ∧ dataSize t ≤ 2 ^ 64

theorem ofInt_toInt64 (x : Int64) : BitVec.ofInt 64 x.toInt = x.toBitVec := by simp

theorem val_castSucc_toFin (x : BitVec 64) :
    (x.toFin.castSucc : Kraken.AddressBound).val = x.toNat := rfl

/-- A read of `k` bytes at `base + o`, with `o + k ≤ n`, issues only `InConsts base n` spans. -/
theorem safeR_require_access {Data : Type} {P : Kraken.MachineState Data → Prop}
    (base : BitVec 64) (n o : Nat) (k : UInt64) (hk : o + k.toNat ≤ n)
    (cont : Unit → Kraken.Effects Data) (hc : SafeR (InConsts base n) P (cont ())) :
    SafeR (InConsts base n) P
      (Kraken.require_access .require_read_access (base + .ofNat 64 o) k cont) := by
  have hb := base.isLt
  have ha : (base + BitVec.ofNat 64 o).toNat = (base.toNat + o % 2 ^ 64) % 2 ^ 64 := by
    simp [BitVec.toNat_add]
  have hkl := k.toNat_lt_size
  simp only [UInt64.size] at hkl
  unfold Kraken.require_access
  dsimp only
  split
  · rename_i hn
    refine ⟨fun a h1 h2 => ?_, hc⟩
    dsimp only at h1 h2
    rw [val_castSucc_toFin] at h1 h2 hn
    simp only [UInt64.size] at hn
    refine ⟨o + (a - (base + BitVec.ofNat 64 o).toNat), by omega, ?_⟩
    rw [ha] at h1 h2 hn ⊢
    omega
  · refine ⟨fun a h1 h2 => ?_, fun a h1 h2 => ?_, hc⟩
    · dsimp only at h1 h2
      rename_i hn
      rw [val_castSucc_toFin] at h1 hn
      simp only [Fin.val_last, UInt64.size] at h2 hn
      refine ⟨o + (a - (base + BitVec.ofNat 64 o).toNat), by omega, ?_⟩
      rw [ha] at h1 hn ⊢
      omega
    · rename_i hn
      dsimp only at h1 h2
      rw [val_castSucc_toFin] at hn h2
      simp only [UInt64.size] at hn h2
      refine ⟨o + (2 ^ 64 - (base + BitVec.ofNat 64 o).toNat) + a, by omega, ?_⟩
      rw [ha] at h2 hn ⊢
      omega

/-- A sub-span of the constants, framed. -/
theorem hasConsts_sub {bs : List UInt8} {base : BitVec 64} {m : Mem 64}
    (h : HasConsts bs base m) (hbs : bs.length ≤ 2 ^ 64) (o k : Nat) (hk : o + k ≤ bs.length) :
    ∃ R : Mem 64 → Prop,
      m =⋆ Eq (((bs.drop o).take k).At (base + .ofNat 64 o)) ⋆ R := by
  obtain ⟨R, hR⟩ := h
  have h1 := Mem.At_append_sep (bs.take o) (bs.drop o) base (by simp; omega)
  rw [List.take_append_drop, List.length_take, Nat.min_eq_left (by omega)] at h1
  have h2 := Mem.At_append_sep ((bs.drop o).take k) ((bs.drop o).drop k) (base + .ofNat 64 o)
    (by simp; omega)
  rw [List.take_append_drop] at h2
  rw [h1, h2, sep_assoc, sep_comm, sep_assoc, sep_assoc] at hR
  exact ⟨_, hR⟩

/-- **The constant load.** `L(%rip)` with `constOk t w.bytes`, in a state whose memory holds the
constants: one read, inside the constants, then the continuation with the state unchanged. -/
theorem load_const [Labels] {t : Program} {base : BitVec 64} (hC : ConstsOK t base) {w : Width}
    {a : AddrExpr} (hc : constOk t w.bytes a = true) (s : MachineData)
    (hs : HasConsts (dataBytes t) base s.dmem) (p : Std.Rco Int64)
    (ret : w.type → MachineData → Effects) (P : MachineState → Prop)
    (hret : ∀ v, SafeR (InConsts base (dataSize t)) P (ret v s)) :
    SafeR (InConsts base (dataSize t)) P
      (@RegOrMem.interp w _ ⟨.W64⟩ (.mem a) s p ret) := by
  obtain ⟨b, i, disp⟩ := a
  match b, i, disp, hc with
  | some .rip, none, .sub (.label l) .after_current_instruction, hc =>
    simp only [constOk] at hc
    split at hc
    · rename_i o ho
      have hk : o + w.bytes ≤ dataSize t := of_decide_eq_true hc
      have haddr : ((@AddrExpr.interp _ ⟨.W64⟩
          ⟨some .rip, none, .sub (.label l) .after_current_instruction⟩
          s.regs p).zeroExtend 64 : BitVec 64) = base + .ofNat 64 o := by
        rw [← hC.1 l o ho]
        simp only [AddrExpr.interp, ConstExpr.interp!, Width.bits, BitVec.setWidth_eq,
          Int.add_zero]
        rw [BitVec.ofInt_add, ofInt_toInt64, ofInt_toInt64, Int64.toBitVec_sub, BitVec.add_comm]
        exact BitVec.sub_add_cancel ..
      simp only [RegOrMem.interp, MachineData.load, haddr]
      apply safeR_require_access base _ o _ (by
        have : w.bytes < 2 ^ 64 := by cases w <;> decide
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt this]; exact hk)
      obtain ⟨R, hR⟩ := hasConsts_sub hs hC.2 o w.bytes hk
      rw [Mem.loadInt_sep _ _ w.bytes R _ hR (by simp [dataSize] at hk ⊢; omega)
        (by cases w <;> decide)]
      exact hret _
    · cases hc

end AsmExternal.FloatProfile
