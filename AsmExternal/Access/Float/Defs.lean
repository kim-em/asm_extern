/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExternal.Access.Defs
public import AsmExternal.FloatProfile
import all Kraken.Separation
import all Kraken.Mem

/-!
# The float access rule: reads of the constants

`docs/floats.md` §6.3. `SafeR ok P e` is `IntProfile.Safe P e` with reads allowed in spans that
satisfy `ok`; writes and `nonmem_*` effects are still forbidden. For the float profile, `ok` is
`InConsts base n`: every address of the span is one of the `n` constant bytes at `base` (addresses
modulo 2^64, so a span that `require_access` splits at 2^64 is covered piece by piece).

A constant load (`load_const`) reads `[L, L + k)`, with `L` a tail label at offset `o` and
`o + k ≤ n`. If data memory holds the constants (`HasConsts`), `Mem.loadInt` succeeds, so the load
issues exactly that read and no `nonmem_load`, and leaves the state as it was.

An indexed load (`disp(%base,%index,scale)`) reads at an address computed from registers. Its
lemma (`load_inMem`) takes the step's `Effects.All` premise, which rules out `nonmem_load`: so
every byte it reads is a key of data memory (`InMem`). `ReadOK` is the combined rule: a constant
byte, or, in a program with an indexed load, a byte of the entry memory. With the empty frame
(`R = emp` in `ImplementsFloat`), the entry memory is exactly the call's footprint, so the indexed
reads are inside it (`docs/floats.md` §6.3).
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

theorem SafeR.ok_mono {ok' : Std.Rco Kraken.AddressBound → Prop}
    (hok : ∀ sp, ok sp → ok' sp) {e : Kraken.Effects Data} (h : SafeR ok P e) : SafeR ok' P e := by
  induction e with
  | done => exact h
  | require_read_access _ k ih => exact ⟨hok _ h.1, ih () h.2⟩
  | require_exec_access _ k ih => exact ih () h
  | undefined k ih => exact fun v => ih v (h v)
  | require_write_access | nonmem_load | nonmem_store => exact h.elim
  | _ => trivial

/-- A `SafeR` tree whose successful leaves all satisfy `Q` (`Effects.All`) has leaves satisfying
both. -/
theorem SafeR.and_all {Q : Kraken.MachineState Data → Prop} {e : Kraken.Effects Data}
    (h : SafeR ok P e) (ha : e.All Q) : SafeR ok (fun st => P st ∧ Q st) e := by
  induction e with
  | done => exact ⟨h, ha⟩
  | require_read_access _ k ih => exact ⟨h.1, ih () h.2 ha⟩
  | require_exec_access _ k ih => exact ih () h ha
  | undefined k ih => exact fun v => ih v (h v) (ha v)
  | require_write_access | nonmem_load | nonmem_store => exact h.elim
  | _ => trivial

end

/-- Every address of the span is a key of `m` (addresses modulo 2^64). -/
def InMem (m : Mem 64) (sp : Std.Rco Kraken.AddressBound) : Prop :=
  ∀ a : Nat, sp.lower.val ≤ a → a < sp.upper.val → BitVec.ofNat 64 a ∈ m

/-- Every address of the span is one of the `n` bytes at `base` (modulo 2^64). -/
def InConsts (base : BitVec 64) (n : Nat) (sp : Std.Rco Kraken.AddressBound) : Prop :=
  ∀ a : Nat, sp.lower.val ≤ a → a < sp.upper.val → ∃ i < n, (base.toNat + i) % 2 ^ 64 = a

/-- The reads `float-v1` allows (`docs/floats.md` §6.3): a constant byte, or, when `G` holds (the
program reads through an indexed address), a byte of the memory `m`. -/
def ReadOK (base : BitVec 64) (n : Nat) (G : Prop) (m : Mem 64)
    (sp : Std.Rco Kraken.AddressBound) : Prop :=
  InConsts base n sp ∨ (G ∧ InMem m sp)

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

/-- A read of `k` bytes at `addr` issues one span, or two if it wraps at 2^64; every address of
each is `addr + i` for an `i < k` (modulo 2^64). -/
theorem safeR_require_access_of {Data : Type} {ok : Std.Rco Kraken.AddressBound → Prop}
    {P : Kraken.MachineState Data → Prop} (addr : BitVec 64) (k : UInt64)
    (hok : ∀ sp : Std.Rco Kraken.AddressBound, (∀ a : Nat, sp.lower.val ≤ a → a < sp.upper.val →
      ∃ i < k.toNat, (addr.toNat + i) % 2 ^ 64 = a) → ok sp)
    (cont : Unit → Kraken.Effects Data) (hc : SafeR ok P (cont ())) :
    SafeR ok P (Kraken.require_access .require_read_access addr k cont) := by
  have hb : addr.toNat < 18446744073709551616 := addr.isLt
  have hkl : k.toNat < 18446744073709551616 := k.toNat_lt_size
  have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
  unfold Kraken.require_access
  dsimp only
  split
  · rename_i hn
    rw [val_castSucc_toFin] at hn
    simp only [UInt64.size] at hn
    refine ⟨hok _ fun a h1 h2 => ?_, hc⟩
    dsimp only at h1 h2
    rw [val_castSucc_toFin] at h1 h2
    refine ⟨a - addr.toNat, by omega, ?_⟩
    rw [h64, Nat.mod_eq_of_lt (by omega)]
    omega
  · rename_i hn
    rw [val_castSucc_toFin] at hn
    simp only [UInt64.size] at hn
    refine ⟨hok _ fun a h1 h2 => ?_, hok _ fun a h1 h2 => ?_, hc⟩
    · dsimp only at h1 h2
      rw [val_castSucc_toFin] at h1
      simp only [Fin.val_last, UInt64.size] at h2
      refine ⟨a - addr.toNat, by omega, ?_⟩
      rw [h64, Nat.mod_eq_of_lt (by omega)]
      omega
    · dsimp only at h1 h2
      rw [val_castSucc_toFin] at h2
      simp only [UInt64.size] at h2
      refine ⟨18446744073709551616 - addr.toNat + a, by omega, ?_⟩
      rw [h64, show addr.toNat + (18446744073709551616 - addr.toNat + a) =
        a + 18446744073709551616 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem isSome_of_mapM {l : List (Option UInt8)} {bs : List UInt8} (h : l.mapM id = some bs) :
    ∀ x ∈ l, x.isSome := by
  induction l generalizing bs with
  | nil => simp
  | cons a l ih =>
    simp only [List.mapM_cons, id] at h
    cases a with
    | none => simp at h
    | some b =>
      cases hl : l.mapM id with
      | none => simp [hl] at h
      | some bs' =>
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · rfl
        · exact ih hl x hx

/-- A successful `Mem.loadBytes` reads only keys of the memory. -/
theorem mem_of_loadBytes {m : Mem 64} {a : BitVec 64} {n : Nat} {bs : List UInt8}
    (h : m.loadBytes a n = some bs) (i : Nat) (hi : i < n) : a + BitVec.ofNat 64 i ∈ m := by
  unfold Mem.loadBytes at h
  have := isSome_of_mapM h (m.get? (a + .ofNat 64 i))
    (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
  simpa using this

/-- **A load at any address.** If every successful outcome of the load satisfies `Q`, the load
did not end in `nonmem_load`, so its read lies in data memory (`InMem`), and it continues with
the value read and the state unchanged. -/
theorem load_inMem {s : MachineData} {addr : BitVec 64} {w : Width}
    {ret : w.type → MachineData → Effects} {ok : Std.Rco Kraken.AddressBound → Prop}
    {P Q : MachineState → Prop} (hok : ∀ sp, InMem s.dmem sp → ok sp)
    (hret : ∀ v, (ret v s).All Q → SafeR ok P (ret v s))
    (hall : (MachineData.load s addr w ret).All Q) : SafeR ok P (MachineData.load s addr w ret) := by
  unfold MachineData.load at hall ⊢
  rw [Kraken.Effects.All_require_read_access] at hall
  cases h : Mem.loadInt s.dmem addr w.bytes with
  | none => simp [h, Kraken.Effects.All] at hall
  | some i =>
    simp only [h] at hall ⊢
    unfold Mem.loadInt at h
    obtain ⟨bs, hbs, -⟩ := Option.map_eq_some_iff.mp h
    have hw : w.bytes < 2 ^ 64 := by cases w <;> decide
    apply safeR_require_access_of _ _ (fun sp hsp => hok sp fun a h1 h2 => ?_) _ (hret _ hall)
    obtain ⟨i, hi, rfl⟩ := hsp a h1 h2
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hw] at hi
    have := mem_of_loadBytes hbs i hi
    have he : BitVec.ofNat 64 ((addr.toNat + i) % 2 ^ 64) = addr + BitVec.ofNat 64 i := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add, Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega)]
    rw [he]
    exact this

/-- The constant load, as an equation: one read of `[L, L + k)`, inside the constants, then the
continuation with the value there and the state unchanged. -/
theorem load_const_eq [Labels] {t : Program} {base : BitVec 64} (hC : ConstsOK t base) {w : Width}
    {a : AddrExpr} (hc : constOk t w.bytes a = true) (s : MachineData)
    (hs : HasConsts (dataBytes t) base s.dmem) (p : Std.Rco Int64)
    (ret : w.type → MachineData → Effects) :
    ∃ o v, o + w.bytes ≤ dataSize t ∧ @RegOrMem.interp w _ ⟨.W64⟩ (.mem a) s p ret =
      Kraken.require_access .require_read_access (base + .ofNat 64 o) (UInt64.ofNat w.bytes)
        (fun _ => ret v s) := by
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
      obtain ⟨R, hR⟩ := hasConsts_sub hs hC.2 o w.bytes hk
      refine ⟨o, .ofInt w.bits (Int.ofBytes (((dataBytes t).drop o).take w.bytes)), hk, ?_⟩
      simp only [RegOrMem.interp, MachineData.load, haddr]
      rw [Mem.loadInt_sep _ _ w.bytes R _ hR (by simp [dataSize] at hk ⊢; omega)
        (by cases w <;> decide)]
    · cases hc

/-- **A memory source of `float-v1`**: a constant (`constOk`), whose read lies in the constants,
or an indexed address (`indexedOk`), whose read lies in data memory when the step's outcomes all
satisfy `Q`. -/
theorem memOk_load [Labels] {t : Program} {base : BitVec 64} {G : Prop} (hC : ConstsOK t base)
    {w : Width} {a : AddrExpr} (hc : memOk t w.bytes a = true) (hG : idxM a = true → G)
    (s : MachineData) (hs : HasConsts (dataBytes t) base s.dmem) (p : Std.Rco Int64)
    (ret : w.type → MachineData → Effects) (P Q : MachineState → Prop)
    {ok : Std.Rco Kraken.AddressBound → Prop}
    (hok : ∀ sp, ReadOK base (dataSize t) G s.dmem sp → ok sp)
    (hret : ∀ v, (ret v s).All Q → SafeR ok P (ret v s))
    (hall : (@RegOrMem.interp w _ ⟨.W64⟩ (.mem a) s p ret).All Q) :
    SafeR ok P (@RegOrMem.interp w _ ⟨.W64⟩ (.mem a) s p ret) := by
  have hw : w.bytes < 2 ^ 64 := by cases w <;> decide
  by_cases hk : constOk t w.bytes a = true
  · obtain ⟨o, v, ho, he⟩ := load_const_eq hC hk s hs p ret
    rw [he] at hall ⊢
    rw [Kraken.Effects.All_require_read_access] at hall
    refine safeR_require_access_of _ _ (fun sp hsp => hok _ (.inl fun x h1 h2 => ?_)) _ (hret v hall)
    obtain ⟨i, hi, rfl⟩ := hsp x h1 h2
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hw] at hi
    have hb := base.isLt
    have hn := hC.2
    refine ⟨o + i, by omega, ?_⟩
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  · have hi : indexedOk a = true := by simpa [memOk, hk] using hc
    have hb : idxM a = true := by
      obtain ⟨b, idx, disp⟩ := a
      cases b with
      | none => simp [indexedOk] at hi
      | some b => cases b with
        | rip => simp [indexedOk] at hi
        | reg r =>
          cases r
          all_goals first
            | rfl
            | (cases disp <;> simp (config := { decide := true }) [indexedOk] at hi)
    simp only [RegOrMem.interp] at hall ⊢
    exact load_inMem (fun sp h => hok _ (.inr ⟨hG hb, h⟩)) hret hall

end AsmExternal.FloatProfile
