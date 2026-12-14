/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExternal.Access.Float.Defs
import all Kraken.Separation
import all Kraken.Mem

/-!
# The access rule for stack memory

`docs/stack.md` §4. A routine with stack budget `S` and `K` stack argument words may access
`disp(%rsp)`: loads inside the reservation `[r - S, r)` or the stack arguments
`[r + 8, r + 8 + 8K)`, and stores inside the reservation, where `r` is the entry `rsp` (which
only `ret` changes). These spans are fixed offsets from `r`, so the rule needs no proof
obligation and no locality property of Kraken's semantics: it holds for every frame.

* `SafeA ok wok P e`: `SafeR` with writes allowed in `wok` spans.
* `HasStack r S K m`: the reservation and the stack arguments are in `m`.
* `Keep r S m m'`: `m'` differs from `m` only inside the reservation, in the strong form that
  every separation-logic description `Reserve S r ⋆ X` of `m` also describes `m'`.
* `stack_load_eq`, `stack_store_eq`: a stack load or store issues one access, inside its span,
  and succeeds; a store keeps `Keep`.
-/

open Kraken (Labels label!)
open Kraken.X64 Kraken.X64.Stack
open Std.ExtHashMap

@[expose] public section

namespace AsmExternal.FloatProfile

/-- `SafeR` with writes allowed in `wok` spans; `nonmem_*` effects are still forbidden. -/
def SafeA {Data : Type} (ok wok : Std.Rco Kraken.AddressBound → Prop)
    (P : Kraken.MachineState Data → Prop) : Kraken.Effects Data → Prop
  | .done st => P st
  | .require_read_access sp k => ok sp ∧ SafeA ok wok P (k ())
  | .require_write_access sp k => wok sp ∧ SafeA ok wok P (k ())
  | .nonmem_load .. | .nonmem_store .. => False
  | .require_exec_access _ k => SafeA ok wok P (k ())
  | @Kraken.Effects.undefined _ α _ k => ∀ v : α, SafeA ok wok P (k v)
  | .unimplemented _ | .gp_unaligned .. | .divide_error | .unaligned_sp _ => True

section
variable {Data : Type} {ok wok : Std.Rco Kraken.AddressBound → Prop}
  {P : Kraken.MachineState Data → Prop}

@[simp] theorem safeA_done (st) : SafeA ok wok P (.done st) ↔ P st := .rfl
@[simp] theorem safeA_exec (p : Std.Rco Int64) (k : Unit → Kraken.Effects Data) :
    SafeA ok wok P (.require_exec_access p k) ↔ SafeA ok wok P (k ()) := .rfl
@[simp] theorem safeA_read (sp) (k : Unit → Kraken.Effects Data) :
    SafeA ok wok P (.require_read_access sp k) ↔ ok sp ∧ SafeA ok wok P (k ()) := .rfl
@[simp] theorem safeA_write (sp) (k : Unit → Kraken.Effects Data) :
    SafeA ok wok P (.require_write_access sp k) ↔ wok sp ∧ SafeA ok wok P (k ()) := .rfl

/-- A tree with no write is `SafeA` for every write rule. -/
theorem SafeR.safeA {e : Kraken.Effects Data} (h : SafeR ok P e) : SafeA ok wok P e := by
  induction e with
  | done => exact h
  | require_read_access _ k ih => exact ⟨h.1, ih () h.2⟩
  | require_exec_access _ k ih => exact ih () h
  | undefined k ih => exact fun v => ih v (h v)
  | require_write_access | nonmem_load | nonmem_store => exact h.elim
  | _ => trivial

theorem SafeA.mono {Q : Kraken.MachineState Data → Prop} (hPQ : ∀ st, P st → Q st)
    {e : Kraken.Effects Data} (h : SafeA ok wok P e) : SafeA ok wok Q e := by
  induction e with
  | done => exact hPQ _ h
  | require_read_access _ k ih => exact ⟨h.1, ih () h.2⟩
  | require_write_access _ k ih => exact ⟨h.1, ih () h.2⟩
  | require_exec_access _ k ih => exact ih () h
  | undefined k ih => exact fun v => ih v (h v)
  | nonmem_load | nonmem_store => exact h.elim
  | _ => trivial

theorem SafeA.ok_mono {ok' wok' : Std.Rco Kraken.AddressBound → Prop}
    (hok : ∀ sp, ok sp → ok' sp) (hwok : ∀ sp, wok sp → wok' sp) {e : Kraken.Effects Data}
    (h : SafeA ok wok P e) : SafeA ok' wok' P e := by
  induction e with
  | done => exact h
  | require_read_access _ k ih => exact ⟨hok _ h.1, ih () h.2⟩
  | require_write_access _ k ih => exact ⟨hwok _ h.1, ih () h.2⟩
  | require_exec_access _ k ih => exact ih () h
  | undefined k ih => exact fun v => ih v (h v)
  | nonmem_load | nonmem_store => exact h.elim
  | _ => trivial

/-- Every successful leaf of a `SafeA` tree satisfies the predicate. -/
theorem SafeA.leaves {e : Kraken.Effects Data} (h : SafeA ok wok P e) : IntProfile.Leaves P e := by
  induction e with
  | done => exact h
  | require_read_access _ k ih => exact ih () h.2
  | require_write_access _ k ih => exact ih () h.2
  | require_exec_access _ k ih => exact ih () h
  | undefined k ih => exact fun v => ih v (h v)
  | nonmem_load | nonmem_store => exact h.elim
  | _ => trivial

theorem SafeA.and_all {Q : Kraken.MachineState Data → Prop} {e : Kraken.Effects Data}
    (h : SafeA ok wok P e) (ha : e.All Q) : SafeA ok wok (fun st => P st ∧ Q st) e := by
  induction e with
  | done => exact ⟨h, ha⟩
  | require_read_access _ k ih => exact ⟨h.1, ih () h.2 ha⟩
  | require_write_access _ k ih => exact ⟨h.1, ih () h.2 ha⟩
  | require_exec_access _ k ih => exact ih () h ha
  | undefined k ih => exact fun v => ih v (h v) (ha v)
  | nonmem_load | nonmem_store => exact h.elim
  | _ => trivial

/-- A write of `k` bytes at `addr` issues one span, or two if it wraps at 2^64; every address of
each is `addr + i` for an `i < k` (modulo 2^64). -/
theorem safeA_require_write_of (addr : BitVec 64) (k : UInt64)
    (hok : ∀ sp : Std.Rco Kraken.AddressBound, (∀ a : Nat, sp.lower.val ≤ a → a < sp.upper.val →
      ∃ i < k.toNat, (addr.toNat + i) % 2 ^ 64 = a) → wok sp)
    (cont : Unit → Kraken.Effects Data) (hc : SafeA ok wok P (cont ())) :
    SafeA ok wok P (Kraken.require_access .require_write_access addr k cont) := by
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

end

/-! ### Spans and memory -/

/-- The reservation `[r - S, r)`: the bytes a stack store may write. -/
def InRes (r : BitVec 64) (S : Nat) (sp : Std.Rco Kraken.AddressBound) : Prop :=
  InConsts (r - .ofNat 64 S) S sp

/-- The stack arguments `[r + 8, r + 8 + 8K)`. -/
def InArgs (r : BitVec 64) (K : Nat) (sp : Std.Rco Kraken.AddressBound) : Prop :=
  InConsts (r + 8) (8 * K) sp

/-- The reads of `float-v1` with stack memory: those of `ReadOK`, and the reservation and the
stack arguments. -/
def ReadOKS (base : BitVec 64) (n : Nat) (G : Prop) (m : Mem 64) (r : BitVec 64) (S K : Nat)
    (sp : Std.Rco Kraken.AddressBound) : Prop :=
  ReadOK base n G m sp ∨ InRes r S sp ∨ InArgs r K sp

/-- The reservation and the stack arguments are in data memory. -/
def HasStack (r : BitVec 64) (S K : Nat) (m : Mem 64) : Prop :=
  ∃ X : Mem 64 → Prop, m =⋆ Owned S (r - .ofNat 64 S) ⋆ (Owned (8 * K) (r + 8) ⋆ X)

/-- `m'` differs from `m` at most inside the reservation `Reserve S r`: every description of `m`
as the reservation and a frame `X` also describes `m'`. -/
def Keep (r : BitVec 64) (S : Nat) (m m' : Mem 64) : Prop :=
  ∀ X : Mem 64 → Prop, (m =⋆ Owned S (r - .ofNat 64 S) ⋆ X) → (m' =⋆ Owned S (r - .ofNat 64 S) ⋆ X)

theorem Keep.refl (r : BitVec 64) (S : Nat) (m : Mem 64) : Keep r S m m := fun _ h => h

theorem Keep.trans {r : BitVec 64} {S : Nat} {m m' m'' : Mem 64} (h : Keep r S m m')
    (h' : Keep r S m' m'') : Keep r S m m'' := fun X hX => h' X (h X hX)

theorem Keep.hasStack {r : BitVec 64} {S K : Nat} {m m' : Mem 64} (h : Keep r S m m')
    (hs : HasStack r S K m) : HasStack r S K m' :=
  let ⟨X, hX⟩ := hs; ⟨X, h _ hX⟩

/-- A sub-list of the bytes at `b`, framed. -/
theorem slice_sep {bs : List UInt8} {b : BitVec 64} {X : Mem 64 → Prop} {m : Mem 64}
    (h : m =⋆ Eq (bs.At b) ⋆ X) (hbs : bs.length ≤ 2 ^ 64) (j n : Nat) (hk : j + n ≤ bs.length) :
    ∃ R : Mem 64 → Prop, m =⋆ Eq (((bs.drop j).take n).At (b + .ofNat 64 j)) ⋆ R :=
  hasConsts_sub ⟨X, h⟩ hbs j n hk

/-- The bytes at `b`, in three parts. -/
theorem eq_at_split3 (bs : List UInt8) (b : BitVec 64) (j n : Nat) (hk : j + n ≤ bs.length)
    (hbs : bs.length ≤ 2 ^ 64) :
    Eq (bs.At b) = Eq ((bs.take j).At b) ⋆ (Eq (((bs.drop j).take n).At (b + .ofNat 64 j)) ⋆
      Eq ((bs.drop (j + n)).At (b + .ofNat 64 (j + n)))) := by
  have h1 := Mem.At_append_sep (bs.take j) (bs.drop j) b (by simp; omega)
  rw [List.take_append_drop, List.length_take, Nat.min_eq_left (by omega)] at h1
  have h2 := Mem.At_append_sep ((bs.drop j).take n) ((bs.drop j).drop n) (b + .ofNat 64 j)
    (by simp; omega)
  rw [List.take_append_drop, List.length_take, List.length_drop, Nat.min_eq_left (by omega),
    List.drop_drop, BitVec.add_assoc, ← BitVec.ofNat_add] at h2
  rw [h1, h2]

/-- A store inside an owned region keeps it owned, and the frame. -/
theorem storeInt_owned {S : Nat} {b : BitVec 64} {X : Mem 64 → Prop} {m : Mem 64}
    (h : m =⋆ Owned S b ⋆ X) (hS : S ≤ 2 ^ 64) (j n : Nat) (hk : j + n ≤ S) (v : Int) :
    Mem.storeInt m (b + .ofNat 64 j) n v =⋆ Owned S b ⋆ X := by
  obtain ⟨bs, hl, h⟩ := Owned.elim h
  rw [eq_at_split3 bs b j n (by omega) (by omega)] at h
  rw [sep_assoc, sep_comm_l, sep_assoc] at h
  have hs := Mem.storeInt_sep _ n _ _ _ ⟨h, by simp; omega⟩ v
  rw [← sep_assoc, ← sep_comm_l, ← sep_assoc] at hs
  have hrej : Eq ((bs.take j).At b) ⋆ (Eq ((Int.toBytes n v).At (b + .ofNat 64 j)) ⋆
      Eq ((bs.drop (j + n)).At (b + .ofNat 64 (j + n)))) =
      Eq ((bs.take j ++ (Int.toBytes n v ++ bs.drop (j + n))).At b) := by
    have h1 := Mem.At_append_sep (bs.take j) (Int.toBytes n v ++ bs.drop (j + n)) b
      (by simp [Int.toBytes_length]; omega)
    have h2 := Mem.At_append_sep (Int.toBytes n v) (bs.drop (j + n)) (b + .ofNat 64 j)
      (by simp [Int.toBytes_length]; omega)
    rw [List.length_take, Nat.min_eq_left (by omega)] at h1
    rw [Int.toBytes_length, BitVec.add_assoc, ← BitVec.ofNat_add] at h2
    rw [h1, h2]
  rw [hrej] at hs
  exact Owned.intro hs (by simp [Int.toBytes_length]; omega)

/-- A load inside an owned region succeeds. -/
theorem loadInt_owned {S : Nat} {b : BitVec 64} {X : Mem 64 → Prop} {m : Mem 64}
    (h : m =⋆ Owned S b ⋆ X) (hS : S ≤ 2 ^ 64) (j n : Nat) (hk : j + n ≤ S) (hn : n ≤ 2 ^ 64) :
    ∃ v, Mem.loadInt m (b + .ofNat 64 j) n = some v := by
  obtain ⟨bs, hl, h⟩ := Owned.elim h
  obtain ⟨R, hR⟩ := slice_sep h (by omega) j n (by omega)
  exact ⟨_, Mem.loadInt_sep _ _ n R m hR (by simp; omega) hn⟩

/-- The address `disp(%rsp)`. -/
theorem stack_addr [Labels] {a : AddrExpr} {o : Int} (h : stackDisp? a = some o) (regs : Reg64s)
    (p : Std.Rco Int64) :
    ((@AddrExpr.interp _ ⟨.W64⟩ a regs p).zeroExtend 64 : BitVec 64) =
      regs.rsp.toBitVec + BitVec.ofInt 64 o := by
  obtain ⟨b, idx, disp⟩ := a
  match b, idx, disp, h with
  | some (.reg .rsp), none, .int64 d, h =>
    simp only [stackDisp?] at h
    split at h
    · cases h
      simp only [AddrExpr.interp, ConstExpr.interp!, BitVec.toAddressSize, BitVec.signed,
        Width.bits, BitVec.setWidth_eq]
      rw [BitVec.ofInt_add, BitVec.ofInt_add, BitVec.ofInt_toInt]
      simp [BitVec.take, Reg64s.get64]
    · cases h

/-- An `n`-byte span at `base + j` with `j + n ≤ N` lies in `InConsts base N`. -/
theorem inConsts_of_offset {base addr : BitVec 64} {j n N : Nat}
    (ha : addr = base + .ofNat 64 j) (hk : j + n ≤ N) (hN : N < 2 ^ 64)
    (sp : Std.Rco Kraken.AddressBound)
    (hsp : ∀ a : Nat, sp.lower.val ≤ a → a < sp.upper.val → ∃ i < n, (addr.toNat + i) % 2 ^ 64 = a) :
    InConsts base N sp := by
  intro a h1 h2
  obtain ⟨i, hi, rfl⟩ := hsp a h1 h2
  refine ⟨j + i, by omega, ?_⟩
  subst ha
  have := base.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show j < 2 ^ 64 by omega)]
  omega

/-- The offset of a stack access from the start of its region, as a `BitVec` equation. -/
theorem stack_offset (r : BitVec 64) (o : Int) (c : Nat) (hc : 0 ≤ (c : Int) + o) :
    r + BitVec.ofInt 64 o = (r - .ofNat 64 c) + .ofNat 64 ((c : Int) + o).toNat := by
  have : (BitVec.ofNat 64 ((c : Int) + o).toNat) = BitVec.ofInt 64 ((c : Int) + o) := by
    rw [← BitVec.ofInt_natCast, Int.toNat_of_nonneg hc]
  rw [this, BitVec.ofInt_add, BitVec.ofInt_natCast]
  generalize BitVec.ofInt 64 o = x
  bv_omega

theorem stack_offset_args (r : BitVec 64) (o : Int) (h8 : 8 ≤ o) :
    r + BitVec.ofInt 64 o = (r + 8) + .ofNat 64 (o - 8).toNat := by
  have : (BitVec.ofNat 64 (o - 8).toNat) = BitVec.ofInt 64 (o - 8) := by
    rw [← BitVec.ofInt_natCast, Int.toNat_of_nonneg (by omega)]
  rw [this, show o = (o - 8) + 8 by omega, BitVec.ofInt_add]
  rw [show o - 8 + 8 - 8 = o - 8 by omega]
  have : BitVec.ofInt 64 (8 : Int) = 8 := rfl
  rw [this]
  generalize BitVec.ofInt 64 (o - 8) = x
  bv_omega

/-- Every address of the span is `addr + i` for an `i < n`, modulo 2^64. -/
def SpanOf (addr : BitVec 64) (n : Nat) (sp : Std.Rco Kraken.AddressBound) : Prop :=
  ∀ a : Nat, sp.lower.val ≤ a → a < sp.upper.val → ∃ i < n, (addr.toNat + i) % 2 ^ 64 = a

theorem width_bytes_le (w : Width) : w.bytes ≤ 8 := by cases w <;> decide

theorem width_bytes_toNat (w : Width) : (UInt64.ofNat w.bytes).toNat = w.bytes := by
  cases w <;> rfl

/-- **A stack load** `disp(%rsp)`, inside the reservation or the stack arguments, in a state whose
`rsp` is the entry `r` and whose memory holds both: one read at an address whose span lies in
the reservation or the stack arguments, and the continuation with the value read and the state
unchanged. -/
theorem stack_load [Labels] {r : BitVec 64} {S K : Nat} (hS : S ≤ maxStack)
    (hK : K ≤ maxStackArgs) {w : Width} {a : AddrExpr} (hst : stackRead S K w.bytes a = true)
    (s : MachineData) (hr : s.regs.rsp.toBitVec = r) (hs : HasStack r S K s.dmem)
    (p : Std.Rco Int64) (ret : w.type → MachineData → Effects) :
    ∃ (addr : BitVec 64) (v : w.type),
      @RegOrMem.interp w _ ⟨.W64⟩ (.mem a) s p ret =
        Kraken.require_access .require_read_access addr (UInt64.ofNat w.bytes) (fun _ => ret v s) ∧
      ∀ sp, SpanOf addr w.bytes sp → InRes r S sp ∨ InArgs r K sp := by
  unfold maxStack at hS
  unfold maxStackArgs at hK
  have hw := width_bytes_le w
  unfold stackRead at hst
  split at hst
  · rename_i o ho
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, inReserve, inArgs] at hst
    have haddr := stack_addr ho s.regs p
    rw [hr] at haddr
    obtain ⟨X, hX⟩ := hs
    rcases hst.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hoff := stack_offset r o S (by omega)
      obtain ⟨v, hv⟩ := loadInt_owned hX (by omega) ((S : Int) + o).toNat w.bytes (by omega)
        (by omega)
      refine ⟨_, .ofInt _ v, ?_, fun sp hsp => .inl (inConsts_of_offset (haddr.trans hoff)
        (by omega) (by omega) sp hsp)⟩
      simp only [RegOrMem.interp, MachineData.load, haddr, hoff, hv]
    · have hoff := stack_offset_args r o h1
      rw [sep_comm_l] at hX
      obtain ⟨v, hv⟩ := loadInt_owned hX (by omega) (o - 8).toNat w.bytes (by omega) (by omega)
      refine ⟨_, .ofInt _ v, ?_, fun sp hsp => .inr (inConsts_of_offset (haddr.trans hoff)
        (by omega) (by omega) sp hsp)⟩
      simp only [RegOrMem.interp, MachineData.load, haddr, hoff, hv]
  · cases hst

/-- **A stack store** `disp(%rsp)`, inside the reservation, in a state whose `rsp` is the entry
`r` and whose memory holds the reservation: one write at an address whose span lies in the
reservation, then the continuation in a state whose memory differs only inside the reservation
(`Keep`). -/
theorem stack_store [Labels] {r : BitVec 64} {S K : Nat} (hS : S ≤ maxStack) {w : Width}
    {a : AddrExpr} (hst : stackWrite S w.bytes a = true) (s : MachineData)
    (hr : s.regs.rsp.toBitVec = r) (hs : HasStack r S K s.dmem) (v : w.type)
    (p : Std.Rco Int64) (ret : MachineData → Effects) :
    ∃ (addr : BitVec 64) (m' : Mem 64),
      @MachineData.set w _ ⟨.W64⟩ s (.mem a) v p ret =
        Kraken.require_access .require_write_access addr (UInt64.ofNat w.bytes)
          (fun _ => ret { s with dmem := m' }) ∧
      Keep r S s.dmem m' ∧ ∀ sp, SpanOf addr w.bytes sp → InRes r S sp := by
  unfold maxStack at hS
  have hw := width_bytes_le w
  unfold stackWrite at hst
  split at hst
  · rename_i o ho
    simp only [Bool.and_eq_true, decide_eq_true_eq, inReserve] at hst
    have haddr := stack_addr ho s.regs p
    rw [hr] at haddr
    obtain ⟨X, hX⟩ := hs
    have hoff := stack_offset r o S (by omega)
    obtain ⟨u, hu⟩ := loadInt_owned hX (by omega) ((S : Int) + o).toNat w.bytes (by omega)
      (by omega)
    have hkeep : Keep r S s.dmem (Mem.storeInt s.dmem
        ((r - .ofNat 64 S) + .ofNat 64 ((S : Int) + o).toNat) w.bytes v.toInt) := by
      intro Y hY
      exact storeInt_owned (j := ((S : Int) + o).toNat) (n := w.bytes) hY (by omega) (by omega)
        v.toInt
    refine ⟨_, _, ?_, hkeep,
      fun sp hsp => inConsts_of_offset (haddr.trans hoff) (by omega) (by omega) sp hsp⟩
    simp only [MachineData.set, MachineData.store, haddr, hoff, hu]
  · cases hst

/-- The facts about a state before the first `ret` that a row of the access rule uses: the
constants and the stack memory are in data memory, `rsp` is the entry `rsp`, and the budgets are
within their bounds. -/
structure Env (t : Program) (base r : BitVec 64) (S K : Nat) (s : MachineData) : Prop where
  consts : HasConsts (dataBytes t) base s.dmem
  rsp : s.regs.rsp.toBitVec = r
  stack : HasStack r S K s.dmem
  hS : S ≤ maxStack
  hK : K ≤ maxStackArgs

/-- **A memory source with stack memory**: a constant, an indexed address or a stack load. -/
theorem memOkS_load [Labels] {t : Program} {base : BitVec 64} {G : Prop} {r : BitVec 64}
    {S K : Nat} (hC : ConstsOK t base) {w : Width} {a : AddrExpr}
    (hc : memOkS t S K w.bytes a = true) (hG : idxM a = true → G) (s : MachineData)
    (hs : Env t base r S K s) (p : Std.Rco Int64) (ret : w.type → MachineData → Effects)
    (P Q : MachineState → Prop)
    (hret : ∀ v, (ret v s).All Q → SafeR (ReadOKS base (dataSize t) G s.dmem r S K) P (ret v s))
    (hall : (@RegOrMem.interp w _ ⟨.W64⟩ (.mem a) s p ret).All Q) :
    SafeR (ReadOKS base (dataSize t) G s.dmem r S K) P
      (@RegOrMem.interp w _ ⟨.W64⟩ (.mem a) s p ret) := by
  by_cases hst : stackRead S K w.bytes a = true
  · obtain ⟨addr, v, he, hsp⟩ := stack_load hs.hS hs.hK hst s hs.rsp hs.stack p ret
    rw [he] at hall ⊢
    rw [Kraken.Effects.All_require_read_access] at hall
    refine safeR_require_access_of _ _ (fun sp h => .inr (hsp sp ?_)) _ (hret v hall)
    intro x h1 h2
    obtain ⟨i, hi, hx⟩ := h x h1 h2
    exact ⟨i, by rw [width_bytes_toNat] at hi; exact hi, hx⟩
  · have hm : memOk t w.bytes a = true := by simpa [memOkS, hst] using hc
    exact memOk_load hC hm hG s hs.consts p ret P Q (fun _ h => .inl h) hret hall
end AsmExternal.FloatProfile
