/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExtern.Profile
public import AsmExtern.Access.Steps

/-!
# The checked step: a per-step access rule with a write span

Kraken grants every access request (`Effects.All` passes through `require_read_access` and
`require_write_access`), so a `CallSpec` says nothing about the addresses a routine touches on the
way to its postcondition. For a routine that only reads, `Profile.firstReturn` and
`Profile.firstReturn_footprint` recover this afterwards, from the profile and the statement. For a
routine that stores through a pointer, that is not enough: a run that writes a borrowed input and
restores it before returning meets every end-state postcondition. So the access rule for stores is
part of the routine's own theorem. Its runs are taken with a checked step, which allows each data
request only inside spans fixed when the run starts:

* `Region b n`: the `n` bytes from `b`, modulo 2^64;
* `SpanIn A sp`: every address of the request span `sp` satisfies `A`;
* `Checked rd wr Q e`: `Effects.All Q e`, and every read request of `e` lies in `rd` or `wr`, and
  every write request in `wr` (`wr` is the write span; what may be written may be read);
* `step1C rd wr`: Kraken's `step1`, with `Checked rd wr` in place of `Effects.All`;
* `CallSpecC`: Kraken's `CallSpec` over `step1C`, with the read and write spans a function of the
  entry state (`spans t = (rd, wr)`), so that a span can be stated from the entry registers, such
  as the data of the object an argument register points to.

`Checked` implies `Effects.All` (`Checked.all`), so a checked run is a run (`Eventually.of_checked`)
and a `CallSpecC` is a `CallSpec` (`CallSpecC.callSpec`). The spans may only grow
(`Checked.mono`, `Eventually.checked_mono`).

The lemmas that run a checked step:
* `checked_require_read`, `checked_require_write`: a request for `n` bytes at `addr` is allowed
  if and only if each of the bytes `addr + i`, `i < n`, is (also when the span wraps around 2^64
  and Kraken issues two requests);
* `checked_load`, `checked_store`: `MachineData.load` and `MachineData.store` at an address that
  data memory holds;
* `Safe.checked`, `StepOK.checked`: an instruction that issues no data request (every integer row
  of `Profile.intInstr`, by its `StepOK` lemma) is checked for every pair of spans;
* `heapStore_checked`: the store row of the profile (`Profile.heapStore`), at its effective
  address (`effAddr`, `effAddr_base`);
* `ret_checked`: the final `ret`, which reads the return slot;
* `stepC_instr`, `Eventually.first_step`: one checked step at an instruction of a program, and
  the first step of a checked run.

This file states no routine's theorem and changes no existing one: a `CallSpecC` is proved by
running the routine with these lemmas.
-/

open Kraken (Labels WellFormedLayout)
open Kraken.X64

@[expose] public section

namespace AsmExtern

/-- The `n` bytes from `b`: `b + i` for an `i < n`, modulo 2^64. -/
def Region (b : BitVec 64) (n : Nat) (a : BitVec 64) : Prop :=
  ∃ i < n, a = b + .ofNat 64 i

/-- `b + o`, for an offset `o < 2^64`, is one of the `n ≤ 2^64` bytes from `b` exactly when
`o < n`. -/
theorem region_add_iff (b : BitVec 64) {n o : Nat} (hn : n ≤ 2 ^ 64) (ho : o < 2 ^ 64) :
    Region b n (b + .ofNat 64 o) ↔ o < n := by
  constructor
  · rintro ⟨i, hi, he⟩
    have := congrArg BitVec.toNat ((BitVec.add_right_inj b).mp he)
    simp only [BitVec.toNat_ofNat] at this
    rw [Nat.mod_eq_of_lt ho, Nat.mod_eq_of_lt (by lia)] at this
    lia
  · exact fun h => ⟨o, h, rfl⟩

/-- Every address of the request span `sp` satisfies `A`. -/
def SpanIn (A : BitVec 64 → Prop) (sp : Std.Rco Kraken.AddressBound) : Prop :=
  ∀ a : Nat, sp.lower.val ≤ a → a < sp.upper.val → A (.ofNat 64 a)

/-- `Effects.All post`, with every data request checked: a read only of addresses in `rd` or
`wr`, and a write only of addresses in `wr`. Failures, `nonmem` effects included, are `False`, as
in `Effects.All`. -/
def Checked {Data : Type} (rd wr : BitVec 64 → Prop) (post : Kraken.MachineState Data → Prop) :
    Kraken.Effects Data → Prop
  | .done st => post st
  | .unimplemented _ | .gp_unaligned .. | .divide_error | .unaligned_sp _ => False
  | .nonmem_load .. | .nonmem_store .. => False
  | @Kraken.Effects.undefined _ α _ k => ∀ v : α, Checked rd wr post (k v)
  | .require_read_access sp k => SpanIn (fun a => rd a ∨ wr a) sp ∧ Checked rd wr post (k ())
  | .require_write_access sp k => SpanIn wr sp ∧ Checked rd wr post (k ())
  | .require_exec_access _ k => Checked rd wr post (k ())

section
variable {Data : Type} {rd wr : BitVec 64 → Prop} {P Q : Kraken.MachineState Data → Prop}

@[simp] theorem checked_done (st) : Checked rd wr P (.done st) ↔ P st := .rfl
@[simp] theorem checked_exec (p : Std.Rco Int64) (k : Unit → Kraken.Effects Data) :
    Checked rd wr P (.require_exec_access p k) ↔ Checked rd wr P (k ()) := .rfl
@[simp] theorem checked_undefined {α : Type} [Kraken.NondetSupportingType α]
    (k : α → Kraken.Effects Data) : Checked rd wr P (.undefined k) ↔ ∀ v, Checked rd wr P (k v) :=
  .rfl
@[simp] theorem checked_read (sp) (k : Unit → Kraken.Effects Data) :
    Checked rd wr P (.require_read_access sp k) ↔
      SpanIn (fun a => rd a ∨ wr a) sp ∧ Checked rd wr P (k ()) := .rfl
@[simp] theorem checked_write (sp) (k : Unit → Kraken.Effects Data) :
    Checked rd wr P (.require_write_access sp k) ↔ SpanIn wr sp ∧ Checked rd wr P (k ()) := .rfl

theorem checked_ite {c : Prop} [Decidable c] {a b : Kraken.Effects Data} :
    Checked rd wr P (if c then a else b) ↔ (c → Checked rd wr P a) ∧ (¬c → Checked rd wr P b) := by
  split <;> simp_all

/-- A checked tree is a tree whose successful outcomes satisfy the postcondition. -/
theorem Checked.all {e : Kraken.Effects Data} (h : Checked rd wr P e) : e.All P := by
  induction e with
  | done => exact h
  | undefined k ih => exact fun v => ih v (h v)
  | require_read_access _ k ih | require_write_access _ k ih => exact ih () h.2
  | require_exec_access _ k ih => exact ih () h
  | _ => exact h.elim

/-- Larger spans and a weaker postcondition. -/
theorem Checked.mono {rd' wr' : BitVec 64 → Prop} (hrd : ∀ a, rd a → rd' a)
    (hwr : ∀ a, wr a → wr' a) (hPQ : ∀ st, P st → Q st) {e : Kraken.Effects Data}
    (h : Checked rd wr P e) : Checked rd' wr' Q e := by
  induction e with
  | done => exact hPQ _ h
  | undefined k ih => exact fun v => ih v (h v)
  | require_read_access _ k ih =>
    exact ⟨fun a h1 h2 => (h.1 a h1 h2).imp (hrd _) (hwr _), ih () h.2⟩
  | require_write_access _ k ih => exact ⟨fun a h1 h2 => hwr _ (h.1 a h1 h2), ih () h.2⟩
  | require_exec_access _ k ih => exact ih () h
  | _ => exact h.elim

/-- With every address readable and writable, `Checked` is `Effects.All`. -/
theorem checked_univ_iff {e : Kraken.Effects Data} :
    Checked (fun _ => True) (fun _ => True) P e ↔ e.All P := by
  refine ⟨Checked.all, fun h => ?_⟩
  induction e with
  | done => exact h
  | undefined k ih => exact fun v => ih v (h v)
  | require_read_access _ k ih =>
    exact ⟨fun _ _ _ => .inl trivial, ih () h⟩
  | require_write_access _ k ih => exact ⟨fun _ _ _ => trivial, ih () h⟩
  | require_exec_access _ k ih => exact ih () h
  | _ => exact h.elim

/-- A tree that issues no data request (`Profile.Safe`), and whose outcomes satisfy `Q`, is checked
for every pair of spans. -/
theorem Safe.checked {e : Kraken.Effects Data} (hs : Profile.Safe P e) (ha : e.All Q) :
    Checked rd wr (fun st => P st ∧ Q st) e := by
  induction e with
  | done => exact ⟨hs, ha⟩
  | undefined k ih => exact fun v => ih v (hs v) (ha v)
  | require_exec_access _ k ih => exact ih () hs ha
  | require_read_access | require_write_access | nonmem_load | nonmem_store => exact hs.elim
  | _ => exact ha.elim

end

/-! ### Requests -/

theorem ofNat_add_of_mod {addr : BitVec 64} {a i : Nat}
    (h : (addr.toNat + i) % 2 ^ 64 = a % 2 ^ 64) :
    (BitVec.ofNat 64 a : BitVec 64) = addr + .ofNat 64 i := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, BitVec.toNat_add]
  rw [← h, Nat.add_mod_mod]

/-- A span that does not wrap: its addresses are `addr + i`, `i < n`. -/
theorem forall_span_iff {A : BitVec 64 → Prop} (addr : BitVec 64) (n : Nat) :
    (∀ a : Nat, addr.toNat ≤ a → a < addr.toNat + n → A (.ofNat 64 a)) ↔
      ∀ i < n, A (addr + .ofNat 64 i) := by
  constructor
  · intro hA i hi
    have := hA (addr.toNat + i) (by lia) (by lia)
    rwa [ofNat_add_of_mod rfl] at this
  · intro hA a h1 h2
    rw [ofNat_add_of_mod (addr := addr) (a := a) (i := a - addr.toNat)
      (by rw [show addr.toNat + (a - addr.toNat) = a by lia])]
    exact hA (a - addr.toNat) (by lia)

/-- A span that wraps around 2^64, as Kraken issues it, in two requests: `[addr, 2^64)` and
`[0, addr + n - 2^64)`. Its addresses are `addr + i`, `i < n`. -/
theorem forall_span_wrap_iff {A : BitVec 64 → Prop} (addr : BitVec 64) (n : Nat)
    (h : 2 ^ 64 < addr.toNat + n) (hn : n < 2 ^ 64) :
    ((∀ a : Nat, addr.toNat ≤ a → a < 2 ^ 64 → A (.ofNat 64 a)) ∧
      (∀ a : Nat, 0 ≤ a → a < addr.toNat + n - 2 ^ 64 → A (.ofNat 64 a))) ↔
      ∀ i < n, A (addr + .ofNat 64 i) := by
  have hx := addr.isLt
  constructor
  · rintro ⟨h1, h2⟩ i hi
    by_cases hw : addr.toNat + i < 2 ^ 64
    · have := h1 (addr.toNat + i) (by lia) hw
      rwa [ofNat_add_of_mod rfl] at this
    · have := h2 (addr.toNat + i - 2 ^ 64) (by lia) (by lia)
      rwa [ofNat_add_of_mod (addr := addr) (a := addr.toNat + i - 2 ^ 64) (i := i) (by lia)]
        at this
  · intro hA
    refine ⟨fun a h1 h2 => ?_, fun a _ h2 => ?_⟩
    · rw [ofNat_add_of_mod (addr := addr) (a := a) (i := a - addr.toNat)
        (by rw [show addr.toNat + (a - addr.toNat) = a by lia])]
      exact hA (a - addr.toNat) (by lia)
    · rw [ofNat_add_of_mod (addr := addr) (a := a) (i := 2 ^ 64 - addr.toNat + a) (by lia)]
      exact hA (2 ^ 64 - addr.toNat + a) (by lia)

section
variable {Data : Type} {rd wr : BitVec 64 → Prop} {P : Kraken.MachineState Data → Prop}

/-- The spans of a request for `n` bytes at `addr` lie in `A` if and only if each byte
`addr + i`, `i < n`, does. -/
theorem require_access_iff {A : BitVec 64 → Prop}
    (acc : Std.Rco Kraken.AddressBound → (Unit → Kraken.Effects Data) → Kraken.Effects Data)
    (C : Kraken.Effects Data → Prop)
    (hacc : ∀ sp k, C (acc sp k) ↔ SpanIn A sp ∧ C (k ()))
    (addr : BitVec 64) (n : UInt64) (ok : Unit → Kraken.Effects Data) :
    C (Kraken.require_access acc addr n ok) ↔
      (∀ i < n.toNat, A (addr + .ofNat 64 i)) ∧ C (ok ()) := by
  have hn := n.toNat_lt_size
  simp only [UInt64.size] at hn
  unfold Kraken.require_access
  dsimp only
  split
  · rename_i hle
    rw [hacc]
    exact and_congr (forall_span_iff addr n.toNat) Iff.rfl
  · rename_i hle
    simp only [hacc]
    rw [← and_assoc]
    exact and_congr (forall_span_wrap_iff addr n.toNat
      (by simp only [UInt64.size, Fin.val_castSucc, BitVec.val_toFin] at hle; lia) hn) Iff.rfl

theorem checked_require_read (addr : BitVec 64) (n : UInt64) (ok : Unit → Kraken.Effects Data) :
    Checked rd wr P (Kraken.require_access .require_read_access addr n ok) ↔
      (∀ i < n.toNat, rd (addr + .ofNat 64 i) ∨ wr (addr + .ofNat 64 i)) ∧
        Checked rd wr P (ok ()) :=
  require_access_iff (A := fun a => rd a ∨ wr a) _ (Checked rd wr P) (fun _ _ => .rfl) addr n ok

theorem checked_require_write (addr : BitVec 64) (n : UInt64) (ok : Unit → Kraken.Effects Data) :
    Checked rd wr P (Kraken.require_access .require_write_access addr n ok) ↔
      (∀ i < n.toNat, wr (addr + .ofNat 64 i)) ∧ Checked rd wr P (ok ()) :=
  require_access_iff (A := wr) _ (Checked rd wr P) (fun _ _ => .rfl) addr n ok

end

/-! ### Loads and stores -/

section
variable {rd wr : BitVec 64 → Prop} {P : MachineState → Prop}

theorem bytes_toNat (w : Width) : (UInt64.ofNat w.bytes).toNat = w.bytes := by cases w <;> rfl

/-- A load of `w` bytes at an address that data memory holds: allowed if and only if each byte is
readable. -/
theorem checked_load {s : MachineData} {addr : BitVec 64} {w : Width}
    {ret : w.type → MachineData → Effects} {j : Int}
    (h : Mem.loadInt s.dmem addr w.bytes = some j) :
    Checked rd wr P (s.load addr w ret) ↔
      (∀ i < w.bytes, rd (addr + .ofNat 64 i) ∨ wr (addr + .ofNat 64 i)) ∧
        Checked rd wr P (ret (.ofInt _ j) s) := by
  unfold MachineData.load
  rw [checked_require_read, bytes_toNat]
  simp only [h]

/-- A store of `w` bytes at an address that data memory holds: allowed if and only if each byte is
in the write span. -/
theorem checked_store {s : MachineData} {addr : BitVec 64} {w : Width} {v : w.type}
    {ret : MachineData → Effects} {j : Int} (h : Mem.loadInt s.dmem addr w.bytes = some j) :
    Checked rd wr P (s.store addr v ret) ↔
      (∀ i < w.bytes, wr (addr + .ofNat 64 i)) ∧
        Checked rd wr P (ret { s with dmem := Mem.storeInt s.dmem addr w.bytes v.toInt }) := by
  unfold MachineData.store
  rw [checked_require_write, bytes_toNat]
  simp only [h]

end

/-! ### Rows -/

section
variable [Labels] {rd wr : BitVec 64 → Prop}

/-- An instruction with a `StepOK` lemma (the integer rows, `Profile.instr_stepOK`) is checked for
every pair of spans: its closed tree issues no data request. -/
theorem StepOK.checked {i : Instr} (h : Profile.StepOK i) (s : MachineData) (p : Std.Rco Int64)
    {Q : MachineState → Prop} (ha : (Profile.tree i s p).All Q) :
    Checked rd wr (fun st => Profile.Next i s p st ∧ Q st) (Profile.tree i s p) :=
  Safe.checked (h.safe_tree s p) ha

/-- The value of a register or immediate source operand. -/
def srcValue {w : Width} (s : MachineData) (p : Std.Rco Int64) : Operand w → w.type
  | .regOrMem (.reg r) => s.regs.get r
  | .imm c => (c.interp! p).toBitVec.truncate _
  | .regOrMem (.mem _) => 0

/-- The effective address of a memory operand, as `MachineData.set` stores to it. -/
def effAddr (a : AddrExpr) (s : MachineData) (p : Std.Rco Int64) : BitVec 64 :=
  (@AddrExpr.interp _ ⟨.W64⟩ a s.regs p).zeroExtend _

/-- The effective address of `disp(%base)`: the base register plus the displacement, modulo
2^64. -/
theorem effAddr_base (r : Reg64) (d : Int64) (s : MachineData) (p : Std.Rco Int64) :
    effAddr ⟨some (.reg r), none, .int64 d⟩ s p = s.regs.get64 r + d.toBitVec := by
  simp only [effAddr, AddrExpr.interp, ConstExpr.interp!, BitVec.toAddressSize, BitVec.signed,
    Width.bits, BitVec.setWidth_eq]
  rw [BitVec.ofInt_add, BitVec.ofInt_add, BitVec.ofInt_toInt]
  simp [BitVec.take]

/-- **The store row** (`Profile.heapStore`): `mov` of a register or an immediate to an indexed
address writes the `w` bytes at its effective address and continues at `next`. In a state whose
memory holds those bytes, it is checked if and only if each of them is in the write span. -/
theorem heapStore_checked {w : Width} {a : AddrExpr} {src : Operand w}
    (h : Profile.heapStore w a src = true) (s : MachineData) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
    {P : MachineState → Prop} {j : Int}
    (hm : Mem.loadInt s.dmem (effAddr a s p) w.bytes = some j) :
    Checked rd wr P ((Instr.regular .W64 w (.mov (.mem a) src)).interp s p next jmp) ↔
      (∀ i < w.bytes, wr (effAddr a s p + .ofNat 64 i)) ∧
        Checked rd wr P
          (next { s with
            dmem := Mem.storeInt s.dmem (effAddr a s p) w.bytes (srcValue s p src).toInt }) := by
  have hsrc : ∀ (ret : w.type → MachineData → Effects),
      @Operand.interp w _ ⟨.W64⟩ src s p ret = ret (srcValue s p src) s := by
    intro ret
    match src, h with
    | .regOrMem (.reg r), _ => rfl
    | .imm c, _ => rfl
    | .regOrMem (.mem _), h => simp [Profile.heapStore] at h
  simp only [Instr.interp, Operation.interp, checked_exec]
  rw [hsrc]
  exact checked_store hm

/-- **`ret`**, from a state whose memory holds the return cell at `rsp`: checked if and only if
the 8 bytes of the slot are readable, and then it transfers to `ra` with `rsp + 8`. -/
theorem ret_checked (R : Mem 64 → Prop) (ra : Int64) (s : MachineData) (p : Std.Rco Int64)
    (hmem : s.dmem =⋆ Stack.RetCell ra s.regs.rsp.toBitVec ⋆ R) {P : MachineState → Prop} :
    Checked rd wr P (Profile.tree (.regular .W64 .W64 .ret) s p) ↔
      (∀ i < 8, rd (s.regs.rsp.toBitVec + .ofNat 64 i) ∨ wr (s.regs.rsp.toBitVec + .ofNat 64 i)) ∧
        P ⟨{ s with regs := s.regs.set64 .rsp (s.regs.get64 .rsp + 8) }, ra⟩ := by
  obtain ⟨i, hl, hi⟩ := Profile.retCell_load ra _ _ _ hmem
  rw [Profile.ret_step s p ra i hl hi, checked_exec, checked_require_read]
  rfl

end

/-! ### Runs -/

/-- Kraken's `step1`, with every data request checked against the read span `rd` and the write
span `wr`. -/
def step1C (rd wr : BitVec 64 → Prop) (e : Executable) (s : MachineState)
    (post : MachineState → Prop) : Prop :=
  Checked rd wr post (Executable.step e s .done)

section
variable {rd wr : BitVec 64 → Prop} {e : Executable}

/-- A checked run is a run. -/
theorem _root_.Eventually.of_checked {Q : MachineState → Prop} {s : MachineState}
    (h : Eventually (step1C rd wr e) Q s) : Eventually (step1 e) Q s := by
  induction h with
  | done s hq => exact .done s hq
  | step s mid hstep _ ih => exact .step s mid hstep.all ih

/-- A checked run is checked against larger spans. -/
theorem _root_.Eventually.checked_mono {rd' wr' : BitVec 64 → Prop} (hrd : ∀ a, rd a → rd' a)
    (hwr : ∀ a, wr a → wr' a) {Q : MachineState → Prop} {s : MachineState}
    (h : Eventually (step1C rd wr e) Q s) : Eventually (step1C rd' wr' e) Q s := by
  induction h with
  | done s hq => exact .done s hq
  | step s mid hstep _ ih => exact .step s mid (hstep.mono hrd hwr fun _ h => h) ih

/-- A checked run that does not start in `Q` takes a checked first step. -/
theorem _root_.Eventually.first_step {Q : MachineState → Prop} {s : MachineState}
    (h : Eventually (step1C rd wr e) Q s) (hq : ¬ Q s) :
    ∃ mid, step1C rd wr e s mid ∧ ∀ m, mid m → Eventually (step1C rd wr e) Q m := by
  cases h with
  | done _ h => exact absurd h hq
  | step _ mid hstep hrest => exact ⟨mid, hstep, hrest⟩

/-- One checked step at instruction `k` of `p`: its closed tree, checked, with the rest of the
run from each outcome. -/
theorem stepC_instr {p : Program} [WellFormedLayout p] {k : Nat} {i : Instr}
    (hd : p[k]? = some (.instr i)) {Q : MachineState → Prop} {s : MachineData}
    (h : Checked rd wr (Eventually (step1C rd wr p.toExecutable) Q)
      (@Profile.tree p.toExecutable.labels i s
        ⟨p.toExecutable.addrOf k, p.toExecutable.addrOf (k + 1)⟩)) :
    Eventually (step1C rd wr p.toExecutable) Q ⟨s, p.toExecutable.addrOf k⟩ := by
  refine .step _ _ ?_ fun _ h => h
  unfold step1C
  rw [Profile.step_eq_tree hd]
  exact h

end

/-- Kraken's `CallSpec` over the checked step: from every entry state `t` with `Pre t`, every run
from `entry` reaches `pc = ra` with `Post t`, and every data request on the way lies in the spans
`spans t`: reads in `(spans t).1` or `(spans t).2`, writes in `(spans t).2`. -/
def CallSpecC (p : Program) [WellFormedLayout p] (entry : Kraken.Label) (ra : Int64)
    (spans : MachineData → (BitVec 64 → Prop) × (BitVec 64 → Prop))
    (Pre : MachineData → Prop) (Post : MachineData → MachineData → Prop)
    (h : entry ∈ Kraken.Program.labels p := by decide) : Prop :=
  ∀ t : MachineData, Pre t →
    Eventually (step1C (spans t).1 (spans t).2 p.toExecutable)
      (fun st => st.pc = ra ∧ Post t st.data)
      ⟨t, (p.toExecutable.labels.label? entry).get (Kraken.label?_isSome_of_mem h)⟩

/-- A `CallSpecC` is a `CallSpec`. -/
theorem CallSpecC.callSpec {p : Program} [WellFormedLayout p] {entry : Kraken.Label} {ra : Int64}
    {spans : MachineData → (BitVec 64 → Prop) × (BitVec 64 → Prop)}
    {Pre : MachineData → Prop} {Post : MachineData → MachineData → Prop}
    {h : entry ∈ Kraken.Program.labels p} (hc : CallSpecC p entry ra spans Pre Post h) :
    CallSpec p entry ra Pre Post h :=
  fun t ht => (hc t ht).of_checked

/-- A `CallSpecC` holds for larger spans, a stronger precondition and a weaker postcondition. -/
theorem CallSpecC.mono {p : Program} [WellFormedLayout p] {entry : Kraken.Label} {ra : Int64}
    {spans spans' : MachineData → (BitVec 64 → Prop) × (BitVec 64 → Prop)}
    {Pre Pre' : MachineData → Prop} {Post Post' : MachineData → MachineData → Prop}
    {h : entry ∈ Kraken.Program.labels p} (hc : CallSpecC p entry ra spans Pre Post h)
    (hrd : ∀ t a, (spans t).1 a → (spans' t).1 a) (hwr : ∀ t a, (spans t).2 a → (spans' t).2 a)
    (hpre : ∀ t, Pre' t → Pre t) (hpost : ∀ t s, Pre' t → Post t s → Post' t s) :
    CallSpecC p entry ra spans' Pre' Post' h := fun t ht =>
  eventually_weaken _ _ _ _ (fun _ hs => ⟨hs.1, hpost t _ ht hs.2⟩)
    (((hc t (hpre t ht)).checked_mono (hrd t) (hwr t)))

end AsmExtern
