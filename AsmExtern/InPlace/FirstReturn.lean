/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExtern.InPlace.FirstExit
public import AsmExtern.InPlace.Run
import all Kraken.X64.Semantics
import all Kraken.Mem
import all Kraken.Separation

/-!
# The stack frame of an in-place routine

`CertifiedInPlace.firstReturn` is the in-place counterpart of `Certified.firstReturn`: the frame
facts of the profile for every step of a certified in-place routine until it returns or reaches
its fallback stub. It is stated over the program the profile checks, `lit` with its one
`jmp fbSym` made a `jmp` to the entry label (`admitsFallback`), in the layout of `lit`; away from
the stub, a step of that program is the step of `lit` with `fbSym` bound (`step_setLayout`). Until
the first `ret` or the stub, every step is at an admitted instruction with `rsp` in its frame
(`AtStep`), and memory differs from the entry memory only in the reservation and, when the count
is 1, the object's data (`KeepU`). A read is allowed by the profile (`readSpan`) and by the
spans of the specification for the step, which for every step after the guard keep it out of the
count cell and, in the reservation, at or above the red zone of the frame's `rsp`. A write is inside
the reservation at or above that red zone, or is a store to an indexed address, and either way is
allowed by the spans of the specification, which after the guard put it inside the object's data or
inside the reservation at or above the red zone (`writeSpanS`). The profile's load floor is
`readLo`: 128 bytes below the frame's `rsp` until `rsp` has moved up, then the frame's `rsp`. The
specification's floor is 128 bytes below the current `rsp` (`AboveRed`), at every step after the
guard.

The general form, `firstReturnS_of_eventually`, is `Profile.firstReturn_of_eventually` for a
program admitted with stores, with the run given as checked steps whose writes are inside a set
`U` that holds the reservation: memory then differs from the entry memory only in `U`, the store
row keeping that invariant (`heapStore_keepU`) and every other row keeping memory outside the
reservation (`Keep`).
-/

open Kraken (WellFormedLayout Labels Layout)
open Kraken.X64
open Kraken.X64.Stack
open Std.ExtHashMap
open AsmExtern.Profile

universe u

@[expose] public section

namespace AsmExtern

/-! ### Memory with a fixed set of keys -/

/-- The keys of `m` are exactly the addresses `K`, whatever bytes it holds. -/
def KeySet (K : BitVec 64 → Prop) (m : Mem 64) : Prop := ∀ k, k ∈ m ↔ K k

theorem KeySet.congr {K K' : BitVec 64 → Prop} (hK : ∀ a, K a ↔ K' a) {m : Mem 64}
    (h : KeySet K m) : KeySet K' m := fun k => (h k).trans (hK k)

theorem keySet_union_bytes {K : BitVec 64 → Prop} {x S : Mem 64} (hx : KeySet K x)
    (hS : ∀ k ∈ S, K k) : KeySet K (x.union S) := by
  intro k
  rw [union_eq, mem_union_iff]
  exact ⟨fun h => h.elim (hx k).1 (hS k), fun h => .inl ((hx k).2 h)⟩

/-- A store to addresses of `K` keeps a memory that is a memory with keys `K` and a frame. -/
theorem keySet_store {K : BitVec 64 → Prop} {X : Mem 64 → Prop} {m : Mem 64}
    (h : m =⋆ KeySet K ⋆ X) {a : BitVec 64} {n : Nat} {v : Int}
    (hK : ∀ j < n, K (a + .ofNat 64 j)) : Mem.storeInt m a n v =⋆ KeySet K ⋆ X := by
  obtain ⟨x, y, rfl, hd, hx, hy⟩ := h
  have hS : ∀ k ∈ (Int.toBytes n v).At a, K k := fun k hk => by
    obtain ⟨j, hj, rfl⟩ := (mem_At_iff _ _ _).1 hk
    exact hK j (by rwa [Int.toBytes_length] at hj)
  have hA : ∀ k ∈ (Int.toBytes n v).At a, k ∉ y := fun k hk hky => by
    have : k ∈ x.inter y := by
      rw [inter_eq, mem_inter_iff]; exact ⟨(hx k).2 (hS k hk), hky⟩
    rw [hd] at this; exact not_mem_empty this
  refine ⟨x.union ((Int.toBytes n v).At a), y, ?_, ?_, keySet_union_bytes hx hS, hy⟩
  · unfold Mem.storeInt Mem.storeBytes
    apply ext_getElem?
    intro k
    simp only [union_eq, getElem?_union]
    by_cases hk : k ∈ (Int.toBytes n v).At a
    · rw [getElem?_eq_none (hA k hk)]
      cases ((Int.toBytes n v).At a)[k]? <;> rfl
    · rw [getElem?_eq_none hk]; rfl
  · rw [eq_empty_iff_forall_not_mem]
    intro k hk
    rw [inter_eq, mem_inter_iff, union_eq, mem_union_iff] at hk
    obtain ⟨hk1 | hk1, hk2⟩ := hk
    · have : k ∈ x.inter y := by rw [inter_eq, mem_inter_iff]; exact ⟨hk1, hk2⟩
      rw [hd] at this; exact not_mem_empty this
    · exact hA k hk1 hk2

theorem keySet_of_owned {n : Nat} {b : BitVec 64} {m : Mem 64} (h : Owned n b m) :
    KeySet (Region b n) m := by
  obtain ⟨bs, hl, rfl⟩ := h
  intro k
  rw [mem_At_iff, hl]
  rfl

theorem owned_of_keySet {n : Nat} {b : BitVec 64} {m : Mem 64} (hn : n ≤ 2 ^ 64)
    (h : KeySet (Region b n) m) : Owned n b m := by
  refine ⟨(List.range n).map fun i => m[b + .ofNat 64 i]?.getD 0, by simp, ?_⟩
  apply ext_getElem?
  intro k
  have hk : k = b + .ofNat 64 (k - b).toNat := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega
  rw [get?_At _ _ _ (by simpa using hn)]
  by_cases hr : (k - b).toNat < n
  · have hkm : k ∈ m := (h k).2 (hk ▸ ⟨_, hr, rfl⟩)
    rw [List.getElem?_map, List.getElem?_range hr]
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (mem_iff_isSome_getElem?.mp hkm)
    simp only [Option.map_some, ← hk, hy, Option.getD_some]
  · have hkm : k ∉ m := fun hkm => by
      obtain ⟨i, hi, he⟩ := (h k).1 hkm
      have := (region_add_iff b hn (k - b).isLt).1 (hk ▸ ⟨i, hi, he⟩ : Region b n _)
      exact hr this
    rw [List.getElem?_eq_none (by simpa using Nat.le_of_not_lt hr), getElem?_eq_none hkm]

theorem keySet_of_sep {K1 K2 : BitVec 64 → Prop} {x : Mem 64}
    (h : (KeySet K1 ⋆ KeySet K2) x) : KeySet (fun a => K1 a ∨ K2 a) x := by
  obtain ⟨x1, x2, rfl, -, h1, h2⟩ := h
  intro k
  rw [union_eq, mem_union_iff, h1, h2]

open Classical in
theorem sep_of_keySet {K1 K2 : BitVec 64 → Prop} {x : Mem 64}
    (h : KeySet (fun a => K1 a ∨ K2 a) x) :
    (KeySet K1 ⋆ KeySet (fun a => K2 a ∧ ¬ K1 a)) x := by
  refine ⟨x.filter fun k _ => decide (K1 k), x.filter fun k _ => !decide (K1 k), ?_, ?_, ?_, ?_⟩
  · apply ext_getElem?
    intro k
    rw [union_eq, getElem?_union, getElem?_filter', getElem?_filter']
    by_cases hk : K1 k <;> cases x[k]? <;> simp [hk, Option.filter]
  · rw [eq_empty_iff_forall_not_mem]
    intro k hk
    rw [inter_eq, mem_inter_iff, mem_filter, mem_filter] at hk
    obtain ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ := hk
    simp_all
  · intro k
    rw [mem_filter]
    constructor
    · rintro ⟨_, hk⟩; simpa [getKey_eq] using hk
    · intro hk; exact ⟨(h k).2 (.inl hk), by simpa using hk⟩
  · intro k
    rw [mem_filter]
    constructor
    · rintro ⟨hm, hk⟩
      have := (h k).1 hm
      simp only [getKey_eq, Bool.not_eq_true', decide_eq_false_iff_not] at hk
      exact ⟨this.resolve_left hk, hk⟩
    · rintro ⟨hk2, hk1⟩; exact ⟨(h k).2 (.inr hk2), by simpa using hk1⟩

/-- A memory with keys `U` that holds the `S` bytes at `b`, framed: the bytes at `b`, owned, and
a memory with the other keys of `U`. -/
theorem split_res {U : BitVec 64 → Prop} {b : BitVec 64} {S : Nat} (hS : S ≤ 2 ^ 64)
    (hU : ∀ a, Region b S a → U a) {X : Mem 64 → Prop} {m : Mem 64} (h : m =⋆ KeySet U ⋆ X) :
    m =⋆ Owned S b ⋆ (KeySet (fun a => U a ∧ ¬ Region b S a) ⋆ X) := by
  rw [← sep_assoc]
  refine sep_mono (fun x hx => ?_) (fun _ h => h) h
  exact sep_mono (fun _ h => owned_of_keySet hS h) (fun _ h => h)
    (sep_of_keySet (hx.congr fun a => ⟨.inr, fun h => h.elim (hU a) id⟩))

theorem join_res {U : BitVec 64 → Prop} {b : BitVec 64} {S : Nat}
    (hU : ∀ a, Region b S a → U a) {X : Mem 64 → Prop} {m : Mem 64}
    (h : m =⋆ Owned S b ⋆ (KeySet (fun a => U a ∧ ¬ Region b S a) ⋆ X)) :
    m =⋆ KeySet U ⋆ X := by
  rw [← sep_assoc] at h
  refine sep_mono (fun x hx => ?_) (fun _ h => h) h
  exact (keySet_of_sep (sep_mono (fun _ h => keySet_of_owned h) (fun _ h => h) hx)).congr
    fun a => ⟨fun h => h.elim (hU a) And.left,
      fun h => (Classical.em (Region b S a)).imp_right (⟨h, ·⟩)⟩

/-- What the frame `A` holds, framed, a memory that is `P` and `A` holds, framed by `P` as well. -/
theorem sep_frame {P A X : Mem 64 → Prop} {mr m : Mem 64} (h : m =⋆ P ⋆ Eq mr)
    (hA : mr =⋆ A ⋆ X) : m =⋆ A ⋆ (P ⋆ X) := by
  have := sep_mono (fun _ h => h) (fun m' (h : mr = m') => h ▸ hA) h
  rwa [sep_comm_l] at this

/-- Two memories that are each a memory with keys `U` and the frame `A` have the same keys. -/
theorem mem_of_keySet_eq {U : BitVec 64 → Prop} {A m1 m2 : Mem 64}
    (h1 : m1 =⋆ KeySet U ⋆ Eq A) (h2 : m2 =⋆ KeySet U ⋆ Eq A) (a : BitVec 64) (ha : a ∈ m1) :
    a ∈ m2 := by
  obtain ⟨x1, _, rfl, -, hx1, rfl⟩ := h1
  obtain ⟨x2, _, rfl, -, hx2, rfl⟩ := h2
  rw [union_eq, mem_union_iff] at ha ⊢
  exact ha.imp (fun h => (hx2 a).2 ((hx1 a).1 h)) id

/-- `m'` differs from `m` at most at addresses of `U`, which both hold: every description of `m`
as a memory with keys `U` and a frame `X` also describes `m'`. With `U` the reservation, this is
`Keep`. -/
def KeepU (U : BitVec 64 → Prop) (m m' : Mem 64) : Prop :=
  ∀ X : Mem 64 → Prop, (m =⋆ KeySet U ⋆ X) → (m' =⋆ KeySet U ⋆ X)

theorem KeepU.refl (U : BitVec 64 → Prop) (m : Mem 64) : KeepU U m m := fun _ h => h

theorem KeepU.trans {U : BitVec 64 → Prop} {m m' m'' : Mem 64} (h : KeepU U m m')
    (h' : KeepU U m' m'') : KeepU U m m'' := fun X hX => h' X (h X hX)

/-- Memory kept outside a reservation inside `U` is kept outside `U`. -/
theorem KeepU.keep {U : BitVec 64 → Prop} {r : BitVec 64} {S : Nat} (hS : S ≤ 2 ^ 64)
    (hU : ∀ a, Region (r - .ofNat 64 S) S a → U a) {m m' : Mem 64} (h : Keep r S m m') :
    KeepU U m m' := fun _ hX => join_res hU (h _ (split_res hS hU hX))

/-! ### The checked step of a run -/

/-- Checking a `SafeA` tree's requests against spans as well. -/
theorem Profile.SafeA.checked {ok wok : Std.Rco Kraken.AddressBound → Prop}
    {rd wr : BitVec 64 → Prop}
    {P Q : MachineState → Prop} {e : Effects} (h : SafeA ok wok P e) (hc : Checked rd wr Q e) :
    SafeA (fun x => ok x ∧ SpanIn (fun a => rd a ∨ wr a) x) (fun x => wok x ∧ SpanIn wr x) P e := by
  induction e with
  | done => exact h
  | require_read_access _ k ih => exact ⟨⟨h.1, hc.1⟩, ih () h.2 hc.2⟩
  | require_write_access _ k ih => exact ⟨⟨h.1, hc.1⟩, ih () h.2 hc.2⟩
  | require_exec_access _ k ih => exact ih () h hc
  | undefined k ih => exact fun v => ih v (h v) (hc v)
  | nonmem_load | nonmem_store => exact h.elim
  | _ => trivial

/-- A store whose checked write spans are inside `U` keeps memory outside `U`. -/
theorem checked_store_keepU {rd wr U : BitVec 64 → Prop} (hU : ∀ x, wr x → U x)
    {s : MachineData} {addr : BitVec 64} {w : Width} {v : w.type} {pc : Int64}
    {Q : MachineState → Prop} (hc : Checked rd wr Q (s.store addr v fun s' => .done ⟨s', pc⟩)) :
    Checked rd wr (fun st => Q st ∧ KeepU U s.dmem st.data.dmem)
      (s.store addr v fun s' => .done ⟨s', pc⟩) := by
  unfold MachineData.store at hc ⊢
  rw [checked_require_write, bytes_toNat] at hc ⊢
  obtain ⟨hw, hc⟩ := hc
  refine ⟨hw, ?_⟩
  revert hc
  cases Mem.loadInt s.dmem addr w.bytes with
  | none => exact fun h => h.elim
  | some _ => exact fun hq => ⟨hq, fun _ hX => keySet_store hX fun j hj => hU _ (hw j hj)⟩

/-- **The store row keeps memory outside `U`**, if its checked write spans are inside `U`. -/
theorem heapStore_keepU [Labels] {w : Width} {a : AddrExpr} {src : Operand w}
    (h : heapStore w a src = true) (s : MachineData) (p : Std.Rco Int64)
    {rd wr U : BitVec 64 → Prop} (hU : ∀ x, wr x → U x) {Q : MachineState → Prop}
    (hc : Checked rd wr Q (tree (.regular .W64 w (.mov (.mem a) src)) s p)) :
    Checked rd wr (fun st => Q st ∧ KeepU U s.dmem st.data.dmem)
      (tree (.regular .W64 w (.mov (.mem a) src)) s p) := by
  have hsrc : ∀ (ret : w.type → MachineData → Effects),
      @Operand.interp w _ ⟨.W64⟩ src s p ret = ret (srcValue s p src) s := by
    intro ret
    match src, h with
    | .regOrMem (.reg r), _ => rfl
    | .imm c, _ => rfl
    | .regOrMem (.mem _), h => simp [heapStore] at h
  simp only [tree, Instr.interp, Operation.interp, checked_exec] at hc ⊢
  rw [hsrc] at hc ⊢
  exact checked_store_keepU (addr := effAddr a s p) hU hc

/-- The step checked against spans that depend on the PC and `rsp` of the state it starts
from. -/
def step1CS (sp : Int64 → BitVec 64 → Spans) (e : Executable) (st : MachineState)
    (post : MachineState → Prop) : Prop :=
  Checked (sp st.pc st.data.regs.rsp.toBitVec).1 (sp st.pc st.data.regs.rsp.toBitVec).2 post
    (Executable.step e st .done)

theorem _root_.Eventually.of_step1CS {sp : Int64 → BitVec 64 → Spans} {e : Executable}
    {Q : MachineState → Prop} {s : MachineState} (h : Eventually (step1CS sp e) Q s) :
    Eventually (step1 e) Q s := by
  induction h with
  | done s hq => exact .done s hq
  | step s mid hstep _ ih => exact .step s mid (Checked.all hstep) ih

/-- The reads allowed at `pc`: those of `readSpan`, inside the spans `sp` at `pc` and the `rsp` of
the frame of the instruction at `pc`. -/
def readSpanS (p : Program) [Layout p] (m : Mem 64) (r : BitVec 64) (S K : Nat)
    (sp : Int64 → BitVec 64 → Spans) (pc : Int64) (x : Std.Rco Kraken.AddressBound) : Prop :=
  readSpan p m r S K pc x ∧ ∃ f, PcFrame p S pc f ∧
    SpanIn (fun a => (sp pc (r - .ofNat 64 f.depth)).1 a ∨ (sp pc (r - .ofNat 64 f.depth)).2 a) x

/-- The writes allowed at `pc`, the address of instruction `j`: inside the reservation at or
above the red zone of the current `rsp`, unless the instruction is a store to an indexed address,
and inside the write span of `sp` at `pc` and the `rsp` of the frame of `j`. -/
def writeSpanS (p : Program) [Layout p] (r : BitVec 64) (S : Nat)
    (sp : Int64 → BitVec 64 → Spans) (pc : Int64) (x : Std.Rco Kraken.AddressBound) : Prop :=
  ∃ (j : Nat) (i : Instr), p[j]? = some (.instr i) ∧ pc = p.toExecutable.addrOf j ∧
    (InResAbove r S (writeLo (frameAt p S j)) x ∨ heapStoreI i = true) ∧
    SpanIn (sp pc (r - .ofNat 64 (frameAt p S j).depth)).2 x

/-! ### The first-return theorem with stores -/

/-- **The first-return theorem with stores**, for a run given as checked steps: a program
admitted with stores, with stack budget `S` and `K` stack argument words, entered at its start in
a state whose data memory is a memory with keys `U`, which hold the reservation, and a frame `A`
that holds the return cell, the program's constants and the stack arguments, that eventually
reaches `Q` or `Z` on every path, with every step checked against spans `sp` whose writes are
inside `U`, `Q` outside the program and `Z` inside it, runs to its first `ret` or to a state
satisfying `Z`: before it, every step is at an admitted instruction with `rsp` in its frame, reads
only what `readSpanS` allows and writes only what `writeSpanS` allows, memory changes only inside
`U` (`KeepU`), and the frames of consecutive steps are in the order `Advance`; the `ret` is at the
entry `rsp`, and the state right after it satisfies `Q`. -/
theorem firstReturnS_of_eventually {p : Program} {entry : Kraken.Label} {C : Caps} {S K : Nat}
    (hadm : admits p entry C S K true = true) (hSb : S ≤ maxStack) (hKb : K ≤ maxStackArgs)
    [L : WellFormedLayout p] (ra : Int64)
    (hra : ¬ Kraken.Program.ContainsAddr p ra) (t : MachineData)
    (halign : t.regs.rsp.toBitVec.toNat % 16 = 8) (U : BitVec 64 → Prop)
    (hU : ∀ a, Region (t.regs.rsp.toBitVec - .ofNat 64 S) S a → U a) (A : Mem 64)
    (hA : t.dmem =⋆ KeySet U ⋆ Eq A)
    (R1 : Mem 64 → Prop) (hcell : A =⋆ RetCell ra t.regs.rsp.toBitVec ⋆ R1)
    (hcon : HasConsts (dataBytes p) (p.toExecutable.addrOf (dataIdx p)).toBitVec A)
    (R2 : Mem 64 → Prop) (hargs : A =⋆ Owned (8 * K) (t.regs.rsp.toBitVec + 8) ⋆ R2)
    (sp : Int64 → BitVec 64 → Spans) (hwr : ∀ pc x a, (sp pc x).2 a → U a)
    {Q Z : MachineState → Prop} (hQ : ∀ st, Q st → ¬ Kraken.Program.ContainsAddr p st.pc)
    (hZ : ∀ st, Z st → Kraken.Program.ContainsAddr p st.pc)
    (hev : Eventually (step1CS sp p.toExecutable) (fun st => Q st ∨ Z st) ⟨t, L.start⟩) :
    FirstReturnF p.toExecutable (readSpanS p t.dmem t.regs.rsp.toBitVec S K sp)
      (writeSpanS p t.regs.rsp.toBitVec S sp) (Advance p S) (KeepU U t.dmem) ra t halign
      (AtRet p C S K t.regs.rsp.toBitVec true) (AtStep p C S K t.regs.rsp.toBitVec true)
      (fun st => Z st ∧ KeepU U t.dmem st.data.dmem) Q ⟨t, L.start⟩ := by
  have hs := shape_of_admits hadm
  have hC := constsOK hs
  have hdb := dataBytes_eq hs
  have hS64 : S ≤ 2 ^ 64 := Nat.le_trans hSb (by decide)
  unfold readSpanS readSpan
  rw [hdb] at hcon ⊢
  generalize (p.toExecutable.addrOf (dataIdx p)).toBitVec = base at hC hcon ⊢
  obtain ⟨Rc, hRc⟩ := hcon
  letI : Labels := p.toExecutable.labels
  suffices H : ∀ st, Eventually (step1CS sp p.toExecutable) (fun st => Q st ∨ Z st) st →
      (∃ (j : Nat) (i : Instr), p[j]? = some (.instr i) ∧
        instrOk (tail p) C S K true (labelFrames p S) (frameAt p S j) i = true ∧
        st.pc = p.toExecutable.addrOf j ∧
        st.data.regs.rsp.toBitVec = t.regs.rsp.toBitVec - .ofNat 64 (frameAt p S j).depth) →
      KeepU U t.dmem st.data.dmem →
      FirstReturnF p.toExecutable
        (fun pc x => (∃ f, PcFrame p S pc f ∧
          ReadOKS base (dataSize (tail p)) (indexed p = true) t.dmem t.regs.rsp.toBitVec S K f x) ∧
          ∃ f, PcFrame p S pc f ∧ SpanIn (fun a =>
            (sp pc (t.regs.rsp.toBitVec - .ofNat 64 f.depth)).1 a ∨
            (sp pc (t.regs.rsp.toBitVec - .ofNat 64 f.depth)).2 a) x)
        (writeSpanS p t.regs.rsp.toBitVec S sp) (Advance p S) (KeepU U t.dmem) ra t halign
        (AtRet p C S K t.regs.rsp.toBitVec true) (AtStep p C S K t.regs.rsp.toBitVec true)
        (fun st => Z st ∧ KeepU U t.dmem st.data.dmem) Q st by
    have hc0 := code_pos hs
    obtain ⟨j, i, hj, -, hadmi, heq, hfr⟩ := next_instr hs 0 hc0
    have h0 : frameAt p S 0 = {} := frameIn_zero hs.code_ok hc0
    refine H _ hev ⟨j, i, hj, hadmi, by rw [← heq, Kraken.Executable.addrOf_zero]; rfl, ?_⟩
      (KeepU.refl _ _)
    rw [hfr, h0]
    simp
  intro st hev
  induction hev with
  | done st hq =>
    rintro ⟨j, i, hj, -, hpc, -⟩ hkeep
    rcases hq with hq | hz
    · exact absurd (hpc ▸ Profile.containsAddr_instr hj) (hQ st hq)
    · exact .stop _ ⟨hz, hkeep⟩
  | step st mid hstep hall ih =>
    rintro ⟨j, i, hj, hadmi, hpc, hrsp⟩ hkeep
    obtain ⟨s, pc⟩ := st
    dsimp only at hpc hrsp hkeep
    subst hpc
    have hsA : s.dmem =⋆ KeySet U ⋆ Eq A := hkeep _ hA
    have hne : p.toExecutable.addrOf j ≠ ra := fun h =>
      hra (h ▸ Profile.containsAddr_instr hj)
    have heq := Profile.step_eq_tree hj s
    have hc : Checked (sp (p.toExecutable.addrOf j) s.regs.rsp.toBitVec).1
        (sp (p.toExecutable.addrOf j) s.regs.rsp.toBitVec).2 mid
        (Profile.tree i s ⟨p.toExecutable.addrOf j, p.toExecutable.addrOf (j + 1)⟩) := by
      unfold step1CS at hstep; rwa [heq] at hstep
    have hdS : (frameAt p S j).depth ≤ S := by
      simp only [instrOk, Bool.and_eq_true, decide_eq_true_eq] at hadmi; exact hadmi.1.1.1
    by_cases hi : i = retI
    · subst hi
      have h0 : (frameAt p S j).depth = 0 := by
        simp only [instrOk, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hadmi
        simpa [isRetI, retI] using hadmi.1.2
      have hrsp' : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec := by rw [hrsp, h0]; simp
      have halign' : s.regs.rsp.toBitVec.toNat % 16 = 8 := hrsp' ▸ halign
      have hcell' : s.dmem =⋆ RetCell ra s.regs.rsp.toBitVec ⋆ (KeySet U ⋆ R1) :=
        hrsp' ▸ sep_frame hsA hcell
      have hret := ret_of_cell _ ra s halign' hcell'
        ⟨p.toExecutable.addrOf j, p.toExecutable.addrOf (j + 1)⟩
      rw [Profile.slot_congr hrsp' halign' halign] at hret
      refine .ret _ _ ⟨j, _, hj, ⟨hadmi, rfl⟩, rfl, hrsp⟩ hne (UInt64.toBitVec_inj.mp hrsp')
        hkeep (heq.trans hret) ?_
      have hmid : mid ⟨{ s with regs := s.regs.set64 .rsp (s.regs.get64 .rsp + 8) }, ra⟩ := by
        rw [hret] at hc; exact hc.2
      have := Profile.eventually_stutter (fun s => Profile.step_outside hra s)
        (hall _ hmid).of_step1CS
      exact this.resolve_right fun hz => hra (hZ _ hz)
    · have hok := (instr_safeR (base := base) (G := indexed p = true) (r := t.regs.rsp.toBitVec)
        hadmi).resolve_left hi
      -- The postcondition of the step, with the invariant after a store to an indexed address.
      have hc' : Checked (sp (p.toExecutable.addrOf j) s.regs.rsp.toBitVec).1
          (sp (p.toExecutable.addrOf j) s.regs.rsp.toBitVec).2
          (fun st => mid st ∧ (heapStoreI i = true → KeepU U t.dmem st.data.dmem))
          (Profile.tree i s ⟨p.toExecutable.addrOf j, p.toExecutable.addrOf (j + 1)⟩) := by
        by_cases hh : heapStoreI i = true
        · have hh' := hh
          unfold heapStoreI at hh'
          split at hh'
          · exact (heapStore_keepU hh' s _ (hwr _ _) hc).mono (fun _ h => h) (fun _ h => h)
              fun _ h => ⟨h.1, fun _ => hkeep.trans h.2⟩
          · cases hh'
        · exact hc.mono (fun _ h => h) (fun _ h => h) fun _ h => ⟨h, fun h' => absurd h' hh⟩
      have henv : Env (tail p) base t.regs.rsp.toBitVec S K (frameAt p S j) s := by
        refine ⟨⟨_, sep_frame hsA hRc⟩, hrsp, ?_, hSb, hKb, hdS⟩
        have h1 := sep_frame hsA hargs
        rw [sep_comm_l] at h1
        have h2 := split_res hS64 hU h1
        rw [sep_comm_l (KeySet _) (Owned _ _)] at h2
        exact ⟨_, h2⟩
      have hsafe := (hok hC (indexed_of_instr hj) s
        ⟨p.toExecutable.addrOf j, p.toExecutable.addrOf (j + 1)⟩ henv _
        (Checked.all hc')).checked hc
      have hpcf : PcFrame p S (p.toExecutable.addrOf j) (frameAt p S j) := ⟨j, i, hj, rfl, rfl⟩
      rw [hrsp] at hsafe
      have hsafe' := hsafe.ok_mono
        (ok' := fun x => (∃ f, PcFrame p S (p.toExecutable.addrOf j) f ∧
          ReadOKS base (dataSize (tail p)) (indexed p = true) t.dmem t.regs.rsp.toBitVec S K f x) ∧
          ∃ f, PcFrame p S (p.toExecutable.addrOf j) f ∧ SpanIn (fun a =>
            (sp (p.toExecutable.addrOf j) (t.regs.rsp.toBitVec - .ofNat 64 f.depth)).1 a ∨
            (sp (p.toExecutable.addrOf j) (t.regs.rsp.toBitVec - .ofNat 64 f.depth)).2 a) x)
        (wok' := writeSpanS p t.regs.rsp.toBitVec S sp (p.toExecutable.addrOf j))
        (fun x ⟨h, hx⟩ => ⟨⟨_, hpcf, match h with
          | .inl (.inl h) => .inl (.inl h)
          | .inl (.inr ⟨hg, hm⟩) => .inl (.inr ⟨hg, fun a h1 h2 =>
              mem_of_keySet_eq hsA hA _ (hm a h1 h2)⟩)
          | .inr h => .inr h⟩, ⟨_, hpcf, hx⟩⟩)
        (fun x ⟨h, hx⟩ => ⟨j, i, hj, rfl, h.imp_right And.right, hx⟩)
      rw [← heq] at hsafe'
      refine .step _ (fun m => mid m ∧ ((mid m ∧ (heapStoreI i = true →
          KeepU U t.dmem m.data.dmem)) ∧ NextF (tail p) S true (labelFrames p S) (frameAt p S j) i
          t.regs.rsp.toBitVec s _ m))
        ⟨j, i, hj, ⟨hadmi, hi⟩, rfl, hrsp⟩ hne hkeep (hsafe'.mono fun _ _ => trivial)
        (Profile.all_of_leaves (Checked.all hstep) hsafe'.leaves) ?_ ?_
      · rintro m ⟨-, -, hm⟩ f g hf hg
        obtain ⟨j', i', hj', -, hpc', -, hfs⟩ := next_of_nextF hs t.regs.rsp.toBitVec hj hi s m hm
        rw [PcFrame.unique hf hpcf, PcFrame.unique hg ⟨j', i', hj', hpc', rfl⟩]
        exact hfs
      · rintro m ⟨hm, ⟨-, hkm⟩, hm'⟩
        obtain ⟨j', i', hj', ha', hpc', hrsp', -⟩ :=
          next_of_nextF hs t.regs.rsp.toBitVec hj hi s m hm'
        refine ih m hm ⟨j', i', hj', ha', hpc', hrsp'⟩ ?_
        rcases hm'.1 with hk | ⟨-, hh⟩
        · exact hkeep.trans (KeepU.keep hS64 hU hk)
        · exact hkm hh

/-! ### The program the profile checks -/

theorem retarget_of_not_used {fb l : Kraken.Label} {d : Directive}
    (h : (Directive.usedLabels d).contains fb = false) : retarget fb l d = d := by
  unfold retarget
  split
  · rename_i l'
    have hu : Directive.usedLabels (.instr (.regular .W64 .W64
        (.jmp (.rel (.sub (.label l') .after_current_instruction))))) = [l'] := rfl
    rw [hu, List.contains_cons, List.contains_nil, Bool.or_false] at h
    have : (l' == fb) = false := by
      rw [beq_eq_false_iff_ne]; rintro rfl; simp at h
    simp only [this, Bool.false_eq_true, ite_false]
  · rfl

/-- The program that `admitsFallback` checks is `p` with its one `jmp fb` made a `jmp entry`. -/
theorem retarget_eq_set {p : Program} {entry fb : Kraken.Label} {C : Caps} {S K : Nat}
    {W : Bool} (h : admitsFallback p entry fb C S K W = true) {js : Nat}
    (hjs : p[js]? = some (.instr (jmpInstr fb))) :
    p.map (retarget fb entry) = p.set js (.instr (jmpInstr entry)) := by
  simp only [admitsFallback, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨-, -⟩, -⟩, hu⟩, -⟩, -⟩ := h
  rw [← List.countP_eq_length_filter] at hu
  obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp hjs
  have h0 := List.countP_set (p := fun d : Directive => d.usedLabels.contains fb)
    (a := (.label fb : Directive)) hlt
  have hl : (Directive.usedLabels (.label fb : Directive)).contains fb = false := rfl
  have hg : (Directive.usedLabels (.instr (jmpInstr fb))).contains fb = true := by
    show [fb].contains fb = true
    simp
  rw [hu, hget, hg, hl] at h0
  simp only [ite_true, Bool.false_eq_true, ite_false, Nat.sub_self, Nat.add_zero] at h0
  have h0 := List.countP_eq_zero.mp h0
  apply List.ext_getElem?
  intro k
  rw [List.getElem?_map, List.getElem?_set]
  by_cases hk : js = k
  · subst hk
    simp [hlt, hget, retarget, jmpInstr]
  · simp only [hk, ite_false]
    cases hpk : p[k]? with
    | none => rfl
    | some d =>
      simp only [Option.map_some, Option.some.injEq]
      apply retarget_of_not_used
      have hm : d ∈ p.set js (.label fb) := by
        apply List.mem_iff_getElem?.mpr
        exact ⟨k, by rw [List.getElem?_set]; simp [hk, hpk]⟩
      simpa using h0 d hm

/-- The fallback symbol of an admitted routine is not a label of it. -/
theorem findIdx_none_of_admitsFallback {p : Program} {entry fb : Kraken.Label} {C : Caps}
    {S K : Nat} {W : Bool} (h : admitsFallback p entry fb C S K W = true) : p.findIdx?
    (·.isLabel fb) = none := by
  simp only [admitsFallback, Bool.and_eq_true] at h
  have hn : (Kraken.Program.labels p).contains fb = false := by
    have := h.1.1.1.2
    simpa using this
  rw [List.findIdx?_eq_none_iff]
  intro d hd
  cases d with
  | label l =>
    cases hl : Kraken.Directive.isLabel fb (.label l)
    · rfl
    · rw [Kraken.Directive.isLabel_iff] at hl
      cases hl
      have : fb ∈ Kraken.Program.labels p := List.mem_filterMap.mpr ⟨_, hd, rfl⟩
      simp [this] at hn
  | instr _ | byteArray _ | word _ => rfl

/-- A list with the entry at `j` replaced by one with the same image has the same image. -/
theorem map_set_of_eq {α β : Type _} (g : α → β) :
    ∀ (w : List α) (j : Nat) (y : α), (∀ x ∈ w[j]?, g y = g x) → (w.set j y).map g = w.map g
  | [], _, _, _ => rfl
  | x :: w, 0, y, h => by simp [h x rfl]
  | x :: w, j + 1, y, h => by
    simp only [List.set_cons_succ, List.map_cons]
    rw [map_set_of_eq g w j y (by simpa using h)]

theorem dataBytes_set_instr {p : Program} {j : Nat} {i i' : Instr} (hj : p[j]? = some (.instr i)) :
    dataBytes (p.set j (.instr i')) = dataBytes p := by
  simp only [dataBytes, List.flatMap_def]
  rw [map_set_of_eq _ _ _ _ fun x hx => by rw [hj] at hx; cases hx; rfl]

theorem dataIdx_set_instr {p : Program} {j : Nat} {i i' : Instr} (hj : p[j]? = some (.instr i)) :
    dataIdx (p.set j (.instr i')) = dataIdx p := by
  have h := map_set_of_eq Directive.isData p j (.instr i') fun x hx => by
    rw [hj] at hx; cases hx; rfl
  unfold dataIdx
  rw [← Function.id_comp Directive.isData, ← List.findIdx_map, h, List.findIdx_map]

theorem labels_set_instr {p : Program} {j : Nat} {i i' : Instr} (hj : p[j]? = some (.instr i)) :
    Kraken.Program.labels (p.set j (.instr i')) = Kraken.Program.labels p := by
  simp only [Kraken.Program.labels]
  refine filterMap_set_of_none _ _ _ _ rfl ?_
  intro x hx
  rw [hj] at hx
  obtain rfl := Option.some.inj hx.symm
  rfl

section setLayout
variable {p : Program} [l : WellFormedLayout p] {j : Nat} {i i' : Instr}

/-- The program with the instruction at `j` replaced, in the layout of `p`, has the addresses of
`p`. -/
theorem setLayout_containsAddr (hj : p[j]? = some (.instr i)) {pc : Int64}
    (h : @Kraken.Program.ContainsAddr _ _ (p.set j (.instr i')) (setLayout p j i' i hj).toLayout
      pc) : Kraken.Program.ContainsAddr p pc := by
  obtain ⟨off, hoff, rfl⟩ := h
  refine ⟨off, ?_, rfl⟩
  have hm : (p.set j (.instr i')).mapIdx (fun k _ => (setLayout p j i' i hj).size k) =
      p.mapIdx (fun k _ => l.size k) := by
    apply List.ext_getElem?
    intro k
    simp only [List.getElem?_mapIdx, List.getElem?_set, setLayout_size]
    by_cases hk : j = k
    · subst hk; simp [(List.getElem?_eq_some_iff.mp hj).1]
    · simp [hk]
  simp only [Kraken.Program.size] at hoff ⊢
  rwa [hm] at hoff

end setLayout

/-! ### From the first exit to the run of the checked program -/

/-- The jump to the external label `F` at `js` leads to its bound address `fb`. -/
theorem stub_step {p : Program} [WellFormedLayout p] {F : Kraken.Label} {fb : Int64} {js : Nat}
    (hj : p[js]? = some (.instr (jmpInstr F))) (hF : p.findIdx? (·.isLabel F) = none)
    {rd wr : BitVec 64 → Prop} {d : MachineData} {mid : MachineState → Prop}
    (h : step1CWith [(F, fb)] rd wr p.toExecutable ⟨d, p.toExecutable.addrOf js⟩ mid) :
    mid ⟨d, fb⟩ := by
  unfold step1CWith at h
  rw [stepWith_eq_tree _ hj] at h
  letI : Labels := p.toExecutable.labelsWith [(F, fb)]
  rw [tree_jmp, checked_exec, checked_done,
    Kraken.label!_labelsWith_of_lookup (a := fb) hF (by simp [List.lookup])] at h
  exact h

/-- A run to the first exit from the fallback's address is already there. -/
theorem FirstExit.at_fb {e : Executable} {ext : List (Kraken.Label × Int64)}
    {sp : MachineData → Spans} {ra fb : Int64} {Ret Exit : MachineData → Prop} {d : MachineData}
    (h : FirstExit e ext sp ra fb Ret Exit ⟨d, fb⟩) : (fb = ra ∧ Ret d) ∨ Exit d := by
  cases h with
  | exit _ h => exact h.imp id And.right
  | step _ _ _ hfb => exact absurd rfl hfb

/-- **The run of the checked program.** A run to the first exit of `p`, with the external label
`F` of the jump at `js` bound at `fb`, is a run of `p` with that jump made a `jmp lb`, checked
against any spans `sp` that contain those of the run, to the first exit or to the jump at `js`,
where the run of `p` would go to `fb` next. -/
theorem eventually_of_firstExit {p : Program} [WellFormedLayout p] {F lb : Kraken.Label}
    {js : Nat} (hj : p[js]? = some (.instr (jmpInstr F))) (hF : p.findIdx? (·.isLabel F) = none)
    (hcl : Program.usedLabels (p.set js (.instr (jmpInstr lb))) ⊆ Kraken.Program.labels p)
    {spE : MachineData → Spans} {sp : Int64 → BitVec 64 → Spans}
    (hsp : ∀ (st : MachineState) a,
      ((spE st.data).1 a → (sp st.pc st.data.regs.rsp.toBitVec).1 a) ∧
      ((spE st.data).2 a → (sp st.pc st.data.regs.rsp.toBitVec).2 a))
    {fb ra : Int64} {Ret Exit : MachineData → Prop} {st : MachineState}
    (h : FirstExit p.toExecutable [(F, fb)] spE ra fb Ret Exit st) :
    Eventually (step1CS sp (Kraken.Layout.apply (p.set js (.instr (jmpInstr lb)))
        (setLayout p js (jmpInstr lb) (jmpInstr F) hj).toLayout))
      (fun st => ((st.pc = ra ∧ Ret st.data) ∨ (st.pc = fb ∧ Exit st.data)) ∨
        (st.pc = p.toExecutable.addrOf js ∧ ((fb = ra ∧ Ret st.data) ∨ Exit st.data))) st := by
  induction h with
  | exit st h => exact .done _ (.inl h)
  | step st mid hra hfb hstep hall ih =>
    by_cases hpc : st.pc = p.toExecutable.addrOf js
    · obtain ⟨d, pc⟩ := st
      dsimp only at hpc
      subst hpc
      exact .done _ (.inr ⟨rfl, (hall _ (stub_step hj hF hstep)).at_fb⟩)
    · refine .step st mid ?_ ih
      unfold step1CS
      rw [step_setLayout _ hj hcl [(F, fb)] hpc]
      exact Checked.mono (fun a => (hsp st a).1) (fun a => (hsp st a).2) (fun _ h => h) hstep

/-! ### The in-place stack-frame theorem -/

/-- The addresses an in-place routine may write: the reservation and, when the count is 1, the
object's data (the write span of `guardSpans` and `bodySpans`, which also excludes the count). -/
def Writable (d : Nat) (t : MachineData) (g : Int32 × ByteArray) (a : BitVec 64) : Prop :=
  ResSpan d t a ∨ (g.1 = 1 ∧ DataSpan t.regs.rdi.toBitVec g.2.size a)

/-- The spans of the specification for a step at `pc` with `rsp` at `rsp`: `guardSpans` at the
entry address `start`, `spansAt rsp` elsewhere. -/
def runSpans (d : Nat) (t : MachineData) (g : Int32 × ByteArray) (start pc : Int64)
    (rsp : BitVec 64) : Spans :=
  if pc = start then guardSpans d t g else spansAt d t g rsp

/-- The facts of the in-place precondition that the first-return theorem uses: the memory is a
memory with keys `Writable` and a frame `A` holding the return cell, the constants and the stack
arguments. -/
theorem PreInPlace.parts {β : Sort u} [SysVFn β] {d : Nat} {prog : Program}
    [WellFormedLayout prog] {R : Mem 64 → Prop} {sa : List UInt64} {ra : Int64}
    {t : MachineData} {g : Int32 × ByteArray} (ht : PreInPlace d prog R β sa ra t g) :
    ∃ A : Mem 64, (t.dmem =⋆ KeySet (Writable d t g) ⋆ Eq A) ∧
      (∃ R1, A =⋆ RetCell ra t.regs.rsp.toBitVec ⋆ R1) ∧
      HasConsts (dataBytes prog) (prog.toExecutable.addrOf (dataIdx prog)).toBitVec A ∧
      (∃ R2, A =⋆ Owned (8 * sa.length) (t.regs.rsp.toBitVec + 8) ⋆ R2) := by
  suffices H : ∃ X, t.dmem =⋆ KeySet (Writable d t g) ⋆ (RetCell ra t.regs.rsp.toBitVec ⋆
      (Consts prog ⋆ (StackArgs sa t.regs.rsp.toBitVec ⋆ X))) by
    obtain ⟨X, x, A, hu, hd, hx, hA⟩ := H
    refine ⟨A, ⟨x, A, hu, hd, hx, rfl⟩, ⟨_, hA⟩, ?_, ?_⟩
    · rw [sep_comm_l] at hA
      exact ⟨_, sep_mono (fun _ h => h.symm) (fun _ h => h) hA⟩
    · rw [sep_comm_l (Consts _) (StackArgs _ _), sep_comm_l (RetCell _ _) (StackArgs _ _)] at hA
      exact ⟨_, sep_mono (fun m h => ⟨stackBytes sa, stackBytes_length sa, h⟩) (fun _ h => h) hA⟩
  have h := ht.2.2
  unfold InPlaceFrame at h
  by_cases h1 : g.1 = 1
  · simp only [h1, ↓reduceIte] at h
    rw [sep_comm_l (RcCell _ _) (Data _ _), sep_comm_l (StackArgs _ _) (Data _ _),
      sep_comm_l (Consts _) (Data _ _), sep_comm_l (Reserve _ _) (Data _ _),
      sep_comm_l (RetCell _ _) (Data _ _), sep_comm_l (RetCell _ _) (Reserve _ _),
      ← sep_assoc] at h
    refine ⟨_, sep_mono (fun x hx => ?_) (fun _ h => h) h⟩
    refine (keySet_of_sep (sep_mono (fun m hm => keySet_of_owned ⟨_, rfl, hm⟩)
      (fun _ hm => keySet_of_owned hm) hx)).congr fun a => ?_
    have hl : g.2.data.toList.length = g.2.size := by
      rw [Array.length_toList, ByteArray.size_data]
    rw [hl]
    exact ⟨fun h => h.elim (fun h => .inr ⟨h1, h⟩) .inl,
      fun h => h.elim .inr fun h => .inl h.2⟩
  · simp only [h1, ↓reduceIte] at h
    rw [sep_comm_l (RetCell _ _) (Reserve _ _)] at h
    refine ⟨_, sep_mono (fun _ hm => (keySet_of_owned hm).congr fun a => ?_) (fun _ h => h) h⟩
    exact ⟨.inl, fun h => h.elim id fun h => absurd h.1 h1⟩

/-- **The stack frame of an in-place routine.** For an in-place routine `lit` that implements `f`
and that the profile admits with a capability set `C`, called as in
`ImplementsInPlace.firstExit`, and `js` the index of its fallback stub `jmp fbSym`: the program
the profile checks, `lit` with the stub made `jmp entry`, in the layout of `lit`, runs from the
entry to its first `ret` or to the stub, as `Certified.firstReturn` describes, with stores. Away
from the stub its steps are those of `lit` with `fbSym` bound at `fb` (`step_setLayout`). Before
the `ret` or the stub, every step is at an instruction admitted with `C`, with `rsp` in its frame
(`AtStep`); reads only what the profile allows (`readSpan`) and what the specification allows (`guardSpans`
for the guard, `spansAt` the frame's `rsp` after it); writes only inside the reservation at or above
the red zone of the frame's `rsp`, or by a store to an indexed address, and in either case only what
the specification allows (`writeSpanS`), which after the guard is the reservation at or above that
red zone and, when the count is 1, the object's data; changes memory only inside the reservation and
that data (`KeepU`); and is followed by a step whose frame follows its own (`Advance`). The `ret` is
at the entry `rsp`, and the state right after it is at `ra` and satisfies `RetInPlace`, or, when
`ra = fb`, possibly `Intact` instead. At the stub, memory is still kept outside the
reservation and that data, and the state satisfies `Intact` (the jump changes nothing but the
PC), or, when `ra = fb`, possibly `RetInPlace` instead. -/
theorem ImplementsInPlace.firstReturn {β : Sort u} [SysVFn β] {lit : Program}
    {entry fbSym : Kraken.Label} {f : ByteArray → β} {stack stackArgs : Nat}
    {C : Caps} (hi : ImplementsInPlace lit entry fbSym f stack stackArgs)
    (hadm : admitsInPlace lit entry fbSym .rdi C stack stackArgs = true)
    [L : WellFormedLayout lit]
    (hal : ConstsAligned lit) (fb : Int64) (hfb : ¬ Kraken.Program.ContainsAddr lit fb)
    (R : Mem 64 → Prop) (ra : Int64) (hra : ¬ Kraken.Program.ContainsAddr lit ra)
    (sa : List UInt64) (hsa : sa.length = stackArgs) (t : MachineData) (g : Int32 × ByteArray)
    (ht : PreInPlace stack lit R β sa ra t g) {js : Nat}
    (hjs : lit[js]? = some (.instr (jmpInstr fbSym))) :
    letI := setLayout lit js (jmpInstr entry) (jmpInstr fbSym) hjs
    FirstReturnF (lit.set js (.instr (jmpInstr entry))).toExecutable
      (readSpanS (lit.set js (.instr (jmpInstr entry))) t.dmem t.regs.rsp.toBitVec stack stackArgs
        (runSpans stack t g L.start))
      (writeSpanS (lit.set js (.instr (jmpInstr entry))) t.regs.rsp.toBitVec stack
        (runSpans stack t g L.start))
      (Advance (lit.set js (.instr (jmpInstr entry))) stack) (KeepU (Writable stack t g) t.dmem)
      ra t ht.1
      (AtRet (lit.set js (.instr (jmpInstr entry))) C stack stackArgs t.regs.rsp.toBitVec true)
      (AtStep (lit.set js (.instr (jmpInstr entry))) C stack stackArgs t.regs.rsp.toBitVec true)
      (fun st => (st.pc = lit.toExecutable.addrOf js ∧
          ((fb = ra ∧ RetInPlace stack lit R f sa ra t g st.data) ∨
            Intact stack (InPlaceFrame lit R β sa t g) ra t st.data)) ∧
        KeepU (Writable stack t g) t.dmem st.data.dmem)
      (fun st => (st.pc = ra ∧ RetInPlace stack lit R f sa ra t g st.data) ∨
        (st.pc = fb ∧ Intact stack (InPlaceFrame lit R β sa t g) ra t st.data))
      ⟨t, L.start⟩ := by
  have hSb := hi.1
  have hKb := hi.2.1
  have hsub := hadm
  simp only [admitsInPlace, Bool.and_eq_true] at hsub
  obtain ⟨-, hfbk⟩ := hsub
  have hadm' :
      admits (lit.set js (.instr (jmpInstr entry))) entry C stack stackArgs true = true := by
    have h := hfbk
    simp only [admitsFallback, Bool.and_eq_true] at h
    rw [← retarget_eq_set hfbk hjs]
    exact h.2
  have hF := findIdx_none_of_admitsFallback hfbk
  have hcl : Program.usedLabels (lit.set js (.instr (jmpInstr entry))) ⊆
      Kraken.Program.labels lit := fun l hl =>
    labels_set_instr hjs ▸ (shape_of_admits hadm').closed l hl
  letI := setLayout lit js (jmpInstr entry) (jmpInstr fbSym) hjs
  obtain ⟨A, hA, ⟨R1, hcell⟩, hcon, ⟨R2, hargs⟩⟩ := PreInPlace.parts ht
  rw [hsa] at hargs
  have hcon' : HasConsts (dataBytes (lit.set js (.instr (jmpInstr entry))))
      ((lit.set js (.instr (jmpInstr entry))).toExecutable.addrOf
        (dataIdx (lit.set js (.instr (jmpInstr entry))))).toBitVec A := by
    rw [dataBytes_set_instr hjs, dataIdx_set_instr hjs, setLayout_addrOf hjs]
    exact hcon
  have hout : ∀ pc, ¬ Kraken.Program.ContainsAddr lit pc →
      ¬ Kraken.Program.ContainsAddr (lit.set js (.instr (jmpInstr entry))) pc :=
    fun _ h h' => h (setLayout_containsAddr hjs h')
  refine firstReturnS_of_eventually hadm' hSb hKb ra (hout _ hra) t ht.1 (Writable stack t g)
    (fun _ h => .inl h) A hA R1 hcell hcon' R2 hargs (runSpans stack t g L.start) ?_ ?_ ?_ ?_
  · intro pc x a h
    unfold runSpans at h
    split at h
    · exact h.1
    · exact h.1.1
  · rintro st (⟨h, -⟩ | ⟨h, -⟩) <;> rw [h]
    · exact hout _ hra
    · exact hout _ hfb
  · rintro st ⟨h, -⟩
    rw [h, ← setLayout_addrOf hjs js]
    exact Profile.containsAddr_instr
      (List.getElem?_set_self (List.getElem?_eq_some_iff.mp hjs).1)
  · have hfe := hi.firstExit hadm hal fb hfb R ra hra sa hsa t g ht
    by_cases hpc : L.start = lit.toExecutable.addrOf js
    · rw [hpc] at hfe
      refine .done _ (.inr ⟨hpc, (stub_step hjs hF hfe).at_fb⟩)
    · have hsp : ∀ (st : MachineState) a,
          ((stepSpans stack t g st.data).1 a →
            (runSpans stack t g L.start st.pc st.data.regs.rsp.toBitVec).1 a) ∧
          ((stepSpans stack t g st.data).2 a →
            (runSpans stack t g L.start st.pc st.data.regs.rsp.toBitVec).2 a) := by
        intro st a
        unfold runSpans stepSpans
        split
        · exact ⟨fun h => h.1.1, fun h => h.1⟩
        · exact ⟨id, id⟩
      have h0 : step1CS (runSpans stack t g L.start)
          (lit.set js (.instr (jmpInstr entry))).toExecutable ⟨t, L.start⟩
          (FirstExit lit.toExecutable [(fbSym, fb)] (stepSpans stack t g) ra fb
            (RetInPlace stack lit R f sa ra t g)
            (Intact stack (InPlaceFrame lit R β sa t g) ra t)) := by
        unfold step1CS
        rw [step_setLayout _ hjs hcl [(fbSym, fb)] hpc]
        have e : runSpans stack t g L.start L.start t.regs.rsp.toBitVec = guardSpans stack t g := by
          simp [runSpans]
        rw [e]
        exact hfe
      exact .step _ _ h0 fun m hm => eventually_of_firstExit hjs hF hcl hsp hm

/-- The stack frame of an in-place routine, for a certified one. -/
theorem CertifiedInPlace.firstReturn {β : Sort u} [SysVFn β] {lit : Program}
    {entry fbSym : Kraken.Label} {f : ByteArray → β} {stack stackArgs : Nat}
    {caps : Profile.Caps}
    (c : CertifiedInPlace lit entry fbSym f stack stackArgs caps) [L : WellFormedLayout lit]
    (hal : ConstsAligned lit) (fb : Int64) (hfb : ¬ Kraken.Program.ContainsAddr lit fb)
    (R : Mem 64 → Prop) (ra : Int64) (hra : ¬ Kraken.Program.ContainsAddr lit ra)
    (sa : List UInt64) (hsa : sa.length = stackArgs) (t : MachineData) (g : Int32 × ByteArray)
    (ht : PreInPlace stack lit R β sa ra t g) {js : Nat}
    (hjs : lit[js]? = some (.instr (jmpInstr fbSym))) :
    letI := setLayout lit js (jmpInstr entry) (jmpInstr fbSym) hjs
    FirstReturnF (lit.set js (.instr (jmpInstr entry))).toExecutable
      (readSpanS (lit.set js (.instr (jmpInstr entry))) t.dmem t.regs.rsp.toBitVec stack stackArgs
        (runSpans stack t g L.start))
      (writeSpanS (lit.set js (.instr (jmpInstr entry))) t.regs.rsp.toBitVec stack
        (runSpans stack t g L.start))
      (Advance (lit.set js (.instr (jmpInstr entry))) stack) (KeepU (Writable stack t g) t.dmem)
      ra t ht.1
      (AtRet (lit.set js (.instr (jmpInstr entry))) caps stack stackArgs t.regs.rsp.toBitVec true)
      (AtStep (lit.set js (.instr (jmpInstr entry))) caps stack stackArgs t.regs.rsp.toBitVec true)
      (fun st => (st.pc = lit.toExecutable.addrOf js ∧
          ((fb = ra ∧ RetInPlace stack lit R f sa ra t g st.data) ∨
            Intact stack (InPlaceFrame lit R β sa t g) ra t st.data)) ∧
        KeepU (Writable stack t g) t.dmem st.data.dmem)
      (fun st => (st.pc = ra ∧ RetInPlace stack lit R f sa ra t g st.data) ∨
        (st.pc = fb ∧ Intact stack (InPlaceFrame lit R β sa t g) ra t st.data))
      ⟨t, L.start⟩ :=
  c.implements.firstReturn c.subset hal fb hfb R ra hra sa hsa t g ht hjs

end AsmExtern
