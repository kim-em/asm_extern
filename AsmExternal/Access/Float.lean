/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExternal.Access.Float.Shape
import all Kraken.Separation

/-!
# The first-return theorem for `float-v1`

`docs/floats.md` §6.3 and §8, and `docs/stack.md` §3: the integer profile's first-return theorem
(`IntProfile.firstReturn`), restated over `SafeA`. Before its first `ret`, an admitted float
routine issues no `nonmem` effect; its only reads are those `readSpan` allows: its own constants,
and, if it reads through an indexed address, bytes of the entry memory (with the empty frame, the
call's footprint), its stack reservation and its stack arguments; and its only writes are inside
the reservation. `rsp` keeps its entry value, and data memory its entry value outside the
reservation (`Keep`).

The dispatcher (`instr_safeR`) sends each admitted instruction to `ret`, to an `int-v1` row
(`IntProfile.StepOK`, whose trees issue no data request at all, `Safe.safeR`), or to a row that
reads data or takes the address of data (`StepOKA`, `AsmExternal.Access.Float.Rows`). The latter
take the step's `Effects.All` premise, which is what bounds an indexed read. Successors are the
next instruction or, for an `int-v1` row only, a label it names, which `admits` requires not to
be a tail label, so it is a label of the code (`code_label`) and leads to an instruction. A
`StepOKA` row never jumps: the label of a constant operand or of a `lea` is not a successor.
-/

open Kraken (Labels label! WellFormedLayout Layout)
open Kraken.X64
open Kraken.X64.Stack
open Std.ExtHashMap

universe u

@[expose] public section

namespace AsmExternal.FloatProfile

open IntProfile (retI retD tree AtInstr slot ret_of_cell)

/-- The reads allowed before the first `ret`, for an entry memory `m`, entry `rsp` `r`, stack
budget `S` and `K` stack argument words: spans of the program's constants; if the program reads
through an indexed address, bytes of `m` (`docs/floats.md` §6.3); and the reservation and the
stack arguments (`docs/stack.md` §4). -/
def readSpan (p : Program) [Layout p] (m : Mem 64) (r : BitVec 64) (S K : Nat) :
    Std.Rco Kraken.AddressBound → Prop :=
  ReadOKS (p.toExecutable.addrOf (dataIdx p)).toBitVec (dataBytes p).length (indexed p = true) m
    r S K

/-- Where a successful step of an admitted instruction may end: `rsp` as in `s`, data memory as
in `s` outside the reservation (`Keep`), and the PC at the next instruction or at a label the
instruction names that is not a tail label. -/
def NextF [Labels] (t : Program) (r : BitVec 64) (S : Nat) (i : Instr) (s : MachineData)
    (p : Std.Rco Int64) (st : MachineState) : Prop :=
  st.data.regs.rsp = s.regs.rsp ∧ Keep r S s.dmem st.data.dmem ∧
    (st.pc = p.upper ∨ ∃ l ∈ i.usedLabels, labelOffset t l = none ∧ st.pc = label! l)

/-- The four kinds of admitted general-purpose instruction. -/
theorem regularOp_cases {t : Program} {S K : Nat} {w : Width} {o : Operation w}
    (h : regularOp t S K o = true) :
    (∃ d a, o = .lea d a ∧ IntProfile.wr d = true) ∨
    (∃ d a, o = .mov d (.regOrMem (.mem a)) ∧ movLoad t S K w d a = true) ∨
    (∃ a src, o = .mov (.mem a) src ∧ movStore S w a src = true) ∨
    intRow t o = true := by
  unfold regularOp at h
  split at h
  · split at h
    · simp only [Bool.and_eq_true] at h
      exact .inl ⟨_, _, rfl, h.2⟩
    · exact .inr (.inr (.inr h))
  · exact .inr (.inl ⟨_, _, rfl, h⟩)
  · exact .inr (.inr (.inl ⟨_, _, rfl, h⟩))
  · exact .inr (.inr (.inr h))

/-- **The dispatcher.** Every admitted instruction is `ret`, or, in a state meeting `Env`, its
closed tree, if all its successful outcomes satisfy `Q`, reads only what `ReadOKS` allows, writes
only inside the reservation, and ends in states satisfying `Q` and `NextF`. -/
theorem instr_safeR [Labels] {t : Program} {base : BitVec 64} {G : Prop} {r : BitVec 64}
    {S K : Nat} {i : Instr} (h : instr t S K i = true) :
    i = retI ∨ ∀ (_ : ConstsOK t base) (_ : instrIndexed i = true → G) (s : MachineData)
      (p : Std.Rco Int64), Env t base r S K s →
      ∀ Q : MachineState → Prop, (tree i s p).All Q →
      SafeA (ReadOKS base (dataSize t) G s.dmem r S K) (InRes r S)
        (fun st => Q st ∧ NextF t r S i s p st) (tree i s p) := by
  have ofA {i : Instr} (hA : StepOKA t base G r S K i) : ∀ (_ : ConstsOK t base)
      (_ : instrIndexed i = true → G) (s : MachineData) (p : Std.Rco Int64), Env t base r S K s →
      ∀ Q : MachineState → Prop, (tree i s p).All Q →
      SafeA (ReadOKS base (dataSize t) G s.dmem r S K) (InRes r S)
        (fun st => Q st ∧ NextF t r S i s p st) (tree i s p) :=
    fun hC hG s p hs Q hall => ((hA.safe_tree hC hG s p hs Q hall).safeA).mono
      fun st h => ⟨h.1, h.2.1, h.2.2.1 ▸ Keep.refl r S _, .inl h.2.2.2⟩
  have ofW {i : Instr} (hW : StepOKW r S K i) : ∀ (_ : ConstsOK t base)
      (_ : instrIndexed i = true → G) (s : MachineData) (p : Std.Rco Int64), Env t base r S K s →
      ∀ Q : MachineState → Prop, (tree i s p).All Q →
      SafeA (ReadOKS base (dataSize t) G s.dmem r S K) (InRes r S)
        (fun st => Q st ∧ NextF t r S i s p st) (tree i s p) :=
    fun _ _ s p hs Q hall => (hW.safe_tree _ hs.hS s p hs.rsp hs.stack Q hall).mono
      fun st h => ⟨h.1, h.2.1, h.2.2.1, .inl h.2.2.2⟩
  rcases i with ⟨aw, w, o⟩ | ⟨aw, w, o⟩
  · cases aw <;> simp only [instr] at h <;> try cases h
    rcases regularOp_cases h with ⟨d, a, rfl, hd⟩ | ⟨d, a, rfl, hm⟩ | ⟨a, src, rfl, hm⟩ | hi
    · exact .inr (ofA (stepOKA_lea hd))
    · exact .inr (ofA (stepOKA_movLoad hm))
    · exact .inr (ofW (stepOKW_movStore hm))
    · simp only [intRow, Bool.and_eq_true] at hi
      rcases IntProfile.instr_stepOK hi.1 with hr | hok
      · exact .inl hr
      · refine .inr fun _ _ s p _ Q hall =>
          ((IntProfile.Safe.safeR (hok.safe_tree s p)).safeA.and_all hall).mono ?_
        rintro st ⟨⟨h1, h2, h3 | ⟨l, hl, h3⟩⟩, hq⟩
        · exact ⟨hq, h1, h2 ▸ Keep.refl r S _, .inl h3⟩
        · exact ⟨hq, h1, h2 ▸ Keep.refl r S _,
            .inr ⟨l, hl, by simpa using List.all_eq_true.mp hi.2 l hl, h3⟩⟩
  · cases aw <;> cases w <;> simp only [instr] at h <;> try cases h
    rcases sseOp_stepOKA (base := base) (G := G) (r := r) h with hA | hW
    · exact .inr (ofA hA)
    · exact .inr (ofW hW)

/-- From any directive of the code, a run of labels leads to an admitted instruction at the
same address. -/
theorem next_instr {p : Program} [l : WellFormedLayout p] {entry : Kraken.Label} {S K : Nat}
    (hs : Shape p entry S K) :
    ∀ k : Nat, k < (code p).length → ∃ (j : Nat) (i : Instr), p[j]? = some (.instr i) ∧
      instr (tail p) S K i = true ∧ p.toExecutable.addrOf k = p.toExecutable.addrOf j := by
  obtain ⟨c', hc'⟩ := hs.last
  have hlen : (code p).length = c'.length + 1 := by rw [hc']; simp
  have hL : p[c'.length]? = some retD := by
    rw [getElem?_code p (by omega), hc']; simp
  have hdir : ∀ k, (hk : k < (code p).length) → codeDirective (tail p) S K (code p)[k] = true :=
    fun k hk => hs.code_dir _ (List.getElem_mem hk)
  intro k hk
  obtain ⟨n, hn⟩ : ∃ n, c'.length - k = n := ⟨_, rfl⟩
  induction n generalizing k with
  | zero =>
    obtain rfl : k = c'.length := by omega
    have := hdir _ hk
    have hk' : (code p)[c'.length] = retD := by
      have := getElem?_code p hk; rw [hL, List.getElem?_eq_getElem hk] at this
      exact (Option.some.inj this).symm
    rw [hk'] at this
    exact ⟨_, retI, hL, this, rfl⟩
  | succ n ih =>
    have hpk : p[k]? = some (code p)[k] := by rw [getElem?_code p hk]; simp
    have hd := hdir k hk
    generalize (code p)[k] = d at hpk hd
    cases d with
    | label lb =>
      obtain ⟨j, i, hj, hadm, heq⟩ := ih (k + 1) (by omega) (by omega)
      refine ⟨j, i, hj, hadm, ?_⟩
      rw [← heq]
      exact IntProfile.addrOf_eq_of_labels (Nat.le_succ k) fun m h1 h2 => by
        obtain rfl : m = k := by omega
        exact ⟨lb, hpk⟩
    | instr i => exact ⟨k, i, hpk, hd, rfl⟩
    | byteArray => simp [codeDirective] at hd
    | word => simp [codeDirective] at hd

/-- `IntProfile.FirstReturn`, with the steps before the first `ret` required to be
`SafeA ok wok` (reads in `ok` spans, writes in `wok` spans) instead of issuing no data request,
and data memory required to satisfy `M` instead of being the entry memory. -/
inductive FirstReturnF (e : Executable) (ok wok : Std.Rco Kraken.AddressBound → Prop)
    (M : Mem 64 → Prop) (ra : Int64)
    (t : MachineData) (h : t.regs.rsp.toBitVec.toNat % 16 = 8)
    (atRet atStep : MachineState → Prop) (Q : MachineState → Prop) : MachineState → Prop
  | ret (st : MachineState) (span : Std.Rco Int64) : atRet st →
      st.pc ≠ ra → st.data.regs.rsp = t.regs.rsp → M st.data.dmem →
      Executable.step e st .done =
        .require_exec_access span (fun _ =>
          .require_read_access (slot t.regs.rsp.toBitVec h) (fun _ =>
            .done ⟨{ st.data with regs := st.data.regs.set64 .rsp (st.data.regs.get64 .rsp + 8) },
              ra⟩)) →
      Q ⟨{ st.data with regs := st.data.regs.set64 .rsp (st.data.regs.get64 .rsp + 8) }, ra⟩ →
      FirstReturnF e ok wok M ra t h atRet atStep Q st
  | step (st : MachineState) (mid : MachineState → Prop) : atStep st →
      st.pc ≠ ra → st.data.regs.rsp = t.regs.rsp → M st.data.dmem →
      SafeA ok wok (fun _ => True) (Executable.step e st .done) →
      step1 e st mid → (∀ m, mid m → FirstReturnF e ok wok M ra t h atRet atStep Q m) →
      FirstReturnF e ok wok M ra t h atRet atStep Q st

theorem FirstReturnF.mono {e : Executable} {ok wok : Std.Rco Kraken.AddressBound → Prop}
    {M : Mem 64 → Prop} {ra : Int64}
    {t : MachineData} {h : t.regs.rsp.toBitVec.toNat % 16 = 8}
    {atRet atStep atRet' atStep' Q Q' : MachineState → Prop}
    (hR : ∀ st, atRet st → atRet' st) (hS : ∀ st, atStep st → atStep' st)
    (hQ : ∀ st, Q st → Q' st) {st : MachineState}
    (hf : FirstReturnF e ok wok M ra t h atRet atStep Q st) :
    FirstReturnF e ok wok M ra t h atRet' atStep' Q' st := by
  induction hf with
  | ret st span h0 h1 h2 h3 h4 h5 => exact .ret st span (hR _ h0) h1 h2 h3 h4 (hQ _ h5)
  | step st mid h0 h1 h2 h3 h4 h5 _ ih => exact .step st mid (hS _ h0) h1 h2 h3 h4 h5 ih

/-- `FirstReturnF` refines the `Eventually` of `CallSpec`. -/
theorem FirstReturnF.eventually {e : Executable} {ok wok : Std.Rco Kraken.AddressBound → Prop}
    {M : Mem 64 → Prop}
    {ra : Int64} {t : MachineData} {h : t.regs.rsp.toBitVec.toNat % 16 = 8}
    {atRet atStep Q : MachineState → Prop} {st : MachineState}
    (hf : FirstReturnF e ok wok M ra t h atRet atStep Q st) : Eventually (step1 e) Q st := by
  induction hf with
  | ret st span _ _ _ _ hstep hq =>
    refine .step _ (fun m => m = _) ?_ fun m hm => hm ▸ .done _ hq
    unfold step1; rw [hstep]; rfl
  | step st mid _ _ _ _ _ hstep _ ih => exact .step _ mid hstep ih

/-! ### Memory before the first `ret` -/

/-- Two memories that are the same frame `mr` with a reservation of `S` bytes at `b` have the
same addresses. -/
theorem mem_of_owned_eq {S : Nat} {b : BitVec 64} {mr m1 m2 : Mem 64}
    (h1 : m1 =⋆ Owned S b ⋆ Eq mr) (h2 : m2 =⋆ Owned S b ⋆ Eq mr) (a : BitVec 64)
    (ha : a ∈ m1) : a ∈ m2 := by
  obtain ⟨x1, y1, hu1, -, ⟨bs1, hl1, rfl⟩, rfl⟩ := h1
  obtain ⟨x2, y2, hu2, -, ⟨bs2, hl2, rfl⟩, rfl⟩ := h2
  subst hu1 hu2
  rw [union_eq, mem_union_iff] at ha ⊢
  rcases ha with ha | ha
  · rw [mem_At_iff] at ha
    obtain ⟨i, hi, rfl⟩ := ha
    exact .inl ((mem_At_iff _ _ _).2 ⟨i, by omega, rfl⟩)
  · exact .inr ha

/-- What the frame `mr` holds, framed, a memory that is `mr` with a reservation holds, framed by
the reservation as well. -/
theorem sep_of_owned_eq {S : Nat} {b : BitVec 64} {mr m : Mem 64} {A X : Mem 64 → Prop}
    (h : m =⋆ Owned S b ⋆ Eq mr) (hA : mr =⋆ A ⋆ X) : m =⋆ A ⋆ (Owned S b ⋆ X) := by
  have := sep_mono (fun _ h => h) (fun m' (h : mr = m') => h ▸ hA) h
  rwa [sep_comm_l] at this

/-- **The first-return theorem**, for any postcondition that forces `pc = ra`: an admitted float
program with stack budget `S` and `K` stack argument words, entered at its start in a state
whose data memory is a reservation of `S` bytes below an entry-aligned `rsp` and a frame `mr`
that holds the return cell, the program's constants and the `8K` bytes of stack arguments, that
eventually reaches `Q` on every path, with the return address outside the program, runs to its
first `ret`, reading before it only what `readSpan` allows and writing only inside the
reservation, with memory changed only inside the reservation (`Keep`), and the state right after
that `ret` satisfies `Q`. -/
theorem firstReturn_of_eventually {p : Program} {entry : Kraken.Label} {S K : Nat}
    (hadm : admits p entry S K = true) (hSb : S ≤ maxStack) (hKb : K ≤ maxStackArgs)
    [L : WellFormedLayout p] (ra : Int64)
    (hra : ¬ Kraken.Program.ContainsAddr p ra) (t : MachineData)
    (halign : t.regs.rsp.toBitVec.toNat % 16 = 8) (mr : Mem 64)
    (hres : t.dmem =⋆ Reserve S t.regs.rsp.toBitVec ⋆ Eq mr)
    (R1 : Mem 64 → Prop) (hcell : mr =⋆ RetCell ra t.regs.rsp.toBitVec ⋆ R1)
    (hcon : HasConsts (dataBytes p) (p.toExecutable.addrOf (dataIdx p)).toBitVec mr)
    (R2 : Mem 64 → Prop) (hargs : mr =⋆ Owned (8 * K) (t.regs.rsp.toBitVec + 8) ⋆ R2)
    {Q : MachineState → Prop} (hQ : ∀ st, Q st → st.pc = ra)
    (hev : Eventually (step1 p.toExecutable) Q ⟨t, L.start⟩) :
    FirstReturnF p.toExecutable (readSpan p t.dmem t.regs.rsp.toBitVec S K)
      (InRes t.regs.rsp.toBitVec S) (Keep t.regs.rsp.toBitVec S t.dmem) ra t halign
      (AtInstr p (· = retI)) (AtInstr p fun i => instr (tail p) S K i = true ∧ i ≠ retI) Q
      ⟨t, L.start⟩ := by
  have hs := shape_of_admits hadm
  have hC := constsOK hs
  have hdb := dataBytes_eq hs
  unfold readSpan
  rw [hdb] at hcon ⊢
  generalize (p.toExecutable.addrOf (dataIdx p)).toBitVec = base at hC hcon ⊢
  obtain ⟨Rc, hRc⟩ := hcon
  obtain ⟨c', hc'⟩ := hs.last
  have hclen : (code p).length = c'.length + 1 := by rw [hc']; simp
  have hcode : ∀ j, ∀ i, p[j]? = some (.instr i) → j < (code p).length := fun j i hj => by
    refine Nat.lt_of_not_le fun hge => ?_
    have := getElem?_tail p (j - (code p).length)
    rw [show (code p).length + (j - (code p).length) = j by omega, hj] at this
    have := isTail_of_mem_tail (List.mem_of_getElem? this.symm)
    simp [isTail] at this
  suffices H : ∀ st, Eventually (step1 p.toExecutable) Q st →
      (∃ (j : Nat) (i : Instr), p[j]? = some (.instr i) ∧ instr (tail p) S K i = true ∧
        st.pc = p.toExecutable.addrOf j) →
      st.data.regs.rsp = t.regs.rsp → Keep t.regs.rsp.toBitVec S t.dmem st.data.dmem →
      FirstReturnF p.toExecutable
        (ReadOKS base (dataSize (tail p)) (indexed p = true) t.dmem t.regs.rsp.toBitVec S K)
        (InRes t.regs.rsp.toBitVec S) (Keep t.regs.rsp.toBitVec S t.dmem) ra t halign
        (AtInstr p (· = retI)) (AtInstr p fun i => instr (tail p) S K i = true ∧ i ≠ retI) Q
        st by
    obtain ⟨j, i, hj, hadmi, heq⟩ := next_instr hs 0 (by omega)
    exact H _ hev ⟨j, i, hj, hadmi, by rw [← heq, Kraken.Executable.addrOf_zero]; rfl⟩ rfl
      (Keep.refl _ _ _)
  intro st hev
  induction hev with
  | done st hq =>
    rintro ⟨j, i, hj, -, hpc⟩ - -
    have := IntProfile.containsAddr_instr hj
    rw [← hpc, hQ st hq] at this
    exact absurd this hra
  | step st mid hstep hall ih =>
    rintro ⟨j, i, hj, hadmi, hpc⟩ hrsp hkeep
    obtain ⟨s, pc⟩ := st
    dsimp only at hpc hrsp hkeep
    subst hpc
    have hsr : s.dmem =⋆ Reserve S t.regs.rsp.toBitVec ⋆ Eq mr := hkeep _ hres
    have hrsp' : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec := congrArg UInt64.toBitVec hrsp
    have hne : p.toExecutable.addrOf j ≠ ra := fun h =>
      hra (h ▸ IntProfile.containsAddr_instr hj)
    have heq := IntProfile.step_eq_tree hj s
    letI : Labels := p.toExecutable.labels
    by_cases hi : i = retI
    · subst hi
      have halign' : s.regs.rsp.toBitVec.toNat % 16 = 8 := hrsp ▸ halign
      have hcell' : s.dmem =⋆ RetCell ra s.regs.rsp.toBitVec ⋆ (Reserve S _ ⋆ R1) :=
        hrsp' ▸ sep_of_owned_eq hsr hcell
      have hret := ret_of_cell _ ra s halign' hcell'
        ⟨p.toExecutable.addrOf j, p.toExecutable.addrOf (j + 1)⟩
      rw [IntProfile.slot_congr hrsp' halign' halign] at hret
      refine .ret _ _ ⟨j, _, hj, rfl, rfl⟩ hne hrsp hkeep (heq.trans hret) ?_
      have hmid : mid ⟨{ s with regs := s.regs.set64 .rsp (s.regs.get64 .rsp + 8) }, ra⟩ := by
        unfold step1 at hstep; rw [heq, hret] at hstep; exact hstep
      exact IntProfile.eventually_stutter (fun s => IntProfile.step_outside hra s) (hall _ hmid)
    · have hok := (instr_safeR (base := base) (G := indexed p = true) (r := t.regs.rsp.toBitVec)
        hadmi).resolve_left hi
      have hall : (IntProfile.tree i s ⟨p.toExecutable.addrOf j, p.toExecutable.addrOf (j + 1)⟩).All
          mid := by
        unfold step1 at hstep; rwa [heq] at hstep
      have hG : instrIndexed i = true → indexed p = true := fun hx => by
        have hjc := hcode j i hj
        have hcj : (code p)[j]? = some (.instr i) := by rw [← getElem?_code p hjc]; exact hj
        exact List.any_eq_true.mpr ⟨_, List.mem_of_getElem? hcj, hx⟩
      have henv : Env (tail p) base t.regs.rsp.toBitVec S K s :=
        ⟨⟨_, sep_of_owned_eq hsr hRc⟩, hrsp', ⟨R2, sep_mono (fun _ h => h)
          (fun m' (h : mr = m') => h ▸ hargs) hsr⟩, hSb, hKb⟩
      have hsafe := hok hC hG s ⟨p.toExecutable.addrOf j, p.toExecutable.addrOf (j + 1)⟩ henv
        mid hall
      have hsafe' := hsafe.ok_mono (ok' := ReadOKS base (dataSize (tail p)) (indexed p = true)
          t.dmem t.regs.rsp.toBitVec S K) (wok' := InRes t.regs.rsp.toBitVec S)
        (fun sp h => match h with
          | .inl (.inl h) => .inl (.inl h)
          | .inl (.inr ⟨hg, hm⟩) => .inl (.inr ⟨hg, fun a h1 h2 =>
              mem_of_owned_eq hsr hres _ (hm a h1 h2)⟩)
          | .inr h => .inr h)
        (fun _ h => h)
      rw [← heq] at hsafe'
      refine .step _ (fun m => mid m ∧ NextF (tail p) t.regs.rsp.toBitVec S i s _ m)
        ⟨j, i, hj, ⟨hadmi, hi⟩, rfl⟩ hne hrsp hkeep (hsafe'.mono fun _ _ => trivial)
        (IntProfile.all_of_leaves hstep (hsafe'.mono fun _ h => h.2).leaves) ?_
      rintro m ⟨hm, hm1, hm2, hm3⟩
      refine ih m hm ?_ (hm1.trans hrsp) (hkeep.trans hm2)
      have hjL : j < c'.length := by
        have := hcode j i hj
        rcases Nat.lt_or_ge j c'.length with h | h
        · exact h
        · obtain rfl : j = c'.length := by omega
          rw [getElem?_code p (by omega), hc'] at hj
          simp at hj
          exact absurd hj.symm hi
      rcases hm3 with hm3 | ⟨lb, hlb, hnone, hm3⟩
      · obtain ⟨j', i', hj', ha', heq'⟩ := next_instr hs (j + 1) (by omega)
        exact ⟨j', i', hj', ha', hm3.trans heq'⟩
      · have hlbp : lb ∈ p.usedLabels :=
          List.mem_flatMap.mpr ⟨_, List.mem_of_getElem? hj, hlb⟩
        obtain ⟨k, hk, hkL⟩ := code_label hs hlbp hnone
        obtain ⟨j', i', hj', ha', heq'⟩ := next_instr hs k hkL
        refine ⟨j', i', hj', ha', ?_⟩
        rw [hm3, Labels.label!_of_label? (Kraken.label?_eq_some_addrOf hk), heq']

/-- The facts of the call precondition that the first-return theorem uses: the memory is the
reservation and a frame `mr` holding the return cell, the constants and the stack arguments. -/
theorem call_parts {p : Program} [WellFormedLayout p] {d k : Nat} {R : Mem 64 → Prop}
    {ra : Int64} {sa : List UInt64} (hsa : sa.length = k) {t : MachineData}
    (ht : SysV.Call d (Consts p ⋆ (StackArgs sa t.regs.rsp.toBitVec ⋆ R)) ra t) :
    ∃ mr : Mem 64, (t.dmem =⋆ Reserve d t.regs.rsp.toBitVec ⋆ Eq mr) ∧
      (∃ R1, mr =⋆ RetCell ra t.regs.rsp.toBitVec ⋆ R1) ∧
      HasConsts (dataBytes p) (p.toExecutable.addrOf (dataIdx p)).toBitVec mr ∧
      (∃ R2, mr =⋆ Owned (8 * k) (t.regs.rsp.toBitVec + 8) ⋆ R2) := by
  have h := ht.2.2
  rw [sep_comm_l] at h
  obtain ⟨x, mr, hu, hd, hx, hmr⟩ := h
  refine ⟨mr, ⟨x, mr, hu, hd, hx, rfl⟩, ⟨_, hmr⟩, ?_, ?_⟩
  · rw [sep_comm_l] at hmr
    exact ⟨_, sep_mono (fun _ h => h.symm) (fun _ h => h) hmr⟩
  · have hmr' : (StackArgs sa t.regs.rsp.toBitVec ⋆
        (RetCell ra t.regs.rsp.toBitVec ⋆ (Consts p ⋆ R))) mr := by
      rw [sep_comm_l (StackArgs _ _)]
      rwa [sep_comm_l (Consts p)] at hmr
    refine ⟨_, sep_mono (fun m' h => ⟨stackBytes sa, by rw [stackBytes_length, hsa], h⟩) (fun _ h => h) hmr'⟩

/-- **The first-return theorem for `float-v1`.** Let `p` be admitted by the float profile with
stack budget `d` and `k` stack argument words, and implement `f` with them. For every well-formed
layout, frame `R`, return address `ra` outside the program's span `[S, S + size)` (code and
data, addresses modulo 2^64), `k` stack argument words `sa`, and entry state `t` meeting the
call precondition, every execution from the entry runs to its first `ret`: before it, every step
is taken at the address of an admitted non-`ret` instruction, issues no `nonmem` effect, reads
only the program's constants, the reservation `[rsp - d, rsp)`, the stack arguments
`[rsp + 8, rsp + 8 + 8k)` or, if the program reads through an indexed address, bytes of the
entry memory (`readSpan`; with `R = emp` that memory is exactly the call's footprint), writes
only inside the reservation, keeps `rsp` at its entry value and data memory at its entry value
outside the reservation (`Keep`); that `ret` reads exactly the return slot and transfers to `ra`
with `rsp + 8`; and the state right after it satisfies the postcondition of `ImplementsFloat`. -/
theorem firstReturn {α : Sort u} [SysVFnF α] {p : Program} {entry : Kraken.Label} {f : α}
    {d k : Nat} (hadm : admits p entry d k = true) (himpl : ImplementsFloat p entry f d k)
    [L : WellFormedLayout p] (R : Mem 64 → Prop) (ra : Int64)
    (hra : ¬ Kraken.Program.ContainsAddr p ra) (sa : List UInt64) (hsa : sa.length = k)
    (t : MachineData) (ht : SysV.Call d (Consts p ⋆ (StackArgs sa t.regs.rsp.toBitVec ⋆
      WithPre R (SysVFnF.Pre α (entryArgs t sa)))) ra t) :
    FirstReturnF p.toExecutable (readSpan p t.dmem t.regs.rsp.toBitVec d k)
      (InRes t.regs.rsp.toBitVec d) (Keep t.regs.rsp.toBitVec d t.dmem) ra t ht.1
      (AtInstr p (· = retI))
      (AtInstr p fun i => instr (tail p) d k i = true ∧ i ≠ retI)
      (fun st => SysV.Ret d (Consts p ⋆ (StackArgs sa t.regs.rsp.toBitVec ⋆ R)) ra t st.data ∧
        SysVFnF.Spec f (entryArgs t sa) st.data)
      ⟨t, L.start⟩ := by
  obtain ⟨hd, hk, hm, hspec⟩ := himpl
  have hev := hspec R ra sa hsa t ht
  rw [IntProfile.entry_pc (shape_of_admits hadm).head hm] at hev
  obtain ⟨mr, hres, ⟨R1, hcell⟩, hcon, ⟨R2, hargs⟩⟩ := call_parts hsa ht
  exact (firstReturn_of_eventually hadm hd hk ra hra t ht.1 mr hres R1 hcell hcon R2 hargs
    (fun _ h => h.1) hev).mono (fun _ => id) (fun _ => id) fun _ h => h.2

end AsmExternal.FloatProfile

namespace AsmExternal

/-- The first-return theorem, for a certified float routine. -/
theorem CertifiedFloat.firstReturn {α : Sort u} [SysVFnF α] {lit : Program} {entry : Kraken.Label}
    {f : α} {stack stackArgs : Nat} (c : CertifiedFloat lit entry f stack stackArgs)
    [L : WellFormedLayout lit] (R : Mem 64 → Prop) (ra : Int64)
    (hra : ¬ Kraken.Program.ContainsAddr lit ra) (sa : List UInt64) (hsa : sa.length = stackArgs)
    (t : MachineData)
    (ht : SysV.Call stack (Consts lit ⋆ (StackArgs sa t.regs.rsp.toBitVec ⋆
      WithPre R (SysVFnF.Pre α (entryArgs t sa)))) ra t) :
    FloatProfile.FirstReturnF lit.toExecutable
      (FloatProfile.readSpan lit t.dmem t.regs.rsp.toBitVec stack stackArgs)
      (FloatProfile.InRes t.regs.rsp.toBitVec stack)
      (FloatProfile.Keep t.regs.rsp.toBitVec stack t.dmem) ra t ht.1
      (IntProfile.AtInstr lit (· = IntProfile.retI))
      (IntProfile.AtInstr lit fun i =>
        FloatProfile.instr (FloatProfile.tail lit) stack stackArgs i = true ∧ i ≠ IntProfile.retI)
      (fun st => SysV.Ret stack (Consts lit ⋆ (StackArgs sa t.regs.rsp.toBitVec ⋆ R)) ra t st.data ∧
        SysVFnF.Spec f (entryArgs t sa) st.data)
      ⟨t, L.start⟩ :=
  FloatProfile.firstReturn c.subset c.implements R ra hra sa hsa t ht

end AsmExternal
