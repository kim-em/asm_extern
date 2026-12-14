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

`docs/floats.md` §6.3 and §8: the integer profile's first-return theorem
(`IntProfile.firstReturn`), restated over `SafeR`. Before its first `ret`, an admitted float
routine issues no write and no `nonmem` effect, and its only reads are those `readSpan` allows:
its own constants, and, if it reads through an indexed address, bytes of the entry memory (with
the empty frame, the call's footprint). `rsp` and data memory keep their entry values.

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

@[expose] public section

namespace AsmExternal.FloatProfile

open IntProfile (retI retD tree AtInstr slot ret_of_cell)

/-- The reads allowed before the first `ret`, for an entry memory `m`: spans of the program's
constants, and, if the program reads through an indexed address, bytes of `m`
(`docs/floats.md` §6.3). -/
def readSpan (p : Program) [Layout p] (m : Mem 64) : Std.Rco Kraken.AddressBound → Prop :=
  ReadOK (p.toExecutable.addrOf (dataIdx p)).toBitVec (dataBytes p).length (indexed p = true) m

/-- Where a successful step of an admitted instruction may end: `rsp` and data memory as in `s`,
and the PC at the next instruction or at a label the instruction names that is not a tail label. -/
def NextF [Labels] (t : Program) (i : Instr) (s : MachineData) (p : Std.Rco Int64)
    (st : MachineState) : Prop :=
  st.data.regs.rsp = s.regs.rsp ∧ st.data.dmem = s.dmem ∧
    (st.pc = p.upper ∨ ∃ l ∈ i.usedLabels, labelOffset t l = none ∧ st.pc = label! l)

/-- The three kinds of admitted general-purpose instruction. -/
theorem regularOp_cases {t : Program} {w : Width} {o : Operation w} (h : regularOp t o = true) :
    (∃ d a, o = .lea d a ∧ IntProfile.wr d = true) ∨
    (∃ d a, o = .mov d (.regOrMem (.mem a)) ∧ movLoad t w d a = true) ∨
    intRow t o = true := by
  unfold regularOp at h
  split at h
  · split at h
    · simp only [Bool.and_eq_true] at h
      exact .inl ⟨_, _, rfl, h.2⟩
    · exact .inr (.inr h)
  · exact .inr (.inl ⟨_, _, rfl, h⟩)
  · exact .inr (.inr h)

/-- **The dispatcher.** Every admitted instruction is `ret`, or, in a state whose memory holds
the constants, its closed tree, if all its successful outcomes satisfy `Q`, reads only what
`ReadOK` allows and ends in states satisfying `Q` and `NextF`. -/
theorem instr_safeR [Labels] {t : Program} {base : BitVec 64} {G : Prop} {i : Instr}
    (h : instr t i = true) :
    i = retI ∨ ∀ (_ : ConstsOK t base) (_ : instrIndexed i = true → G) (s : MachineData)
      (p : Std.Rco Int64), HasConsts (dataBytes t) base s.dmem →
      ∀ Q : MachineState → Prop, (tree i s p).All Q →
      SafeR (ReadOK base (dataSize t) G s.dmem) (fun st => Q st ∧ NextF t i s p st)
        (tree i s p) := by
  rcases i with ⟨aw, w, o⟩ | ⟨aw, w, o⟩
  · cases aw <;> simp only [instr] at h <;> try cases h
    rcases regularOp_cases h with ⟨d, a, rfl, hd⟩ | ⟨d, a, rfl, hm⟩ | hi
    · exact .inr fun hC hG s p hs Q hall =>
        ((stepOKA_lea hd).safe_tree hC hG s p hs Q hall).mono
          fun _ h => ⟨h.1, h.2.1, h.2.2.1, .inl h.2.2.2⟩
    · exact .inr fun hC hG s p hs Q hall =>
        ((stepOKA_movLoad hm).safe_tree hC hG s p hs Q hall).mono
          fun _ h => ⟨h.1, h.2.1, h.2.2.1, .inl h.2.2.2⟩
    · simp only [intRow, Bool.and_eq_true] at hi
      rcases IntProfile.instr_stepOK hi.1 with hr | hok
      · exact .inl hr
      · refine .inr fun _ _ s p _ Q hall =>
          ((IntProfile.Safe.safeR (hok.safe_tree s p)).and_all hall).mono ?_
        rintro st ⟨⟨h1, h2, h3 | ⟨l, hl, h3⟩⟩, hq⟩
        · exact ⟨hq, h1, h2, .inl h3⟩
        · exact ⟨hq, h1, h2, .inr ⟨l, hl, by simpa using List.all_eq_true.mp hi.2 l hl, h3⟩⟩
  · cases aw <;> cases w <;> simp only [instr] at h <;> try cases h
    exact .inr fun hC hG s p hs Q hall =>
      ((sseOp_stepOKA h).safe_tree hC hG s p hs Q hall).mono
        fun _ h => ⟨h.1, h.2.1, h.2.2.1, .inl h.2.2.2⟩

/-- From any directive of the code, a run of labels leads to an admitted instruction at the
same address. -/
theorem next_instr {p : Program} [l : WellFormedLayout p] {entry : Kraken.Label}
    (hs : Shape p entry) :
    ∀ k : Nat, k < (code p).length → ∃ (j : Nat) (i : Instr), p[j]? = some (.instr i) ∧
      instr (tail p) i = true ∧ p.toExecutable.addrOf k = p.toExecutable.addrOf j := by
  obtain ⟨c', hc'⟩ := hs.last
  have hlen : (code p).length = c'.length + 1 := by rw [hc']; simp
  have hL : p[c'.length]? = some retD := by
    rw [getElem?_code p (by omega), hc']; simp
  have hdir : ∀ k, (hk : k < (code p).length) → codeDirective (tail p) (code p)[k] = true :=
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
`SafeR ok` (reads in `ok` spans only) instead of issuing no data request. -/
inductive FirstReturnF (e : Executable) (ok : Std.Rco Kraken.AddressBound → Prop) (ra : Int64)
    (t : MachineData) (h : t.regs.rsp.toBitVec.toNat % 16 = 8)
    (atRet atStep : MachineState → Prop) (Q : MachineState → Prop) : MachineState → Prop
  | ret (st : MachineState) (span : Std.Rco Int64) : atRet st →
      st.pc ≠ ra → st.data.regs.rsp = t.regs.rsp → st.data.dmem = t.dmem →
      Executable.step e st .done =
        .require_exec_access span (fun _ =>
          .require_read_access (slot t.regs.rsp.toBitVec h) (fun _ =>
            .done ⟨{ st.data with regs := st.data.regs.set64 .rsp (st.data.regs.get64 .rsp + 8) },
              ra⟩)) →
      Q ⟨{ st.data with regs := st.data.regs.set64 .rsp (st.data.regs.get64 .rsp + 8) }, ra⟩ →
      FirstReturnF e ok ra t h atRet atStep Q st
  | step (st : MachineState) (mid : MachineState → Prop) : atStep st →
      st.pc ≠ ra → st.data.regs.rsp = t.regs.rsp → st.data.dmem = t.dmem →
      SafeR ok (fun _ => True) (Executable.step e st .done) →
      step1 e st mid → (∀ m, mid m → FirstReturnF e ok ra t h atRet atStep Q m) →
      FirstReturnF e ok ra t h atRet atStep Q st

theorem FirstReturnF.mono {e : Executable} {ok : Std.Rco Kraken.AddressBound → Prop} {ra : Int64}
    {t : MachineData} {h : t.regs.rsp.toBitVec.toNat % 16 = 8}
    {atRet atStep atRet' atStep' Q Q' : MachineState → Prop}
    (hR : ∀ st, atRet st → atRet' st) (hS : ∀ st, atStep st → atStep' st)
    (hQ : ∀ st, Q st → Q' st) {st : MachineState}
    (hf : FirstReturnF e ok ra t h atRet atStep Q st) :
    FirstReturnF e ok ra t h atRet' atStep' Q' st := by
  induction hf with
  | ret st span h0 h1 h2 h3 h4 h5 => exact .ret st span (hR _ h0) h1 h2 h3 h4 (hQ _ h5)
  | step st mid h0 h1 h2 h3 h4 h5 _ ih => exact .step st mid (hS _ h0) h1 h2 h3 h4 h5 ih

/-- `FirstReturnF` refines the `Eventually` of `CallSpec`. -/
theorem FirstReturnF.eventually {e : Executable} {ok : Std.Rco Kraken.AddressBound → Prop}
    {ra : Int64} {t : MachineData} {h : t.regs.rsp.toBitVec.toNat % 16 = 8}
    {atRet atStep Q : MachineState → Prop} {st : MachineState}
    (hf : FirstReturnF e ok ra t h atRet atStep Q st) : Eventually (step1 e) Q st := by
  induction hf with
  | ret st span _ _ _ _ hstep hq =>
    refine .step _ (fun m => m = _) ?_ fun m hm => hm ▸ .done _ hq
    unfold step1; rw [hstep]; rfl
  | step st mid _ _ _ _ _ hstep _ ih => exact .step _ mid hstep ih

/-- **The first-return theorem**, for any postcondition that forces `pc = ra`: an admitted float
program, entered at its start in a state whose data memory holds the return cell at an
entry-aligned `rsp` and the program's constants, that eventually reaches `Q` on every path, with
the return address outside the program, runs to its first `ret`, reading before it only what
`readSpan p t.dmem` allows, and the state right after that `ret` satisfies `Q`. -/
theorem firstReturn_of_eventually {p : Program} {entry : Kraken.Label}
    (hadm : admits p entry = true) [L : WellFormedLayout p] (R : Mem 64 → Prop) (ra : Int64)
    (hra : ¬ Kraken.Program.ContainsAddr p ra) (t : MachineData)
    (halign : t.regs.rsp.toBitVec.toNat % 16 = 8)
    (hmem : t.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆ R)
    (hcon : HasConsts (dataBytes p) (p.toExecutable.addrOf (dataIdx p)).toBitVec t.dmem)
    {Q : MachineState → Prop} (hQ : ∀ st, Q st → st.pc = ra)
    (hev : Eventually (step1 p.toExecutable) Q ⟨t, L.start⟩) :
    FirstReturnF p.toExecutable (readSpan p t.dmem) ra t halign (AtInstr p (· = retI))
      (AtInstr p fun i => instr (tail p) i = true ∧ i ≠ retI) Q ⟨t, L.start⟩ := by
  have hs := shape_of_admits hadm
  have hC := constsOK hs
  have hdb := dataBytes_eq hs
  unfold readSpan
  rw [hdb] at hcon ⊢
  generalize (p.toExecutable.addrOf (dataIdx p)).toBitVec = base at hC hcon ⊢
  obtain ⟨c', hc'⟩ := hs.last
  have hclen : (code p).length = c'.length + 1 := by rw [hc']; simp
  have hcode : ∀ j, ∀ i, p[j]? = some (.instr i) → j < (code p).length := fun j i hj => by
    refine Nat.lt_of_not_le fun hge => ?_
    have := getElem?_tail p (j - (code p).length)
    rw [show (code p).length + (j - (code p).length) = j by omega, hj] at this
    have := isTail_of_mem_tail (List.mem_of_getElem? this.symm)
    simp [isTail] at this
  suffices H : ∀ st, Eventually (step1 p.toExecutable) Q st →
      (∃ (j : Nat) (i : Instr), p[j]? = some (.instr i) ∧ instr (tail p) i = true ∧
        st.pc = p.toExecutable.addrOf j) →
      st.data.regs.rsp = t.regs.rsp → st.data.dmem = t.dmem →
      FirstReturnF p.toExecutable (ReadOK base (dataSize (tail p)) (indexed p = true) t.dmem) ra
        t halign
        (AtInstr p (· = retI)) (AtInstr p fun i => instr (tail p) i = true ∧ i ≠ retI) Q st by
    obtain ⟨j, i, hj, hadmi, heq⟩ := next_instr hs 0 (by omega)
    exact H _ hev ⟨j, i, hj, hadmi, by rw [← heq, Kraken.Executable.addrOf_zero]; rfl⟩ rfl rfl
  intro st hev
  induction hev with
  | done st hq =>
    rintro ⟨j, i, hj, -, hpc⟩ - -
    have := IntProfile.containsAddr_instr hj
    rw [← hpc, hQ st hq] at this
    exact absurd this hra
  | step st mid hstep hall ih =>
    rintro ⟨j, i, hj, hadmi, hpc⟩ hrsp hmem'
    obtain ⟨s, pc⟩ := st
    dsimp only at hpc hrsp hmem'
    subst hpc
    have hne : p.toExecutable.addrOf j ≠ ra := fun h =>
      hra (h ▸ IntProfile.containsAddr_instr hj)
    have heq := IntProfile.step_eq_tree hj s
    letI : Labels := p.toExecutable.labels
    by_cases hi : i = retI
    · subst hi
      have halign' : s.regs.rsp.toBitVec.toNat % 16 = 8 := hrsp ▸ halign
      have hcell : s.dmem =⋆ RetCell ra s.regs.rsp.toBitVec ⋆ R := hrsp ▸ hmem' ▸ hmem
      have hret := ret_of_cell R ra s halign' hcell
        ⟨p.toExecutable.addrOf j, p.toExecutable.addrOf (j + 1)⟩
      rw [IntProfile.slot_congr (congrArg UInt64.toBitVec hrsp) halign' halign] at hret
      refine .ret _ _ ⟨j, _, hj, rfl, rfl⟩ hne hrsp hmem' (heq.trans hret) ?_
      have hmid : mid ⟨{ s with regs := s.regs.set64 .rsp (s.regs.get64 .rsp + 8) }, ra⟩ := by
        unfold step1 at hstep; rw [heq, hret] at hstep; exact hstep
      exact IntProfile.eventually_stutter (fun s => IntProfile.step_outside hra s) (hall _ hmid)
    · have hok := (instr_safeR (base := base) (G := indexed p = true) hadmi).resolve_left hi
      have hall : (IntProfile.tree i s ⟨p.toExecutable.addrOf j, p.toExecutable.addrOf (j + 1)⟩).All
          mid := by
        unfold step1 at hstep; rwa [heq] at hstep
      have hG : instrIndexed i = true → indexed p = true := fun hx => by
        have hjc := hcode j i hj
        have hcj : (code p)[j]? = some (.instr i) := by rw [← getElem?_code p hjc]; exact hj
        exact List.any_eq_true.mpr ⟨_, List.mem_of_getElem? hcj, hx⟩
      have hsafe := hok hC hG s ⟨p.toExecutable.addrOf j, p.toExecutable.addrOf (j + 1)⟩
        (hmem' ▸ hcon) mid hall
      rw [hmem', ← heq] at hsafe
      refine .step _ (fun m => mid m ∧ NextF (tail p) i s _ m) ⟨j, i, hj, ⟨hadmi, hi⟩, rfl⟩ hne
        hrsp hmem' (hsafe.mono fun _ _ => trivial)
        (IntProfile.all_of_leaves hstep (hsafe.mono fun _ h => h.2).leaves) ?_
      rintro m ⟨hm, hm1, hm2, hm3⟩
      refine ih m hm ?_ (hm1.trans hrsp) (hm2.trans hmem')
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

/-- The call precondition puts the constants in data memory. -/
theorem hasConsts_of_call {p : Program} [WellFormedLayout p] {d : Nat} {R : Mem 64 → Prop}
    {ra : Int64} {t : MachineData} (ht : SysV.Call d (Consts p ⋆ R) ra t) :
    HasConsts (dataBytes p) (p.toExecutable.addrOf (dataIdx p)).toBitVec t.dmem := by
  have h := ht.2.2
  rw [sep_comm_l (Reserve d _) (Consts p) R, sep_comm_l (RetCell ra _) (Consts p)] at h
  exact ⟨_, sep_mono (fun _ h => h.symm) (fun _ h => h) h⟩

/-- **The first-return theorem for `float-v1`.** Let `p` be admitted by the float profile and
implement `f` with stack budget `d`. For every well-formed layout, frame `R`, return address `ra`
outside the program's span `[S, S + size)` (code and data, addresses modulo 2^64), and entry
state `t` meeting `SysV.Call d (Consts p ⋆ R) ra`, every execution from the entry runs to its
first `ret`: before it, every step is taken at the address of an admitted non-`ret` instruction,
issues no write and no `nonmem` effect, reads only the program's constants or, if the program
reads through an indexed address, bytes of the entry memory (`readSpan p t.dmem`; with `R = emp`
that memory is exactly the call's footprint, the reservation, the return slot and the constants),
and keeps `rsp` and data memory at their entry values; that `ret` reads exactly the return slot and
transfers to `ra` with `rsp + 8`; and the state right after it satisfies the postcondition of
`ImplementsFloat`. -/
theorem firstReturn {α : Type} [SysVFnF α] {p : Program} {entry : Kraken.Label} {f : α} {d : Nat}
    (hadm : admits p entry = true) (himpl : ImplementsFloat p entry f d) [L : WellFormedLayout p]
    (R : Mem 64 → Prop) (ra : Int64) (hra : ¬ Kraken.Program.ContainsAddr p ra)
    (t : MachineData) (ht : SysV.Call d (Consts p ⋆ R) ra t) :
    FirstReturnF p.toExecutable (readSpan p t.dmem) ra t ht.1 (AtInstr p (· = retI))
      (AtInstr p fun i => instr (tail p) i = true ∧ i ≠ retI)
      (fun st => SysV.Ret d (Consts p ⋆ R) ra t st.data ∧ SysVFnF.Spec f (entryArgs t) st.data)
      ⟨t, L.start⟩ := by
  obtain ⟨-, hm, hspec⟩ := himpl
  have hev := hspec R ra t ht
  rw [IntProfile.entry_pc (shape_of_admits hadm).head hm] at hev
  exact (firstReturn_of_eventually hadm _ ra hra t ht.1 ht.2.2 (hasConsts_of_call ht)
    (fun _ h => h.1) hev).mono (fun _ => id) (fun _ => id) fun _ h => h.2

end AsmExternal.FloatProfile

namespace AsmExternal

/-- The first-return theorem, for a certified float routine. -/
theorem CertifiedFloat.firstReturn {α : Type} [SysVFnF α] {lit : Program} {entry : Kraken.Label}
    {f : α} {stack : Nat} (c : CertifiedFloat lit entry f stack) [L : WellFormedLayout lit]
    (R : Mem 64 → Prop) (ra : Int64) (hra : ¬ Kraken.Program.ContainsAddr lit ra)
    (t : MachineData) (ht : SysV.Call stack (Consts lit ⋆ R) ra t) :
    FloatProfile.FirstReturnF lit.toExecutable (FloatProfile.readSpan lit t.dmem) ra t ht.1
      (IntProfile.AtInstr lit (· = IntProfile.retI))
      (IntProfile.AtInstr lit fun i => FloatProfile.instr (FloatProfile.tail lit) i = true ∧
        i ≠ IntProfile.retI)
      (fun st => SysV.Ret stack (Consts lit ⋆ R) ra t st.data ∧
        SysVFnF.Spec f (entryArgs t) st.data)
      ⟨t, L.start⟩ :=
  FloatProfile.firstReturn c.subset c.implements R ra hra t ht

end AsmExternal
