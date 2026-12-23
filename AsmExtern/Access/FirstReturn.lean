/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExtern.Access.Shape
import all Kraken.Separation

/-!
# The first-return theorem for the profile

Every routine that satisfies `Implements`, run from a state meeting `SysV.Call` with a return
address outside the routine, reaches its first `ret` and ends there in the postcondition of
`Implements` (`Profile.firstReturn`). Termination comes from `Implements`: an admitted
`f: jmp f; ret` loops forever, and satisfies no `Implements`. Before its first `ret`, an admitted
routine issues no `nonmem` effect, and every step is taken at an admitted instruction, in its frame
(`frameAt`): `rsp` is the entry `rsp` minus the frame's depth (`AtFrame`). Its only reads are
those `readSpan` allows: its own constants, and, if it reads through an indexed address, bytes of
the entry memory (for a frame that is a memory `O`, inside the call's footprint,
`firstReturn_footprint`), its stack reservation at or above the frame's load floor, and its stack
arguments; its only writes are inside the reservation, at or above the red zone of the current
`rsp` (`writeSpan`); data memory keeps its entry value outside the reservation (`Keep`); and
consecutive steps' frames first descend and then ascend (`Advance`, `FrameStep`). The `ret` is at
the entry `rsp`.

The dispatcher (`instr_safeR`) sends each admitted instruction to `ret`, to a row that moves `rsp`
(`StepOKM`, `AsmExtern.Access.Moves`), to an integer row (`Profile.StepOK`, whose trees issue no
data request at all, `Safe.safeR`), or to a row that reads data or takes the address of data
(`StepOKA`, `AsmExtern.Access.ReadRows`), or stores to the stack (`StepOKW`). The latter take the
step's `Effects.All` premise, which is what bounds an indexed read. Successors are the next
instruction, in the frame `after` gives, or, for an integer row only, a label it names, which
`admits` requires not to be a tail label, so it is a label of the code (`code_label`) and leads to
an instruction, in the same frame. A `StepOKA` row never jumps: the label of a constant operand or
of a `lea` is not a successor, and a `jmp` never falls through (`jmp_interp`).

The dispatcher also covers routines admitted with `stores` (`instrOk … W`, for an in-place
routine): the store row (`heapStoreI`, `Profile.heapStore`) issues one write request and no read,
falls through in the same frame, and is the one step whose write the profile does not bound: it
may land outside the reservation, or inside it at any depth (`safeA_heapStore`; `NextF` and the
write rule of `instr_safeR` admit it only if `W`). Where it may write is for the routine's checked
spans to say, not the profile. `FirstReturnF` may also stop
early, at a state satisfying `Z` (the fallback stub of an in-place routine); `firstReturn` and
its callers take `Z := False`.
-/

open Kraken (Labels label! WellFormedLayout Layout)
open Kraken.X64
open Kraken.X64.Stack
open Std.ExtHashMap

universe u

@[expose] public section

namespace AsmExtern.Profile

/-! ### Frames of the program -/

/-- The frame of directive `j` of `p`, with stack budget `S`: the frame the frame check
(`codeOk`) checks it in. -/
def frameAt (p : Program) (S j : Nat) : Frame :=
  frameIn S (labelFrames p S) (code p) (some {}) j

/-- The instruction at address `pc` of `p` is checked in frame `f`. -/
def PcFrame (p : Program) [Layout p] (S : Nat) (pc : Int64) (f : Frame) : Prop :=
  ∃ (j : Nat) (i : Instr), p[j]? = some (.instr i) ∧ pc = p.toExecutable.addrOf j ∧
    frameAt p S j = f

/-- The PC is the address of an instruction `i` of `p` whose frame `f` satisfies `P i f`, and `rsp`
is the entry `rsp` `r` minus the frame's depth. -/
def AtFrame (p : Program) [Layout p] (S : Nat) (r : BitVec 64) (P : Instr → Frame → Prop)
    (st : MachineState) : Prop :=
  ∃ (j : Nat) (i : Instr), p[j]? = some (.instr i) ∧ P i (frameAt p S j) ∧
    st.pc = p.toExecutable.addrOf j ∧ st.data.regs.rsp.toBitVec = r - .ofNat 64 (frameAt p S j).depth

/-- The order of the frames of two consecutive steps: once `rsp` has moved up it stays up; while
it is up the depth does not grow, and while it is down the depth does not shrink. -/
def FrameStep (f g : Frame) : Prop :=
  (f.up = true → g.up = true) ∧ (g.up = true → g.depth ≤ f.depth) ∧
    (g.up = false → f.depth ≤ g.depth)

/-- Steps at `pc` and then at `pc'` have frames in the order `FrameStep`. -/
def Advance (p : Program) [Layout p] (S : Nat) (pc pc' : Int64) : Prop :=
  ∀ f g, PcFrame p S pc f → PcFrame p S pc' g → FrameStep f g

/-- The reads allowed before the first `ret` at `pc`, for an entry memory `m`, entry `rsp` `r`,
stack budget `S` and `K` stack argument words: spans of the program's constants; if the program
reads through an indexed address, bytes of `m`; and, in the frame of the instruction at `pc`, the
reservation above the load floor and the stack arguments. -/
def readSpan (p : Program) [Layout p] (m : Mem 64) (r : BitVec 64) (S K : Nat) (pc : Int64)
    (sp : Std.Rco Kraken.AddressBound) : Prop :=
  ∃ f, PcFrame p S pc f ∧
    ReadOKS (p.toExecutable.addrOf (dataIdx p)).toBitVec (dataBytes p).length (indexed p = true) m
      r S K f sp

/-- The writes allowed at `pc`: the reservation at or above the red zone of the current `rsp`, in
the frame of the instruction at `pc`. -/
def writeSpan (p : Program) [Layout p] (r : BitVec 64) (S : Nat) (pc : Int64)
    (sp : Std.Rco Kraken.AddressBound) : Prop :=
  ∃ f, PcFrame p S pc f ∧ InResAbove r S (writeLo f) sp

/-- A step at a `ret` of `p`, checked (`instrOk`) in its frame, with stores to indexed addresses
if `W`. -/
abbrev AtRet (p : Program) [Layout p] (C : Caps) (S K : Nat) (r : BitVec 64)
    (W : Bool := false) :
    MachineState → Prop :=
  AtFrame p S r fun i f => instrOk (tail p) C S K W (labelFrames p S) f i = true ∧ i = retI

/-- A step at an instruction of `p` other than `ret`, checked in its frame, with stores to indexed
addresses if `W`. -/
abbrev AtStep (p : Program) [Layout p] (C : Caps) (S K : Nat) (r : BitVec 64)
    (W : Bool := false) :
    MachineState → Prop :=
  AtFrame p S r fun i f => instrOk (tail p) C S K W (labelFrames p S) f i = true ∧ i ≠ retI

theorem instr_of_instrOk {t : Program} {C : Caps} {S K : Nat} {W : Bool}
    {L : List (Kraken.Label × Frame)} {f : Frame} {i : Instr}
    (h : instrOk t C S K W L f i = true) : instr t C S K W f i = true := by
  simp only [instrOk, Bool.and_eq_true] at h; exact h.1.1.2

/-- Two instructions at the same address are the same directive. -/
theorem instr_index_inj {p : Program} [l : WellFormedLayout p] {j k : Nat} {i i' : Instr}
    (hj : p[j]? = some (.instr i)) (hk : p[k]? = some (.instr i'))
    (h : p.toExecutable.addrOf j = p.toExecutable.addrOf k) : j = k := by
  have hs := Kraken.Program.sizeBefore_eq_of_addrOf_eq p h
  have key : ∀ {a b : Nat} {ia : Instr}, p[a]? = some (.instr ia) → a < b →
      p.toExecutable.sizeBefore a < p.toExecutable.sizeBefore b := fun {a b ia} ha hab => by
    have h1 := p.toExecutable.sizeBefore_succ (program_getElem? a ha)
    have h2 := p.toExecutable.sizeBefore_mono (show a + 1 ≤ b by lia)
    have := size_instr_pos ha
    simp only at h1
    lia
  rcases Nat.lt_trichotomy j k with hlt | rfl | hlt
  · exact absurd hs (Nat.ne_of_lt (key hj hlt))
  · rfl
  · exact absurd hs.symm (Nat.ne_of_lt (key hk hlt))

theorem PcFrame.unique {p : Program} [WellFormedLayout p] {S : Nat} {pc : Int64} {f g : Frame}
    (hf : PcFrame p S pc f) (hg : PcFrame p S pc g) : f = g := by
  obtain ⟨j, i, hj, rfl, rfl⟩ := hf
  obtain ⟨k, i', hk, he, rfl⟩ := hg
  rw [instr_index_inj hj hk he]

theorem frameStep_refl (f : Frame) : FrameStep f f :=
  ⟨id, fun _ => Nat.le_refl _, fun _ => Nat.le_refl _⟩

/-- The frame an instruction falls through into follows its own in the order `FrameStep`. -/
theorem frameStep_after {S : Nat} {f g : Frame} {i : Instr} (h : after S f i = some g) :
    FrameStep f g := by
  unfold after at h
  split at h
  · unfold adjust at h
    split at h
    · split at h
      · rename_i hc
        cases h
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hc
        exact ⟨fun h => by simp_all, by simp, fun _ => by lia⟩
      · cases h
    · split at h
      · cases h
        exact ⟨fun _ => rfl, fun _ => by lia, by simp⟩
      · cases h
  · split at h
    · cases h
    · cases h; exact frameStep_refl _

/-- The store row (`heapStore`): `mov` of a register or an immediate to an indexed address. -/
def heapStoreI : Instr → Bool
  | .regular .W64 w (.mov (.mem a) src) => heapStore w a src
  | _ => false

/-- Where a successful step of an admitted instruction `i` in frame `f` may end: data memory as
in `s` outside the reservation (`Keep`), unless `i` is a store to an indexed address (admitted
only if `W`), and either the next instruction, with `rsp` in the frame `after` gives, or a label
of the code that `i` names, whose frame is `f`, with `rsp` unchanged. -/
def NextF [Labels] (t : Program) (S : Nat) (W : Bool) (L : List (Kraken.Label × Frame))
    (f : Frame) (i : Instr) (r : BitVec 64) (s : MachineData) (p : Std.Rco Int64)
    (st : MachineState) : Prop :=
  (Keep r S s.dmem st.data.dmem ∨ (W = true ∧ heapStoreI i = true)) ∧
    ((∃ g, after S f i = some g ∧ st.pc = p.upper ∧
        st.data.regs.rsp.toBitVec = r - .ofNat 64 g.depth) ∨
      (∃ l ∈ i.usedLabels, labelOffset t l = none ∧ isGateFlag l = false ∧ labelFrame L l = f ∧
        st.pc = label! l ∧
        st.data.regs.rsp.toBitVec = r - .ofNat 64 f.depth))

/-- The seven kinds of admitted general-purpose instruction that do not move `rsp`; the store to
an indexed address only with `stores`. -/
theorem regularOp_cases {t : Program} {C : Caps} {S K : Nat} {W : Bool} {f : Frame} {w : Width}
    {o : Operation w} (h : regularOp t C S K W f o = true) :
    (∃ d a, o = .lea d a ∧ Profile.wr d = true) ∨
    (∃ d a, o = .mov d (.regOrMem (.mem a)) ∧ movLoad t S K f w d a = true) ∨
    (∃ a src, o = .mov (.mem a) src ∧ movStore S f w a src = true) ∨
    (W = true ∧ ∃ a src, o = .mov (.mem a) src ∧ heapStore w a src = true) ∨
    aluLoad t S K f o = true ∨
    capOp t C S K f o = true ∨
    gateOp C o = true ∨
    intRow t o = true := by
  unfold regularOp at h
  split at h
  · split at h
    · simp only [Bool.and_eq_true] at h
      exact .inl ⟨_, _, rfl, h.2⟩
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr h))))))
  · exact .inr (.inl ⟨_, _, rfl, h⟩)
  · simp only [Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨hW, h⟩
    · exact .inr (.inr (.inl ⟨_, _, rfl, h⟩))
    · exact .inr (.inr (.inr (.inl ⟨hW, _, _, rfl, h⟩)))
  · simp only [Bool.or_eq_true] at h
    rcases h with ((h | h) | h) | h
    · exact .inr (.inr (.inr (.inr (.inl h))))
    · exact .inr (.inr (.inr (.inr (.inr (.inl h)))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr h))))))

/-- The gate row is a `StepOKA` row, neither a `jmp` nor `ret`. -/
theorem stepOKA_gateOp [Labels] {t : Program} {base : BitVec 64} {G : Prop} {r : BitVec 64}
    {C : Caps} {S K : Nat} {f : Frame} {w : Width} {o : Operation w} (h : gateOp C o = true) :
    StepOKA t base G r S K f (.regular .W64 w o) ∧ isJmpI (.regular .W64 w o) = false ∧
      Instr.regular .W64 w o ≠ retI := by
  unfold gateOp at h
  split at h
  · rename_i l c
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨hw, hl⟩, -⟩, rfl⟩ := h
    have hw : w = .W8 := by cases w <;> first | rfl | exact absurd hw (by decide)
    subst hw
    exact ⟨stepOKA_gate hl, rfl, by simp [retI]⟩
  · cases h

/-- A row of the capability set is not a `jmp`. -/
theorem capOp_not_jmp {t : Program} {C : Caps} {S K : Nat} {f : Frame} {w : Width}
    {o : Operation w} (h : capOp t C S K f o = true) : isJmpI (.regular .W64 w o) = false := by
  cases o <;> cases w <;> first | rfl | simp [capOp] at h

/-- A row of the capability set is not `ret`. -/
theorem capOp_not_ret {t : Program} {C : Caps} {S K : Nat} {f : Frame} {w : Width}
    {o : Operation w} (h : capOp t C S K f o = true) : Instr.regular .W64 w o ≠ retI := by
  cases o <;> cases w <;> intro he <;> cases he <;> simp [capOp] at h

/-- An integer row with a memory source is not a `jmp`. -/
theorem aluLoad_not_jmp {t : Program} {S K : Nat} {f : Frame} {w : Width} {o : Operation w}
    (h : aluLoad t S K f o = true) : isJmpI (.regular .W64 w o) = false := by
  cases o <;> cases w <;> first | rfl | simp [aluLoad] at h

/-- An integer row with a memory source is not `ret`. -/
theorem aluLoad_not_ret {t : Program} {S K : Nat} {f : Frame} {w : Width} {o : Operation w}
    (h : aluLoad t S K f o = true) : Instr.regular .W64 w o ≠ retI := by
  cases o <;> cases w <;> intro he <;> cases he <;> simp [aluLoad] at h

/-- A `jmp` never falls through: its tree does not depend on `next`. -/
theorem jmp_interp [Labels] {i : Instr} (h : isJmpI i = true) (s : MachineData)
    (p : Std.Rco Int64) (next next' : MachineData → Effects) (jmp : Int64 → MachineData → Effects) :
    i.interp s p next jmp = i.interp s p next' jmp := by
  unfold isJmpI at h
  split at h
  · rfl
  · cases h

/-- The dispatcher for every instruction but the store row (`heapStoreI`). Every instruction that
passes the frame check in frame `f` is `ret`, or,
in a state meeting `Env` in frame `f`, its closed tree, if all its successful outcomes satisfy
`Q`, reads only what `ReadOKS` allows in frame `f`, writes only inside the reservation above the
red zone of the current `rsp`, and ends in states satisfying `Q` and `NextF`. -/
theorem instr_safeR_core [Labels] {t : Program} {base : BitVec 64} {G : Prop} {r : BitVec 64}
    {C : Caps} {S K : Nat} {W : Bool} {L : List (Kraken.Label × Frame)} {f : Frame} {i : Instr}
    (h : instrOk t C S K W L f i = true) (hh : ¬ (W = true ∧ heapStoreI i = true)) :
    i = retI ∨ ∀ (_ : ConstsOK t base) (_ : instrIndexed i = true → G) (s : MachineData)
      (p : Std.Rco Int64), Env t base r S K f s →
      ∀ Q : MachineState → Prop, (tree i s p).All Q →
      SafeA (ReadOKS base (dataSize t) G s.dmem r S K f) (InResAbove r S (writeLo f))
        (fun st => Q st ∧ NextF t S W L f i r s p st) (tree i s p) := by
  simp only [instrOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨-, hin⟩, -⟩, hjmp⟩ := h
  unfold instr at hin
  split at hin
  · rename_i c hc
    obtain ⟨g, hg⟩ := Option.isSome_iff_exists.mp hin
    have hafter : after S f i = some g := by simp [after, hc, hg]
    exact .inr fun _ _ s p hs Q hall =>
      ((stepOKM_of_rspDelta hc hg).safe_tree s p hs Q hall).mono
        fun st h => ⟨h.1, .inl h.2.2.1, .inl ⟨g, hafter, h.2.2.2, h.2.1⟩⟩
  · rename_i hnone
    -- Every row below falls through into the same frame, unless it is a `jmp`.
    have hafter : isJmpI i = false → i ≠ retI → after S f i = some f := fun hj hr => by
      have : isRetI i = false := by
        unfold isRetI; split
        · exact absurd rfl hr
        · rfl
      simp [after, hnone, hj, this]
    have ofA (hA : StepOKA t base G r S K f i) (hj : isJmpI i = false) (hr : i ≠ retI) :
        ∀ (_ : ConstsOK t base) (_ : instrIndexed i = true → G) (s : MachineData)
        (p : Std.Rco Int64), Env t base r S K f s →
        ∀ Q : MachineState → Prop, (tree i s p).All Q →
        SafeA (ReadOKS base (dataSize t) G s.dmem r S K f) (InResAbove r S (writeLo f))
          (fun st => Q st ∧ NextF t S W L f i r s p st) (tree i s p) :=
      fun hC hG s p hs Q hall => ((hA.safe_tree hC hG s p hs Q hall).safeA).mono
        fun st h => ⟨h.1, .inl (h.2.2.1 ▸ Keep.refl r S _),
          .inl ⟨f, hafter hj hr, h.2.2.2, by rw [h.2.1]; exact hs.rsp⟩⟩
    have ofW (hW : StepOKW r S K f i) (hj : isJmpI i = false) (hr : i ≠ retI) :
        ∀ (_ : ConstsOK t base) (_ : instrIndexed i = true → G) (s : MachineData)
        (p : Std.Rco Int64), Env t base r S K f s →
        ∀ Q : MachineState → Prop, (tree i s p).All Q →
        SafeA (ReadOKS base (dataSize t) G s.dmem r S K f) (InResAbove r S (writeLo f))
          (fun st => Q st ∧ NextF t S W L f i r s p st) (tree i s p) :=
      fun _ _ s p hs Q hall => (hW.safe_tree _ hs.hS s p hs.rsp hs.stack Q hall).mono
        fun st h => ⟨h.1, .inl h.2.2.1,
          .inl ⟨f, hafter hj hr, h.2.2.2, by rw [h.2.1]; exact hs.rsp⟩⟩
    split at hin
    · rename_i w o
      rcases regularOp_cases hin with
        ⟨d, a, rfl, hd⟩ | ⟨d, a, rfl, hm⟩ | ⟨a, src, rfl, hm⟩ | hh' | hm | hc | hg | hi
      · exact .inr (ofA (stepOKA_lea hd) (by cases w <;> rfl) (by cases w <;> simp [retI]))
      · exact .inr (ofA (stepOKA_movLoad hm) (by cases w <;> rfl) (by cases w <;> simp [retI]))
      · exact .inr (ofW (stepOKW_movStore hm) (by cases w <;> rfl) (by cases w <;> simp [retI]))
      · obtain ⟨hW, a, src, rfl, hm⟩ := hh'
        exact absurd ⟨hW, hm⟩ hh
      · exact .inr (ofA (stepOKA_aluLoad hm) (aluLoad_not_jmp hm) (aluLoad_not_ret hm))
      · exact .inr (ofA (stepOKA_capOp hc) (capOp_not_jmp hc) (capOp_not_ret hc))
      · obtain ⟨hA, hj, hr⟩ := stepOKA_gateOp (t := t) (base := base) (G := G) (r := r) (S := S)
          (K := K) (f := f) hg
        exact .inr (ofA hA hj hr)
      · simp only [intRow, Bool.and_eq_true] at hi
        by_cases hret : Instr.regular .W64 w o = retI
        · exact .inl hret
        rcases Profile.instr_stepOK hi.1 with hr | hok
        · exact .inl hr
        refine .inr fun _ _ s p hs Q hall => ?_
        have hjl : ∀ l ∈ (Instr.regular .W64 w o).usedLabels, labelOffset t l = none ∧
            isGateFlag l = false ∧ labelFrame L l = f := fun l hl => by
          have h1 := List.all_eq_true.mp hi.2 l hl
          have h2 := List.all_eq_true.mp hjmp l hl
          simp only [Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at h1
          simp only [h1.1, Option.isSome_none, Bool.false_or, beq_iff_eq] at h2
          exact ⟨h1.1, h1.2, h2⟩
        by_cases hj : isJmpI (.regular .W64 w o) = true
        · -- A `jmp` never calls `next`: its only successors are its labels.
          have heq : tree (.regular .W64 w o) s p =
              (Instr.regular .W64 w o).interp s p (fun _ => .unimplemented "")
                (fun a s' => .done ⟨s', a⟩) := jmp_interp hj s p _ _ _
          have hsafe := hok s p (fun _ => .unimplemented "") (fun a s' => .done ⟨s', a⟩)
            (fun st => st.data.regs.rsp = s.regs.rsp ∧ st.data.dmem = s.dmem ∧
              ∃ l ∈ (Instr.regular .W64 w o).usedLabels, st.pc = label! l)
            (fun _ _ _ => trivial) (fun l hl _ h1 h2 => ⟨h1, h2, l, hl, rfl⟩)
          rw [← heq] at hsafe
          refine ((Profile.Safe.safeR hsafe).safeA.and_all hall).mono ?_
          rintro st ⟨⟨h1, h2, l, hl, h3⟩, hq⟩
          exact ⟨hq, .inl (h2 ▸ Keep.refl r S _),
            .inr ⟨l, hl, (hjl l hl).1, (hjl l hl).2.1, (hjl l hl).2.2, h3,
              by rw [h1]; exact hs.rsp⟩⟩
        · refine ((Profile.Safe.safeR (hok.safe_tree s p)).safeA.and_all hall).mono ?_
          rintro st ⟨⟨h1, h2, h3 | ⟨l, hl, h3⟩⟩, hq⟩
          · exact ⟨hq, .inl (h2 ▸ Keep.refl r S _),
              .inl ⟨f, hafter (by simpa using hj) hret, h3, by rw [h1]; exact hs.rsp⟩⟩
          · exact ⟨hq, .inl (h2 ▸ Keep.refl r S _),
              .inr ⟨l, hl, (hjl l hl).1, (hjl l hl).2.1, (hjl l hl).2.2, h3,
              by rw [h1]; exact hs.rsp⟩⟩
    · rename_i o
      rcases sseOp_stepOKA (base := base) (G := G) (r := r) hin with hA | hW
      · exact .inr (ofA hA rfl (by simp [retI]))
      · exact .inr (ofW hW rfl (by simp [retI]))
    · cases hin

theorem after_heapStore {S : Nat} {f : Frame} {i : Instr} (h : heapStoreI i = true) :
    after S f i = some f := by
  unfold heapStoreI at h
  split at h
  · rename_i w a src
    cases w <;> rfl
  · cases h

theorem safeA_heapStore [Labels] {w : Width} {a : AddrExpr} {src : Operand w}
    (h : heapStore w a src = true) (s : MachineData) (p : Std.Rco Int64)
    {ok wok : Std.Rco Kraken.AddressBound → Prop} (hw : ∀ sp, wok sp) {Q : MachineState → Prop}
    (hall : (tree (.regular .W64 w (.mov (.mem a) src)) s p).All Q) :
    SafeA ok wok (fun st => Q st ∧ st.pc = p.upper ∧ st.data.regs = s.regs)
      (tree (.regular .W64 w (.mov (.mem a) src)) s p) := by
  have hsrc : ∀ (ret : w.type → MachineData → Effects),
      @Operand.interp w _ ⟨.W64⟩ src s p ret = ret (match src with
        | .regOrMem (.reg r) => s.regs.get r
        | .imm c => (c.interp! p).toBitVec.truncate _
        | .regOrMem (.mem _) => 0) s := by
    intro ret
    match src, h with
    | .regOrMem (.reg r), _ => rfl
    | .imm c, _ => rfl
    | .regOrMem (.mem _), h => simp [heapStore] at h
  simp only [tree, Instr.interp, Operation.interp] at hall ⊢
  rw [hsrc] at hall ⊢
  simp only [MachineData.set, MachineData.store, safeA_exec, Kraken.Effects.All,
    Kraken.Effects.All_require_write_access] at hall ⊢
  unfold Kraken.require_access
  dsimp only
  split
  all_goals
    simp only [safeA_write, hw, true_and]
    split
    · rename_i heq
      rw [heq] at hall
      exact ⟨hall, rfl, rfl⟩
    · rename_i heq
      rw [heq] at hall
      exact hall.elim

/-- **The dispatcher.** Every instruction that passes the frame check in frame `f`, with stores to
indexed addresses if `W`, is `ret`, or, in a state meeting `Env` in frame `f`, its closed tree, if
all its successful outcomes satisfy `Q`, reads only what `ReadOKS` allows in frame `f`, writes only
inside the reservation above the red zone of the current `rsp` unless it is a store to an indexed
address (`heapStoreI`, admitted only if `W`), whose write is not bounded at all, and ends in
states satisfying `Q` and `NextF`. -/
theorem instr_safeR [Labels] {t : Program} {base : BitVec 64} {G : Prop} {r : BitVec 64}
    {C : Caps} {S K : Nat} {W : Bool} {L : List (Kraken.Label × Frame)} {f : Frame} {i : Instr}
    (h : instrOk t C S K W L f i = true) :
    i = retI ∨ ∀ (_ : ConstsOK t base) (_ : instrIndexed i = true → G) (s : MachineData)
      (p : Std.Rco Int64), Env t base r S K f s →
      ∀ Q : MachineState → Prop, (tree i s p).All Q →
      SafeA (ReadOKS base (dataSize t) G s.dmem r S K f)
        (fun sp => InResAbove r S (writeLo f) sp ∨ (W = true ∧ heapStoreI i = true))
        (fun st => Q st ∧ NextF t S W L f i r s p st) (tree i s p) := by
  by_cases hh : W = true ∧ heapStoreI i = true
  · refine .inr fun _ _ s p hs Q hall => ?_
    have hfa := after_heapStore (S := S) (f := f) hh.2
    obtain ⟨hW, hi⟩ := hh
    unfold heapStoreI at hi
    split at hi
    · rename_i w a src
      refine (safeA_heapStore hi s p (fun _ => .inr ⟨hW, hi⟩) hall).mono ?_
      rintro st ⟨hq, hpc, hregs⟩
      exact ⟨hq, .inr ⟨hW, hi⟩, .inl ⟨f, hfa, hpc, by rw [hregs]; exact hs.rsp⟩⟩
    · cases hi
  · exact (instr_safeR_core (base := base) (G := G) (r := r) h hh).imp_right
      fun H hC hG s p hs Q hall => (H hC hG s p hs Q hall).ok_mono (fun _ h => h) fun _ h => .inl h

/-- From any directive of the code, a run of labels leads to an instruction at the same
address, checked in the same frame. -/
theorem next_instr {p : Program} [l : WellFormedLayout p] {entry : Kraken.Label} {C : Caps}
    {S K : Nat} {W : Bool} (hs : Shape p entry C S K W) :
    ∀ k : Nat, k < (code p).length → ∃ (j : Nat) (i : Instr), p[j]? = some (.instr i) ∧
      j < (code p).length ∧ instrOk (tail p) C S K W (labelFrames p S) (frameAt p S j) i = true ∧
      p.toExecutable.addrOf k = p.toExecutable.addrOf j ∧ frameAt p S j = frameAt p S k := by
  obtain ⟨c', hc'⟩ := hs.last
  have hlen : (code p).length = c'.length + 1 := by rw [hc']; simp
  have hL : p[c'.length]? = some retD := by
    rw [getElem?_code p (by lia), hc']; simp
  intro k hk
  obtain ⟨n, hn⟩ : ∃ n, c'.length - k = n := ⟨_, rfl⟩
  induction n generalizing k with
  | zero =>
    obtain rfl : k = c'.length := by lia
    refine ⟨_, retI, hL, hk, ?_, rfl, rfl⟩
    have := instrOk_frameIn hs.code_ok (j := c'.length) (i := retI)
      (by rw [← getElem?_code p hk]; exact hL)
    exact this
  | succ n ih =>
    have hpk : p[k]? = (code p)[k]? := getElem?_code p hk
    rcases isLabelOrInstr_of_codeOk hs.code_ok _ (List.getElem_mem hk) with ⟨lb, hlb⟩ | ⟨i, hi⟩
    · have hck : (code p)[k]? = some (.label lb) := by rw [List.getElem?_eq_getElem hk, hlb]
      obtain ⟨j, i, hj, hjl, hadm, heq, hfr⟩ := ih (k + 1) (by lia) (by lia)
      refine ⟨j, i, hj, hjl, hadm, ?_, ?_⟩
      · rw [← heq]
        exact Profile.addrOf_eq_of_labels (Nat.le_succ k) fun m h1 h2 => by
          obtain rfl : m = k := by lia
          exact ⟨lb, hpk.trans hck⟩
      · rw [hfr]
        exact frameIn_succ_label hs.code_ok hck (by lia)
    · have hck : (code p)[k]? = some (.instr i) := by rw [List.getElem?_eq_getElem hk, hi]
      exact ⟨k, i, hpk.trans hck, hk, instrOk_frameIn hs.code_ok hck, rfl, rfl⟩

/-- `Profile.FirstReturn`, with the steps before the first `ret` required to be
`SafeA (ok pc) (wok pc)` (reads in `ok pc` spans and writes in `wok pc` spans, for the step's PC)
instead of issuing no data request, consecutive steps' PCs related by `adv`, and data memory
required to satisfy `M` instead of being the entry memory. The `ret` is at the entry `rsp`. The run
may also stop early at a state satisfying `Z` (for the callers of `firstReturn`, `Z` is `False`;
for an in-place routine, the stop is the fallback stub). The steps are those of `e` with the
external labels `ext` bound: none for `firstReturn`, and for an in-place routine the fallback
symbol and the gate's flag. -/
inductive FirstReturnF (ext : List (Kraken.Label × Int64)) (e : Executable)
    (ok wok : Int64 → Std.Rco Kraken.AddressBound → Prop)
    (adv : Int64 → Int64 → Prop) (M : Mem 64 → Prop) (ra : Int64)
    (t : MachineData) (h : t.regs.rsp.toBitVec.toNat % 16 = 8)
    (atRet atStep : MachineState → Prop) (Z : MachineState → Prop) (Q : MachineState → Prop) :
    MachineState → Prop
  | ret (st : MachineState) (span : Std.Rco Int64) : atRet st →
      st.pc ≠ ra → st.data.regs.rsp = t.regs.rsp → M st.data.dmem →
      Executable.stepWith ext e st .done =
        .require_exec_access span (fun _ =>
          .require_read_access (slot t.regs.rsp.toBitVec h) (fun _ =>
            .done ⟨{ st.data with regs := st.data.regs.set64 .rsp (st.data.regs.get64 .rsp + 8) },
              ra⟩)) →
      Q ⟨{ st.data with regs := st.data.regs.set64 .rsp (st.data.regs.get64 .rsp + 8) }, ra⟩ →
      FirstReturnF ext e ok wok adv M ra t h atRet atStep Z Q st
  | step (st : MachineState) (mid : MachineState → Prop) : atStep st →
      st.pc ≠ ra → M st.data.dmem →
      SafeA (ok st.pc) (wok st.pc) (fun _ => True) (Executable.stepWith ext e st .done) →
      step1With ext e st mid → (∀ m, mid m → adv st.pc m.pc) →
      (∀ m, mid m → FirstReturnF ext e ok wok adv M ra t h atRet atStep Z Q m) →
      FirstReturnF ext e ok wok adv M ra t h atRet atStep Z Q st
  | stop (st : MachineState) : Z st → FirstReturnF ext e ok wok adv M ra t h atRet atStep Z Q st

theorem FirstReturnF.mono {ext : List (Kraken.Label × Int64)} {e : Executable}
    {ok wok : Int64 → Std.Rco Kraken.AddressBound → Prop}
    {adv : Int64 → Int64 → Prop} {M : Mem 64 → Prop} {ra : Int64}
    {t : MachineData} {h : t.regs.rsp.toBitVec.toNat % 16 = 8}
    {atRet atStep atRet' atStep' Z Z' Q Q' : MachineState → Prop}
    (hR : ∀ st, atRet st → atRet' st) (hS : ∀ st, atStep st → atStep' st)
    (hZ : ∀ st, Z st → Z' st) (hQ : ∀ st, Q st → Q' st) {st : MachineState}
    (hf : FirstReturnF ext e ok wok adv M ra t h atRet atStep Z Q st) :
    FirstReturnF ext e ok wok adv M ra t h atRet' atStep' Z' Q' st := by
  induction hf with
  | ret st span h0 h1 h2 h3 h4 h5 => exact .ret st span (hR _ h0) h1 h2 h3 h4 (hQ _ h5)
  | step st mid h0 h1 h3 h4 h5 h6 _ ih => exact .step st mid (hS _ h0) h1 h3 h4 h5 h6 ih
  | stop st hz => exact .stop st (hZ _ hz)

/-- `FirstReturnF` refines the `Eventually` of `CallSpec`, if the early stops satisfy `Q`. -/
theorem FirstReturnF.eventually {ext : List (Kraken.Label × Int64)} {e : Executable}
    {ok wok : Int64 → Std.Rco Kraken.AddressBound → Prop} {adv : Int64 → Int64 → Prop}
    {M : Mem 64 → Prop}
    {ra : Int64} {t : MachineData} {h : t.regs.rsp.toBitVec.toNat % 16 = 8}
    {atRet atStep Z Q : MachineState → Prop} (hZ : ∀ st, Z st → Q st) {st : MachineState}
    (hf : FirstReturnF ext e ok wok adv M ra t h atRet atStep Z Q st) :
    Eventually (step1With ext e) Q st := by
  induction hf with
  | ret st span _ _ _ _ hstep hq =>
    refine .step _ (fun m => m = _) ?_ fun m hm => hm ▸ .done _ hq
    unfold step1With; rw [hstep]; rfl
  | step st mid _ _ _ _ hstep _ _ ih => exact .step _ mid hstep ih
  | stop st hz => exact .done _ (hZ _ hz)

/-! ### Memory before the first `ret` -/

/-- An instruction of an admitted program is in its code. -/
theorem lt_code_of_instr {p : Program} {j : Nat} {i : Instr} (hj : p[j]? = some (.instr i)) :
    j < (code p).length := by
  refine Nat.lt_of_not_le fun hge => ?_
  have := getElem?_tail p (j - (code p).length)
  rw [show (code p).length + (j - (code p).length) = j by lia, hj] at this
  have := isTail_of_mem_tail (List.mem_of_getElem? this.symm)
  simp [isTail] at this

/-- The code of an admitted program is not empty: it ends in `ret`. -/
theorem code_pos {p : Program} {entry : Kraken.Label} {C : Caps} {S K : Nat} {W : Bool}
    (hs : Shape p entry C S K W) : 0 < (code p).length := by
  obtain ⟨c', hc'⟩ := hs.last
  rw [hc']; simp

/-- An instruction of a program that reads through an indexed address makes the program one that
does. -/
theorem indexed_of_instr {p : Program} {j : Nat} {i : Instr} (hj : p[j]? = some (.instr i)) :
    instrIndexed i = true → indexed p = true := fun hx => by
  have hcj : (code p)[j]? = some (.instr i) := by
    rw [← getElem?_code p (lt_code_of_instr hj)]; exact hj
  exact List.any_eq_true.mpr ⟨_, List.mem_of_getElem? hcj, hx⟩

/-- **The successors of a step** at instruction `j` that is not `ret`, from the places `NextF`
allows: an admitted instruction `j'`, with `rsp` in its frame, which follows the frame of `j`. -/
theorem next_of_nextF {p : Program} [WellFormedLayout p] {entry : Kraken.Label} {C : Caps}
    {S K : Nat} {W : Bool} (hs : Shape p entry C S K W) (ext : List (Kraken.Label × Int64))
    (r : BitVec 64) {j : Nat} {i : Instr}
    (hj : p[j]? = some (.instr i)) (hi : i ≠ retI) (s : MachineData) (m : MachineState)
    (hm : @NextF (p.toExecutable.labelsWith ext) (tail p) S W (labelFrames p S) (frameAt p S j) i
      r s
      ⟨p.toExecutable.addrOf j, p.toExecutable.addrOf (j + 1)⟩ m) :
    ∃ (j' : Nat) (i' : Instr), p[j']? = some (.instr i') ∧
      instrOk (tail p) C S K W (labelFrames p S) (frameAt p S j') i' = true ∧
      m.pc = p.toExecutable.addrOf j' ∧
      m.data.regs.rsp.toBitVec = r - .ofNat 64 (frameAt p S j').depth ∧
      FrameStep (frameAt p S j) (frameAt p S j') := by
  letI : Labels := p.toExecutable.labelsWith ext
  obtain ⟨c', hc'⟩ := hs.last
  have hclen : (code p).length = c'.length + 1 := by rw [hc']; simp
  obtain ⟨_, hm⟩ := hm
  have hjc := lt_code_of_instr hj
  have hcj : (code p)[j]? = some (.instr i) := by rw [← getElem?_code p hjc]; exact hj
  rcases hm with ⟨g, hg, hpc, hrsp⟩ | ⟨lb, hlb, hnone, hng, hlf, hpc, hrsp⟩
  · have hjL : j < c'.length := by
      rcases Nat.lt_or_ge j c'.length with h | h
      · exact h
      · obtain rfl : j = c'.length := by lia
        rw [getElem?_code p (by lia), hc'] at hj
        simp at hj
        exact absurd hj.symm hi
    have hfg := frameIn_succ_instr hs.code_ok hcj hg (by lia)
    obtain ⟨j', i', hj', -, ha', heq', hfr⟩ := next_instr hs (j + 1) (by lia)
    have hfr' : frameAt p S j' = g := hfr.trans hfg
    exact ⟨j', i', hj', ha', hpc.trans heq', by rw [hfr']; exact hrsp,
      hfr' ▸ frameStep_after hg⟩
  · have hlbp : lb ∈ namedLabels p := mem_namedLabels (List.mem_of_getElem? hj) hlb hng
    obtain ⟨k, hk, hkL⟩ := code_label hs hlbp hnone
    have hck : (code p)[k]? = some (.label lb) := by
      obtain ⟨hklen, hkl, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hk
      rw [← getElem?_code p hkL, List.getElem?_eq_getElem hklen]
      congr 1
      revert hkl
      generalize p[k] = d
      cases d <;> simp [Kraken.Directive.isLabel]
    have hfk : frameAt p S k = frameAt p S j := (frameIn_label hck).trans hlf
    obtain ⟨j', i', hj', -, ha', heq', hfr⟩ := next_instr hs k hkL
    refine ⟨j', i', hj', ha', ?_, by rw [hfr, hfk]; exact hrsp, by
      rw [hfr, hfk]; exact frameStep_refl _⟩
    rw [hpc, Labels.label!_of_label? (Kraken.label?_labelsWith_eq_some_addrOf hk ext), heq']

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
    exact .inl ((mem_At_iff _ _ _).2 ⟨i, by lia, rfl⟩)
  · exact .inr ha

/-- What the frame `mr` holds, framed, a memory that is `mr` with a reservation holds, framed by
the reservation as well. -/
theorem sep_of_owned_eq {S : Nat} {b : BitVec 64} {mr m : Mem 64} {A X : Mem 64 → Prop}
    (h : m =⋆ Owned S b ⋆ Eq mr) (hA : mr =⋆ A ⋆ X) : m =⋆ A ⋆ (Owned S b ⋆ X) := by
  have := sep_mono (fun _ h => h) (fun m' (h : mr = m') => h ▸ hA) h
  rwa [sep_comm_l] at this

/-- **The first-return theorem**, for any postcondition that forces `pc = ra`: an admitted
program with stack budget `S` and `K` stack argument words, entered at its start in a state
whose data memory is a reservation of `S` bytes below an entry-aligned `rsp` and a frame `mr`
that holds the return cell, the program's constants and the `8K` bytes of stack arguments, that
eventually reaches `Q` on every path (with the external labels `ext` bound), with the return
address outside the program, runs to its first `ret`: before it, every step is at an admitted
instruction with `rsp` in its frame, reads only what `readSpan` allows and writes only what
`writeSpan` allows, memory changes only inside
the reservation (`Keep`), and the frames of consecutive steps are in the order `Advance`; the
`ret` is at the entry `rsp`, and the state right after it satisfies `Q`. -/
theorem firstReturn_of_eventually {p : Program} {entry : Kraken.Label} {C : Caps} {S K : Nat}
    (hadm : admitsRows p entry C S K = true) (hSb : S ≤ maxStack) (hKb : K ≤ maxStackArgs)
    [L : WellFormedLayout p] (ra : Int64)
    (hra : ¬ Kraken.Program.ContainsAddr p ra) (t : MachineData)
    (halign : t.regs.rsp.toBitVec.toNat % 16 = 8) (mr : Mem 64)
    (hres : t.dmem =⋆ Reserve S t.regs.rsp.toBitVec ⋆ Eq mr)
    (R1 : Mem 64 → Prop) (hcell : mr =⋆ RetCell ra t.regs.rsp.toBitVec ⋆ R1)
    (hcon : HasConsts (dataBytes p) (p.toExecutable.addrOf (dataIdx p)).toBitVec mr)
    (R2 : Mem 64 → Prop) (hargs : mr =⋆ Owned (8 * K) (t.regs.rsp.toBitVec + 8) ⋆ R2)
    {Q : MachineState → Prop} (hQ : ∀ st, Q st → st.pc = ra) {ext : List (Kraken.Label × Int64)}
    (hev : Eventually (step1With ext p.toExecutable) Q ⟨t, L.start⟩) :
    FirstReturnF ext p.toExecutable (readSpan p t.dmem t.regs.rsp.toBitVec S K)
      (writeSpan p t.regs.rsp.toBitVec S) (Advance p S) (Keep t.regs.rsp.toBitVec S t.dmem) ra t
      halign (AtRet p C S K t.regs.rsp.toBitVec) (AtStep p C S K t.regs.rsp.toBitVec)
        (fun _ => False) Q
      ⟨t, L.start⟩ := by
  have hs := shape_of_admitsRows hadm
  have hC := constsOK hs ext
  have hdb := dataBytes_eq hs
  unfold readSpan
  rw [hdb] at hcon ⊢
  generalize (p.toExecutable.addrOf (dataIdx p)).toBitVec = base at hC hcon ⊢
  obtain ⟨Rc, hRc⟩ := hcon
  letI : Labels := p.toExecutable.labelsWith ext
  suffices H : ∀ st, Eventually (step1With ext p.toExecutable) Q st →
      (∃ (j : Nat) (i : Instr), p[j]? = some (.instr i) ∧
        instrOk (tail p) C S K false (labelFrames p S) (frameAt p S j) i = true ∧
        st.pc = p.toExecutable.addrOf j ∧
        st.data.regs.rsp.toBitVec = t.regs.rsp.toBitVec - .ofNat 64 (frameAt p S j).depth) →
      Keep t.regs.rsp.toBitVec S t.dmem st.data.dmem →
      FirstReturnF ext p.toExecutable
        (fun pc sp => ∃ f, PcFrame p S pc f ∧
          ReadOKS base (dataSize (tail p)) (indexed p = true) t.dmem t.regs.rsp.toBitVec S K f sp)
        (writeSpan p t.regs.rsp.toBitVec S) (Advance p S) (Keep t.regs.rsp.toBitVec S t.dmem) ra t
        halign (AtRet p C S K t.regs.rsp.toBitVec) (AtStep p C S K t.regs.rsp.toBitVec)
        (fun _ => False) Q st by
    have hc0 := code_pos hs
    obtain ⟨j, i, hj, -, hadmi, heq, hfr⟩ := next_instr hs 0 hc0
    have h0 : frameAt p S 0 = {} := frameIn_zero hs.code_ok hc0
    refine H _ hev ⟨j, i, hj, hadmi, by rw [← heq, Kraken.Executable.addrOf_zero]; rfl, ?_⟩
      (Keep.refl _ _ _)
    rw [hfr, h0]
    simp
  intro st hev
  induction hev with
  | done st hq =>
    rintro ⟨j, i, hj, -, hpc, -⟩ -
    have := Profile.containsAddr_instr hj
    rw [← hpc, hQ st hq] at this
    exact absurd this hra
  | step st mid hstep hall ih =>
    rintro ⟨j, i, hj, hadmi, hpc, hrsp⟩ hkeep
    obtain ⟨s, pc⟩ := st
    dsimp only at hpc hrsp hkeep
    subst hpc
    have hsr : s.dmem =⋆ Reserve S t.regs.rsp.toBitVec ⋆ Eq mr := hkeep _ hres
    have hne : p.toExecutable.addrOf j ≠ ra := fun h =>
      hra (h ▸ Profile.containsAddr_instr hj)
    have heq := stepWith_eq_tree ext hj s
    have hdS : (frameAt p S j).depth ≤ S := by
      simp only [instrOk, Bool.and_eq_true, decide_eq_true_eq] at hadmi; exact hadmi.1.1.1
    by_cases hi : i = retI
    · subst hi
      have h0 : (frameAt p S j).depth = 0 := by
        simp only [instrOk, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hadmi
        simpa [isRetI, retI] using hadmi.1.2
      have hrsp' : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec := by rw [hrsp, h0]; simp
      have halign' : s.regs.rsp.toBitVec.toNat % 16 = 8 := hrsp' ▸ halign
      have hcell' : s.dmem =⋆ RetCell ra s.regs.rsp.toBitVec ⋆ (Reserve S _ ⋆ R1) :=
        hrsp' ▸ sep_of_owned_eq hsr hcell
      have hret := ret_of_cell _ ra s halign' hcell'
        ⟨p.toExecutable.addrOf j, p.toExecutable.addrOf (j + 1)⟩
      rw [Profile.slot_congr hrsp' halign' halign] at hret
      refine .ret _ _ ⟨j, _, hj, ⟨hadmi, rfl⟩, rfl, hrsp⟩ hne (UInt64.toBitVec_inj.mp hrsp')
        hkeep (heq.trans hret) ?_
      have hmid : mid ⟨{ s with regs := s.regs.set64 .rsp (s.regs.get64 .rsp + 8) }, ra⟩ := by
        unfold step1With at hstep; rw [heq, hret] at hstep; exact hstep
      exact Profile.eventually_stutterWith (fun s => Profile.stepWith_outside ext hra s)
        (hall _ hmid)
    · have hok := (instr_safeR (base := base) (G := indexed p = true) (r := t.regs.rsp.toBitVec)
        hadmi).resolve_left hi
      have hall : (Profile.tree i s ⟨p.toExecutable.addrOf j, p.toExecutable.addrOf (j + 1)⟩).All
          mid := by
        unfold step1With at hstep; rwa [heq] at hstep
      have hG := indexed_of_instr hj
      have henv : Env (tail p) base t.regs.rsp.toBitVec S K (frameAt p S j) s :=
        ⟨⟨_, sep_of_owned_eq hsr hRc⟩, hrsp, ⟨R2, sep_mono (fun _ h => h)
          (fun m' (h : mr = m') => h ▸ hargs) hsr⟩, hSb, hKb, hdS⟩
      have hsafe := hok hC hG s ⟨p.toExecutable.addrOf j, p.toExecutable.addrOf (j + 1)⟩ henv
        mid hall
      have hpcf : PcFrame p S (p.toExecutable.addrOf j) (frameAt p S j) := ⟨j, i, hj, rfl, rfl⟩
      have hsafe' := hsafe.ok_mono
        (ok' := fun sp => ∃ f, PcFrame p S (p.toExecutable.addrOf j) f ∧
          ReadOKS base (dataSize (tail p)) (indexed p = true) t.dmem t.regs.rsp.toBitVec S K f sp)
        (wok' := writeSpan p t.regs.rsp.toBitVec S (p.toExecutable.addrOf j))
        (fun sp h => ⟨_, hpcf, match h with
          | .inl (.inl h) => .inl (.inl h)
          | .inl (.inr ⟨hg, hm⟩) => .inl (.inr ⟨hg, fun a h1 h2 =>
              mem_of_owned_eq hsr hres _ (hm a h1 h2)⟩)
          | .inr h => .inr h⟩)
        (fun sp h => ⟨_, hpcf, h.resolve_right fun h => Bool.false_ne_true h.1⟩)
      rw [← heq] at hsafe'
      refine .step _ (fun m => mid m ∧ NextF (tail p) S false (labelFrames p S) (frameAt p S j) i
          t.regs.rsp.toBitVec s _ m)
        ⟨j, i, hj, ⟨hadmi, hi⟩, rfl, hrsp⟩ hne hkeep (hsafe'.mono fun _ _ => trivial)
        (Profile.all_of_leaves hstep (hsafe'.mono fun _ h => h.2).leaves) ?_ ?_
      · rintro m ⟨-, hm⟩ f g hf hg
        obtain ⟨j', i', hj', -, hpc', -, hfs⟩ :=
          next_of_nextF hs ext t.regs.rsp.toBitVec hj hi s m hm
        rw [PcFrame.unique hf hpcf, PcFrame.unique hg ⟨j', i', hj', hpc', rfl⟩]
        exact hfs
      · rintro m ⟨hm, hm'⟩
        obtain ⟨j', i', hj', ha', hpc', hrsp', -⟩ :=
          next_of_nextF hs ext t.regs.rsp.toBitVec hj hi s m hm'
        exact ih m hm ⟨j', i', hj', ha', hpc', hrsp'⟩
          (hkeep.trans (hm'.1.resolve_right fun h => Bool.false_ne_true h.1))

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

/-- **The first-return theorem for the profile.** Let `p` pass the profile's rows and shape
(`admitsRows`, which `admits` implies: `admitsRows_of_admits`) with stack budget `d` and `k`
stack argument words, and implement `f` with them. For every well-formed
layout in which the constants are aligned, frame `R`, return address `ra` outside the program's span `[S, S + size)` (code and
data, addresses modulo 2^64), `k` stack argument words `sa`, and entry state `t` meeting the
call precondition, every execution from the entry runs to its first `ret`: before it, every step
is taken at the address of an admitted non-`ret` instruction, in its frame (`AtStep`: `rsp` is the
entry `rsp` minus the frame's depth), issues no `nonmem` effect, reads only the program's
constants, the reservation `[rsp - d, rsp)` at or above the frame's load floor, the stack
arguments `[rsp + 8, rsp + 8 + 8k)` or, if the program reads through an indexed address, bytes of
the entry memory (`readSpan`; for a frame that is a memory `O`, `firstReturn_footprint` puts
these inside the call's footprint), writes
only inside the reservation at or above the red zone of the current `rsp` (`writeSpan`), keeps
data memory at its entry value outside the reservation (`Keep`), and is followed by a step whose
frame follows its own (`Advance`); that `ret` is at the entry `rsp`, reads exactly the return slot
and transfers to `ra` with `rsp + 8`; and the state right after it satisfies the postcondition of
`Implements`. -/
theorem firstReturn {α : Sort u} [SysVFn α] {p : Program} {entry : Kraken.Label} {f : α}
    {C : Caps} {d k : Nat} (hadm : admitsRows p entry C d k = true)
    (himpl : Implements p entry f d k)
    [L : WellFormedLayout p] (hal : ConstsAligned p) (R : Mem 64 → Prop) (ra : Int64)
    (hra : ¬ Kraken.Program.ContainsAddr p ra) (sa : List UInt64) (hsa : sa.length = k)
    (t : MachineData) (ht : SysV.Call d (Consts p ⋆ (StackArgs sa t.regs.rsp.toBitVec ⋆
      WithPre R (SysVFn.Pre α (entryArgs t sa)))) ra t) :
    FirstReturnF [] p.toExecutable (readSpan p t.dmem t.regs.rsp.toBitVec d k)
      (writeSpan p t.regs.rsp.toBitVec d) (Advance p d) (Keep t.regs.rsp.toBitVec d t.dmem) ra t
      ht.1 (AtRet p C d k t.regs.rsp.toBitVec) (AtStep p C d k t.regs.rsp.toBitVec)
      (fun _ => False)
      (fun st => SysV.Ret d (Consts p ⋆ (StackArgs sa t.regs.rsp.toBitVec ⋆ R)) ra t st.data ∧
        SysVFn.Spec f (entryArgs t sa) st.data)
      ⟨t, L.start⟩ := by
  obtain ⟨hd, hk, hm, hspec⟩ := himpl
  have hev := hspec hal R ra sa hsa t ht
  rw [Profile.entry_pc (shape_of_admitsRows hadm).head hm, ← step1With_nil] at hev
  obtain ⟨mr, hres, ⟨R1, hcell⟩, hcon, ⟨R2, hargs⟩⟩ := call_parts hsa ht
  exact (firstReturn_of_eventually hadm hd hk ra hra t ht.1 mr hres R1 hcell hcon R2 hargs
    (fun _ h => h.1) hev).mono (fun _ => id) (fun _ => id) (fun _ h => h) fun _ h => h.2

/-! ### The footprint of the call -/

/-- The address `a` is in the footprint of a call whose frame is the memory `O`: in the
reservation `[r - S, r)`, the return slot `[r, r + 8)`, the stack arguments
`[r + 8, r + 8 + 8K)`, the `n` constant bytes at `base`, or `O` (addresses modulo 2^64). -/
def InCall (base : BitVec 64) (n : Nat) (O : Mem 64) (r : BitVec 64) (S K : Nat)
    (a : BitVec 64) : Prop :=
  (∃ i < S, a = r - .ofNat 64 S + .ofNat 64 i) ∨ (∃ i < 8, a = r + .ofNat 64 i) ∨
    (∃ i < 8 * K, a = r + 8 + .ofNat 64 i) ∨ (∃ i < n, a = base + .ofNat 64 i) ∨ a ∈ O

/-- Every address of the span is in the footprint of the call (`InCall`), for the program's
constants. -/
def CallSpan (p : Program) [Layout p] (O : Mem 64) (r : BitVec 64) (S K : Nat)
    (sp : Std.Rco Kraken.AddressBound) : Prop :=
  ∀ a : Nat, sp.lower.val ≤ a → a < sp.upper.val →
    InCall (p.toExecutable.addrOf (dataIdx p)).toBitVec (dataBytes p).length O r S K
      (.ofNat 64 a)

theorem FirstReturnF.ok_mono {ext : List (Kraken.Label × Int64)} {e : Executable}
    {ok ok' wok : Int64 → Std.Rco Kraken.AddressBound → Prop} {adv : Int64 → Int64 → Prop}
    {M : Mem 64 → Prop} {ra : Int64} {t : MachineData} {h : t.regs.rsp.toBitVec.toNat % 16 = 8}
    {atRet atStep Z Q : MachineState → Prop} (hok : ∀ pc sp, ok pc sp → ok' pc sp)
    {st : MachineState} (hf : FirstReturnF ext e ok wok adv M ra t h atRet atStep Z Q st) :
    FirstReturnF ext e ok' wok adv M ra t h atRet atStep Z Q st := by
  induction hf with
  | ret st span h0 h1 h2 h3 h4 h5 => exact .ret st span h0 h1 h2 h3 h4 h5
  | step st mid h0 h1 h2 h3 h4 h5 _ ih =>
    exact .step st mid h0 h1 h2 (h3.ok_mono (hok _) fun _ h => h) h4 h5 ih
  | stop st hz => exact .stop st hz

/-- An address of a span that `InConsts base n` allows is one of the `n` bytes at `base`. -/
theorem inConsts_addr {base : BitVec 64} {n : Nat} {sp : Std.Rco Kraken.AddressBound}
    (h : InConsts base n sp) (a : Nat) (h1 : sp.lower.val ≤ a) (h2 : a < sp.upper.val) :
    ∃ i < n, (BitVec.ofNat 64 a : BitVec 64) = base + .ofNat 64 i := by
  obtain ⟨i, hi, rfl⟩ := h a h1 h2
  exact ⟨i, hi, BitVec.eq_of_toNat_eq (by simp [BitVec.toNat_add])⟩

/-- A key of a memory that is a separating conjunction is a key of one of its parts. -/
theorem mem_sep {P Q : Mem 64 → Prop} {A B : BitVec 64 → Prop}
    (hP : ∀ m, P m → ∀ a ∈ m, A a) (hQ : ∀ m, Q m → ∀ a ∈ m, B a) :
    ∀ m, (P ⋆ Q) m → ∀ a ∈ m, A a ∨ B a := by
  rintro _ ⟨x, y, rfl, -, hx, hy⟩ a ha
  rw [union_eq, mem_union_iff] at ha
  exact ha.imp (hP x hx a) (hQ y hy a)

/-- A key of the bytes `bs` at `b` is `b + i` for an `i < bs.length`. -/
theorem mem_bytes {bs : List UInt8} {b : BitVec 64} {n : Nat} (hn : bs.length = n) :
    ∀ m, Eq (bs.At b) m → ∀ a ∈ m, ∃ i < n, a = b + .ofNat 64 i := by
  rintro _ rfl a ha
  exact hn ▸ (mem_At_iff _ _ _).1 ha

theorem mem_owned {n : Nat} {b : BitVec 64} :
    ∀ m, Owned n b m → ∀ a ∈ m, ∃ i < n, a = b + .ofNat 64 i := by
  rintro m ⟨bs, hl, hm⟩
  exact mem_bytes hl m hm

/-- With the frame `O`, every key of the entry memory is in the footprint of the call. -/
theorem mem_call {p : Program} [WellFormedLayout p] {d k : Nat} {P : Mem 64 → Prop} {ra : Int64}
    {sa : List UInt64} (hsa : sa.length = k) {O : Mem 64} {t : MachineData}
    (ht : SysV.Call d (Consts p ⋆ (StackArgs sa t.regs.rsp.toBitVec ⋆ WithPre (Eq O) P)) ra t) :
    ∀ a ∈ t.dmem, InCall (p.toExecutable.addrOf (dataIdx p)).toBitVec (dataBytes p).length O
      t.regs.rsp.toBitVec d k a := by
  intro a ha
  rcases mem_sep (mem_bytes (Int.toBytes_length 8 _))
      (mem_sep mem_owned (mem_sep (fun m (h : Consts p m) => mem_bytes rfl m h.symm) (mem_sep
        (mem_bytes (by rw [stackBytes_length, hsa]))
        (fun m (h : WithPre (Eq O) P m) a ha => (h.1 ▸ ha : a ∈ O)))))
      _ ht.2.2 a ha with h | h | h | h | h
  · exact .inr (.inl h)
  · exact .inl h
  · exact .inr (.inr (.inr (.inl h)))
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inr h)))

/-- **The footprint of the call.** For a frame that is the memory `O`, `firstReturn` with every
read before the first `ret` inside the footprint of the call (`CallSpan`): the reservation, the
return slot, the stack arguments, the constants and `O`. For an object argument, `O` may be the
object's readable footprint, without its header; for a signature without object arguments it
may be the empty memory, and `Eq ∅` is `emp`. The `ret` itself reads exactly the return slot. -/
theorem firstReturn_footprint {α : Sort u} [SysVFn α] {p : Program} {entry : Kraken.Label}
    {f : α} {C : Caps} {d k : Nat} (hadm : admitsRows p entry C d k = true)
    (himpl : Implements p entry f d k)
    [L : WellFormedLayout p] (hal : ConstsAligned p) (O : Mem 64) (ra : Int64)
    (hra : ¬ Kraken.Program.ContainsAddr p ra) (sa : List UInt64) (hsa : sa.length = k)
    (t : MachineData) (ht : SysV.Call d (Consts p ⋆ (StackArgs sa t.regs.rsp.toBitVec ⋆
      WithPre (Eq O) (SysVFn.Pre α (entryArgs t sa)))) ra t) :
    FirstReturnF [] p.toExecutable (fun _ => CallSpan p O t.regs.rsp.toBitVec d k)
      (writeSpan p t.regs.rsp.toBitVec d) (Advance p d) (Keep t.regs.rsp.toBitVec d t.dmem) ra t
      ht.1 (AtRet p C d k t.regs.rsp.toBitVec) (AtStep p C d k t.regs.rsp.toBitVec)
      (fun _ => False)
      (fun st => SysV.Ret d (Consts p ⋆ (StackArgs sa t.regs.rsp.toBitVec ⋆ Eq O)) ra t st.data ∧
        SysVFn.Spec f (entryArgs t sa) st.data)
      ⟨t, L.start⟩ := by
  refine (firstReturn hadm himpl hal (Eq O) ra hra sa hsa t ht).ok_mono ?_
  rintro pc sp ⟨fr, -, hr⟩ a h1 h2
  rcases hr with (hc | ⟨-, hm⟩) | hs | hg
  · obtain ⟨i, hi, he⟩ := inConsts_addr hc a h1 h2
    exact .inr (.inr (.inr (.inl ⟨i, hi, he⟩)))
  · exact mem_call hsa ht _ (hm a h1 h2)
  · obtain ⟨i, hi, he⟩ := inConsts_addr (InResAbove.inRes hs) a h1 h2
    exact .inl ⟨i, hi, he⟩
  · obtain ⟨i, hi, he⟩ := inConsts_addr hg a h1 h2
    exact .inr (.inr (.inl ⟨i, hi, he⟩))

end AsmExtern.Profile

namespace AsmExtern

/-- The first-return theorem, for a certified routine. -/
theorem Certified.firstReturn {α : Sort u} [SysVFn α] {lit : Program} {entry : Kraken.Label}
    {f : α} {stack stackArgs : Nat} (c : Certified lit entry f stack stackArgs)
    [L : WellFormedLayout lit] (hal : ConstsAligned lit) (R : Mem 64 → Prop) (ra : Int64)
    (hra : ¬ Kraken.Program.ContainsAddr lit ra) (sa : List UInt64) (hsa : sa.length = stackArgs)
    (t : MachineData)
    (ht : SysV.Call stack (Consts lit ⋆ (StackArgs sa t.regs.rsp.toBitVec ⋆
      WithPre R (SysVFn.Pre α (entryArgs t sa)))) ra t) :
    Profile.FirstReturnF [] lit.toExecutable
      (Profile.readSpan lit t.dmem t.regs.rsp.toBitVec stack stackArgs)
      (Profile.writeSpan lit t.regs.rsp.toBitVec stack) (Profile.Advance lit stack)
      (Profile.Keep t.regs.rsp.toBitVec stack t.dmem) ra t ht.1
      (Profile.AtRet lit [] stack stackArgs t.regs.rsp.toBitVec)
      (Profile.AtStep lit [] stack stackArgs t.regs.rsp.toBitVec) (fun _ => False)
      (fun st => SysV.Ret stack (Consts lit ⋆ (StackArgs sa t.regs.rsp.toBitVec ⋆ R)) ra t st.data ∧
        SysVFn.Spec f (entryArgs t sa) st.data)
      ⟨t, L.start⟩ :=
  Profile.firstReturn (Profile.admitsRows_of_admits c.subset) c.implements hal R ra hra sa hsa t ht

/-- The footprint of the call, for a certified float routine: for a frame that is the memory
`O`, every read before the first `ret` is inside the reservation, the return slot, the stack
arguments, the constants or `O` (`Profile.firstReturn_footprint`). -/
theorem Certified.firstReturn_footprint {α : Sort u} [SysVFn α] {lit : Program}
    {entry : Kraken.Label} {f : α} {stack stackArgs : Nat}
    (c : Certified lit entry f stack stackArgs) [L : WellFormedLayout lit]
    (hal : ConstsAligned lit) (O : Mem 64)
    (ra : Int64) (hra : ¬ Kraken.Program.ContainsAddr lit ra) (sa : List UInt64)
    (hsa : sa.length = stackArgs) (t : MachineData)
    (ht : SysV.Call stack (Consts lit ⋆ (StackArgs sa t.regs.rsp.toBitVec ⋆
      WithPre (Eq O) (SysVFn.Pre α (entryArgs t sa)))) ra t) :
    Profile.FirstReturnF [] lit.toExecutable
      (fun _ => Profile.CallSpan lit O t.regs.rsp.toBitVec stack stackArgs)
      (Profile.writeSpan lit t.regs.rsp.toBitVec stack) (Profile.Advance lit stack)
      (Profile.Keep t.regs.rsp.toBitVec stack t.dmem) ra t ht.1
      (Profile.AtRet lit [] stack stackArgs t.regs.rsp.toBitVec)
      (Profile.AtStep lit [] stack stackArgs t.regs.rsp.toBitVec) (fun _ => False)
      (fun st => SysV.Ret stack (Consts lit ⋆ (StackArgs sa t.regs.rsp.toBitVec ⋆ Eq O)) ra t
          st.data ∧ SysVFn.Spec f (entryArgs t sa) st.data)
      ⟨t, L.start⟩ :=
  Profile.firstReturn_footprint (Profile.admitsRows_of_admits c.subset) c.implements hal O ra hra
    sa hsa t ht

end AsmExtern
