/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExtern.InPlace.FirstReturn

/-!
# The closed gate

`admitsInPlace_gate_closed`: for a routine that the profile admits in place on `rdi` with a
nonempty capability set, in every layout, from the entry with the count cell readable and the
gate's flag byte 0, the run reaches the address `fb` of the fallback symbol within 5 steps, with
the registers and memory of the entry, and every instruction it runs on the way has no
capability (`Instr.cap? = none`). The steps are the guard and its `jne` and, when the count is 1,
the gate, its `je` and the stub `jmp fbSym`; they read only the count cell and the flag, and write
nothing. `CertifiedInPlace.gate_closed` is the same for a certified routine.

So a run whose flag byte is 0 at the entry runs no `mulx`, `adcx` or `adox` before it leaves for the
fallback.
-/

open Kraken (WellFormedLayout Labels Layout)
open Kraken.X64

@[expose] public section

namespace AsmExtern

open Profile

/-- `post` holds within `n` checked steps of `p` with the external labels `ext`, reads in `rd` and
writes in `wr`, and every step before it runs an instruction of `p` without a capability. -/
def WithinNoCap (p : Program) [Layout p] (ext : List (Kraken.Label × Int64))
    (rd wr : BitVec 64 → Prop) (post : MachineState → Prop) : Nat → MachineState → Prop
  | 0, s => post s
  | n + 1, s => post s ∨ (AtInstr p (fun i => Instr.cap? i = none) s ∧
      step1CWith ext rd wr p.toExecutable s (WithinNoCap p ext rd wr post n))

theorem WithinNoCap.of_post {p : Program} [Layout p] {ext : List (Kraken.Label × Int64)}
    {rd wr : BitVec 64 → Prop} {post : MachineState → Prop} {s : MachineState} (h : post s) :
    ∀ n, WithinNoCap p ext rd wr post n s
  | 0 => h
  | _ + 1 => .inl h

namespace Gate

theorem jmpInstr_of_jumpsTo {fb : Kraken.Label} {d : Directive} (h : jumpsTo fb d = true) :
    d = .instr (jmpInstr fb) := by
  unfold jumpsTo at h
  split at h
  · simp only [beq_iff_eq] at h
    subst h
    rfl
  · contradiction

/-- The stub `l: jmp fb` that `stubAt` finds. -/
theorem stubAt_index {l fb : Kraken.Label} :
    ∀ {q : Program}, stubAt l fb q = true →
      ∃ j, q[j]? = some (.label l) ∧ q[j + 1]? = some (.instr (jmpInstr fb))
  | .label l' :: d :: ds, h => by
    unfold stubAt at h
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨rfl, hj⟩ | h
    · exact ⟨0, rfl, by simp [jmpInstr_of_jumpsTo hj]⟩
    · obtain ⟨j, h1, h2⟩ := stubAt_index h
      exact ⟨j + 1, by simpa using h1, by simpa using h2⟩
  | .label _ :: [], h => by simp [stubAt] at h
  | .instr _ :: ds, h | .byteArray _ :: ds, h | .word _ _ :: ds, h => by
    unfold stubAt at h
    obtain ⟨j, h1, h2⟩ := stubAt_index h
    exact ⟨j + 1, by simpa using h1, by simpa using h2⟩
  | [], h => by simp [stubAt] at h

/-- With no label repeated, the first label `l` is the one at `j`. -/
theorem findIdx?_of_label {l : Kraken.Label} :
    ∀ {p : Program} {j : Nat}, (Kraken.Program.labels p).Nodup → p[j]? = some (.label l) →
      p.findIdx? (·.isLabel l) = some j
  | [], _, _, h => by simp at h
  | d :: p, 0, _, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp [List.findIdx?_cons]
  | d :: p, j + 1, hn, h => by
    simp only [List.getElem?_cons_succ] at h
    have hn' : (Kraken.Program.labels p).Nodup := by
      cases d <;> first | exact hn | exact (List.nodup_cons.mp hn).2
    have hd : d.isLabel l = false := by
      cases d with
      | label l' =>
        simp only [Kraken.Directive.isLabel, beq_eq_false_iff_ne]
        rintro rfl
        have hm : l' ∈ Kraken.Program.labels p :=
          List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? h, rfl⟩
        exact (List.nodup_cons.mp hn).1 hm
      | _ => rfl
    rw [List.findIdx?_cons, hd]
    simp [findIdx?_of_label hn' h]

theorem labels_map_retarget (fb l : Kraken.Label) (p : Program) :
    Kraken.Program.labels (p.map (retarget fb l)) = Kraken.Program.labels p := by
  unfold Kraken.Program.labels
  rw [List.filterMap_map]
  congr 1
  funext d
  cases d with
  | instr i =>
    have : ∃ i', retarget fb l (.instr i) = .instr i' := by
      unfold retarget
      split <;> (try split) <;> exact ⟨_, rfl⟩
    obtain ⟨i', hi'⟩ := this
    simp only [Function.comp, hi']
  | _ => rfl

/-- `cmpl $1, 0(%rdi)` is the guard. -/
theorem eq_guardInstr {i : Instr} (h : isGuard .rdi i = true) : i = guardInstr := by
  unfold isGuard at h
  split at h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨hb, rfl⟩, rfl⟩ := h
    rename_i b
    cases b <;> first | rfl | exact absurd hb (by decide)
  · contradiction

/-- The flag of a capability set is a gate flag or the empty label. -/
theorem gateFlag_cases (caps : Caps) : isGateFlag (gateFlag caps) = true ∨ gateFlag caps = "" := by
  unfold gateFlag
  split <;> simp [isGateFlag, gateFlags]

/-- The facts the closed gate needs, about a program the profile admits in place on `rdi` with a
nonempty capability set: its first five directives, the two stubs, and the labels that are not
the program's. -/
theorem shape {p : Program} {entry fbSym : Kraken.Label} {caps : Caps} {S K : Nat}
    (h : admitsInPlace p entry fbSym .rdi caps S K = true) (hc : caps ≠ []) :
    ∃ l l' body j j',
      p = .label entry :: .instr guardInstr :: .instr (.regular .W64 .W64 (.jcc .nz l)) ::
        .instr (gateInstr (gateFlag caps)) :: .instr (.regular .W64 .W64 (.jcc .z l')) :: body ∧
      p.findIdx? (·.isLabel l) = some (j + 3) ∧ p[j + 4]? = some (.instr (jmpInstr fbSym)) ∧
      p.findIdx? (·.isLabel l') = some (j' + 5) ∧ p[j' + 6]? = some (.instr (jmpInstr fbSym)) ∧
      p.findIdx? (·.isLabel fbSym) = none ∧ p.findIdx? (·.isLabel (gateFlag caps)) = none ∧
      gateFlag caps ≠ fbSym := by
  simp only [admitsInPlace, Bool.and_eq_true] at h
  obtain ⟨hg, hf⟩ := h
  have hfb := findIdx_none_of_admitsFallback hf
  -- The labels of `p`: no repeats, all valid identifiers, no gate flag.
  have ha : admits (p.map (retarget fbSym entry)) entry caps S K true = true := by
    simp only [admitsFallback, Bool.and_eq_true] at hf
    exact hf.2
  have hs := shape_of_admits ha
  have hok : (Kraken.Program.labels p).all labelOk = true := by
    simp only [admits, admitsRows, Bool.and_eq_true] at ha
    rw [← labels_map_retarget fbSym entry]
    exact ha.1.1.2.1.2
  have hnd : (Kraken.Program.labels p).Nodup := by
    have := hs.nodup
    rwa [labels_map_retarget] at this
  unfold guardOk at hg
  split at hg
  · rename_i e i0 l rest
    simp only [Bool.and_eq_true, beq_iff_eq] at hg
    obtain ⟨⟨⟨⟨⟨rfl, hi0⟩, hst⟩, hgate⟩, -⟩, -⟩ := hg
    obtain rfl := eq_guardInstr hi0
    unfold gateOk at hgate
    split at hgate
    · exact absurd rfl hc
    · rename_i c cs i2 l' body
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hgate
      obtain ⟨⟨⟨rfl, hne⟩, hst'⟩, -⟩ := hgate
      obtain ⟨j, hj1, hj2⟩ := stubAt_index hst
      obtain ⟨j', hj1', hj2'⟩ := stubAt_index hst'
      let P : Program := .label e :: .instr guardInstr :: .instr (.regular .W64 .W64 (.jcc .nz l)) ::
        .instr (gateInstr (gateFlag (c :: cs))) :: .instr (.regular .W64 .W64 (.jcc .z l')) :: body
      have hfl : P.findIdx? (·.isLabel (gateFlag (c :: cs))) = none := by
        rw [List.findIdx?_eq_none_iff]
        intro d hd
        cases d with
        | label x =>
          simp only [Kraken.Directive.isLabel, beq_eq_false_iff_ne]
          rintro rfl
          have hm : gateFlag (c :: cs) ∈ Kraken.Program.labels P :=
            List.mem_filterMap.mpr ⟨_, hd, rfl⟩
          rcases gateFlag_cases (c :: cs) with hgf | hgf
          · exact absurd (hs.noGate _ (by rw [labels_map_retarget]; exact hm)) (by simp [hgf])
          · have := List.all_eq_true.mp hok _ hm
            rw [hgf] at this
            exact absurd this (by decide)
        | _ => rfl
      refine ⟨l, l', body, j, j', rfl, findIdx?_of_label hnd (by simpa using hj1),
        by simpa using hj2, findIdx?_of_label hnd (by simpa using hj1'), by simpa using hj2',
        hfb, hfl, hne⟩
    · contradiction
  · contradiction

end Gate

/-- **The closed gate.** For a program `p` that the profile admits in place on `rdi` with a
nonempty capability set `caps`, in every layout, with the fallback symbol bound at `fb` and the
gate's flag at `fa` (`inPlaceExt`), from the entry in a state `t` whose memory holds the count
cell `v` at `rdi` and the byte 0 at `fa`: within 5 steps the run is at `fb` with the registers
and memory of `t`, and every step before runs an instruction of `p` without a capability. Each
step reads only the count cell or the flag byte, and none writes. -/
theorem admitsInPlace_gate_closed {p : Program} {entry fbSym : Kraken.Label} {caps : Caps}
    {S K : Nat} (h : admitsInPlace p entry fbSym .rdi caps S K = true) (hc : caps ≠ [])
    [L : WellFormedLayout p] (fb fa : Int64) (t : MachineData) {v : Int32}
    {F : Mem 64 → Prop} (hm : t.dmem =⋆ RcCell t.regs.rdi.toBitVec v ⋆ F)
    (hb : t.dmem[fa.toBitVec]? = some 0) :
    WithinNoCap p (inPlaceExt fbSym fb caps fa)
      (fun a => (∃ i < 4, a = t.regs.rdi.toBitVec + .ofNat 64 i) ∨ a = fa.toBitVec)
      (fun _ => False)
      (fun s => s.pc = fb ∧ s.data.regs = t.regs ∧ s.data.dmem = t.dmem) 5
      ⟨t, p.toExecutable.addrOf 0⟩ := by
  obtain ⟨l, l', body, j, j', hp, hl, hjs, hl', hjs', hfb, hfl, hne⟩ := Gate.shape h hc
  have hext : (inPlaceExt fbSym fb caps fa).lookup (gateFlag caps) = some fa :=
    lookup_inPlaceExt hc hne
  have h0 : p[0]? = some (.label entry) := by rw [hp]; rfl
  have h1 : p[1]? = some (.instr guardInstr) := by rw [hp]; rfl
  have h2 : p[2]? = some (.instr (.regular .W64 .W64 (.jcc .nz l))) := by rw [hp]; rfl
  have h3 : p[3]? = some (.instr (gateInstr (gateFlag caps))) := by rw [hp]; rfl
  have h4 : p[4]? = some (.instr (.regular .W64 .W64 (.jcc .z l'))) := by rw [hp]; rfl
  have hlab : p[j + 3]? = some (.label l) := by
    obtain ⟨hlt, hget, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hl
    rw [List.getElem?_eq_getElem hlt]
    congr 1
    revert hget
    cases p[j + 3] <;> simp [Kraken.Directive.isLabel]
  have hlab' : p[j' + 5]? = some (.label l') := by
    obtain ⟨hlt, hget, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hl'
    rw [List.getElem?_eq_getElem hlt]
    congr 1
    revert hget
    cases p[j' + 5] <;> simp [Kraken.Directive.isLabel]
  have hrd : ∀ i < 4, ((∃ i' < 4, t.regs.rdi.toBitVec + .ofNat 64 i =
      t.regs.rdi.toBitVec + .ofNat 64 i') ∨ t.regs.rdi.toBitVec + .ofNat 64 i = fa.toBitVec) ∨
      False := fun i hi => .inl (.inl ⟨i, hi, rfl⟩)
  -- The stub: from the label at `k`, `jmp fbSym` to `fb`.
  have stub : ∀ {k : Nat}, p[k]? = some (.label l) ∨ p[k]? = some (.label l') →
      p[k + 1]? = some (.instr (jmpInstr fbSym)) → ∀ s : MachineData, s.regs = t.regs →
      s.dmem = t.dmem → WithinNoCap p (inPlaceExt fbSym fb caps fa)
        (fun a => (∃ i < 4, a = t.regs.rdi.toBitVec + .ofNat 64 i) ∨ a = fa.toBitVec)
        (fun _ => False) (fun s => s.pc = fb ∧ s.data.regs = t.regs ∧ s.data.dmem = t.dmem) 1
        ⟨s, p.toExecutable.addrOf k⟩ := by
    intro k hk hj s hr hd
    have ha : p.toExecutable.addrOf (k + 1) = p.toExecutable.addrOf k := by
      rcases hk with hk | hk <;> exact addrOf_succ_label hk
    refine .inr ⟨⟨k + 1, _, hj, rfl, ha.symm⟩, ?_⟩
    rw [← ha]
    exact jmpExt_step hj hfb ⟨rfl, hr, hd⟩
  -- The guard.
  rw [← addrOf_succ_label h0]
  refine .inr ⟨⟨1, _, h1, rfl, rfl⟩, guard_step h1 hm hrd fun s1 hr1 _ _ hd1 hz1 => ?_⟩
  -- Its `jne`.
  refine .inr ⟨⟨2, _, h2, rfl, rfl⟩, jcc_step h2 hl (fun _ => ?_) (fun hz => ?_)⟩
  · exact .inr ⟨⟨j + 4, _, hjs, rfl, (addrOf_succ_label hlab).symm⟩, by
      rw [← addrOf_succ_label hlab]
      exact jmpExt_step hjs hfb (WithinNoCap.of_post ⟨rfl, hr1, hd1⟩ 2)⟩
  -- The gate, with the byte 0.
  have hb1 : s1.dmem[fa.toBitVec]? = some 0 := hd1 ▸ hb
  refine .inr ⟨⟨3, _, h3, rfl, rfl⟩, gate_step h3 hfl hext hb1 (.inl (.inr rfl))
    fun s2 hr2 _ _ hd2 hz2 => ?_⟩
  -- Its `je`, taken.
  refine .inr ⟨⟨4, _, h4, rfl, rfl⟩, jcc_step h4 hl' (fun _ => ?_) (fun hz => ?_)⟩
  · exact stub (.inr hlab') hjs' s2 (hr2.trans hr1) (hd2.trans hd1)
  · exact absurd (hz2.mpr rfl) (by simpa [CondCode.interp] using hz)

/-- **The closed gate**, for a certified in-place routine with a nonempty capability set. -/
theorem CertifiedInPlace.gate_closed {β : Sort u} [SysVFn β] {lit : Program}
    {entry fbSym : Kraken.Label} {f : ByteArray → β} {stack stackArgs : Nat} {caps : Caps}
    (c : CertifiedInPlace lit entry fbSym f stack stackArgs caps) (hc : caps ≠ [])
    [L : WellFormedLayout lit] (fb fa : Int64) (t : MachineData) {v : Int32}
    {F : Mem 64 → Prop} (hm : t.dmem =⋆ RcCell t.regs.rdi.toBitVec v ⋆ F)
    (hb : t.dmem[fa.toBitVec]? = some 0) :
    WithinNoCap lit (inPlaceExt fbSym fb caps fa)
      (fun a => (∃ i < 4, a = t.regs.rdi.toBitVec + .ofNat 64 i) ∨ a = fa.toBitVec)
      (fun _ => False)
      (fun s => s.pc = fb ∧ s.data.regs = t.regs ∧ s.data.dmem = t.dmem) 5
      ⟨t, lit.toExecutable.addrOf 0⟩ :=
  admitsInPlace_gate_closed c.subset hc fb fa t hm hb

end AsmExtern
