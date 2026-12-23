/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExtern

/-! # In-place update: `zeroFirst`, end to end

`zeroFirst r` sets byte 0 of `r` to 0 when `r` is not empty. Its routine `zf.prog` has the
decided form: the guard `cmpl $1, (%rdi)` and `jne .Lfallback` as instructions 0 and 1, and the
stub `.Lfallback: jmp asm_extern__fallback_AsmExternTests_InPlace_zeroFirst`, the fallback symbol
of `zeroFirst` (`Manifest.fallbackSymbolFor`). `zf_implements` proves `ImplementsInPlace` for it,
with both exits:

* the count is not 1: the guard and `jne` reach the stub, and its jump reaches the fallback's
  address with the call intact (`Intact`);
* the count is 1: the body, a checked block of `zf.body` (the program with the stub made a jump to
  its own label, `bridge`) by `asm_exec`, writes byte 0 of the data, and the `ret` returns the
  object (`RetInPlace`).

`@[asm_extern zf_implements] def zeroFirst := zeroFirst.proto` makes it the compiled code of
`zeroFirst`, with the certificate `zeroFirst._asm_verified : CertifiedInPlace …` and the fallback
wrapper `zeroFirst._asm_fallback`. `asm_extern_demo` (`Main.lean`) runs it on exclusive and shared
arrays. `zf_certified` is the same certificate stated by hand, `zf_firstExit` the first-exit
theorem for it, and an `example` applies the stack-frame theorem `CertifiedInPlace.firstReturn`
to it.

The negative tests: `bad.prog` passes the profile (`Profile.admitsInPlace`), but each of its
accesses to the count after the guard, through a copy of the pointer, an index register, or
`rdi` after it changed, is not a checked body step, so no proof of `ImplementsInPlace` for it
exists that runs these steps. `guard_not_body` covers a second read of the count by the guard
instruction, as in a branch back to the guard. -/

open Kraken.X64 Kraken.X64.Stack Kraken.Stack AsmExtern

public section

namespace AsmExternTests.InPlace

/-- Byte 0 of `r` set to 0, if there is one. The prototype copies the array (`r.data` and
`ByteArray.mk` each allocate), so the fallback never returns its argument, and a test can tell
the two paths apart by the result's address. -/
def zeroFirst.proto (r : ByteArray) : ByteArray := ⟨r.data.set! 0 0⟩

/-- The routine: the guard and its stub, then the store of byte 0 if `m_size` is not 0. -/
def zf.prog : Program := ⸨prog|
zeroFirst:
  cmpl $1, (%rdi)
  jne .Lfallback
  cmpq $0, 8(%rdi)
  je .Ldone
  movb $0, 24(%rdi)
  jmp .Ldone
.Lfallback:
  jmp asm_extern__fallback_AsmExternTests_InPlace_zeroFirst
.Ldone:
  movq %rdi, %rax
  ret⸩

theorem zf_admits :
    Profile.admitsInPlace zf.prog "zeroFirst"
      "asm_extern__fallback_AsmExternTests_InPlace_zeroFirst" .rdi [] = true := by
  decide +kernel

/-- The program of the body: the stub's jump made a jump to its own label `.Lfallback`. -/
abbrev zf.body : Program := zf.prog.set 8 (.instr (jmpInstr ".Lfallback"))

/-- The body, from instruction 3 to the `ret` (index 11), checked against `m_size` and the
data. -/
theorem zf_body [inst : Kraken.WellFormedLayout zf.body] (d sz : BitVec 64) (r : ByteArray)
    (F : Mem 64 → Prop) :
    BlockC (fun a => Region sz 8 a) (Region d r.size) zf.body (.idx 3) [.idx 11]
      (fun s => s.regs.rdi.toBitVec + 24 = d ∧ s.regs.rdi.toBitVec + 8 = sz ∧
        ByteArray.At s.regs.rdi.toBitVec r s.dmem ∧
        (Eq (r.data.toList.At (s.regs.rdi.toBitVec + 24)) ⋆ F) s.dmem)
      (fun _ s s' => KeepsOut (Region d r.size) s s' ∧ s'.regs.rax = s.regs.rdi ∧
        s'.regs.rdi = s.regs.rdi ∧
        (Eq ((if r.size = 0 then r.data.toList else 0 :: r.data.toList.drop 1).At
          (s.regs.rdi.toBitVec + 24)) ⋆ F) s'.dmem) := by
  asm_exec
  have hsz : r.size ≠ 0 := fun h => hb₁ (by simp [h])
  have h0 : Int.toBytes 1 0 = [0] := rfl
  simpa [hsz, h0] using h_pre₄

open scoped AsmExtern.InPlace

/-! Rearrangements of the entry memory. -/

theorem sep_rc {A B C D E X : Mem 64 → Prop} {m : Mem 64} (h : m =⋆ A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ X))))) :
    m =⋆ E ⋆ (A ⋆ (B ⋆ (C ⋆ (D ⋆ X)))) := by
  have e : (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ X))))) = (E ⋆ (A ⋆ (B ⋆ (C ⋆ (D ⋆ X))))) := by ac_rfl
  exact e ▸ h

theorem sep_data {A B C D E X W : Mem 64 → Prop} {m : Mem 64}
    (h : m =⋆ A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ (X ⋆ W)))))) : m =⋆ X ⋆ (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ W))))) := by
  have e : (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ (X ⋆ W)))))) = (X ⋆ (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ W)))))) := by
    ac_rfl
  exact e ▸ h

theorem sep_last {A B C D E X W : Mem 64 → Prop} {m : Mem 64}
    (h : m =⋆ X ⋆ (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ W)))))) : ∃ m', W m' ∧ Part m' m := by
  have e : (X ⋆ (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ W)))))) = ((X ⋆ (A ⋆ (B ⋆ (C ⋆ (D ⋆ E))))) ⋆ W) := by
    ac_rfl
  exact Part.right (e ▸ h)

/-- Offsets below `2 ^ 64` that differ give different addresses. -/
theorem off_ne (p : BitVec 64) {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : a ≠ b) :
    p + BitVec.ofNat 64 a ≠ p + BitVec.ofNat 64 b := by
  intro e
  have e' := congrArg (fun x => (x - p).toNat) e
  simp only [BitVec.add_comm p, BitVec.add_sub_cancel, BitVec.toNat_ofNat] at e'
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at e'
  exact h e'

theorem sep_owned {A B C D E X W : Mem 64 → Prop} {m : Mem 64}
    (h : m =⋆ A ⋆ (X ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ W)))))) : m =⋆ A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ (X ⋆ W))))) := by
  have e : (A ⋆ (X ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ W)))))) = (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ (X ⋆ W)))))) := by
    ac_rfl
  exact e ▸ h

theorem zeroFirst_size (r : ByteArray) : (zeroFirst.proto r).size = r.size := by
  obtain ⟨d⟩ := r
  show (d.set! 0 0).size = d.size
  simp

theorem zeroFirst_data (r : ByteArray) :
    (zeroFirst.proto r).data.toList =
      if r.size = 0 then r.data.toList else 0 :: r.data.toList.drop 1 := by
  obtain ⟨⟨l⟩⟩ := r
  cases l <;> simp [zeroFirst.proto, ByteArray.size]

/-- **`zeroFirst` updates its argument in place**, or leaves for the fallback with the call
intact. -/
theorem zf_implements :
    ImplementsInPlace zf.prog "zeroFirst" "asm_extern__fallback_AsmExternTests_InPlace_zeroFirst"
      [] zeroFirst.proto := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  rintro inst hal fb hfb fa R ra sa hsa t g ⟨ht, -⟩
  obtain ⟨v, r⟩ := g
  have h1 : zf.prog.toExecutable.addrOf 1 = inst.start := by
    rw [addrOf_succ_label (k := 0) rfl, Kraken.Executable.addrOf_zero]; rfl
  rw [Profile.entry_pc rfl (by decide), ← h1]
  have hm := sep_rc ht.2.2
  refine guard_step (k := 1) rfl hm (fun i hi => .inl (mem_of_sep_bytes hm
    (by rw [Int.toBytes_length]; exact hi))) ?_
  intro s hregs hzmms hdf hdmem hzf
  refine .step _ _ (jcc_step (k := 2) (j := 7) rfl (by decide) (Q := Eventually _ _) ?_ ?_)
    (fun _ h => h)
  · -- the count is not 1: to the stub, and out to the fallback with the call intact
    intro hnz
    have hv : v ≠ 1 := fun e => by simp [CondCode.interp, hzf.mpr e] at hnz
    rw [← addrOf_succ_label (k := 7) rfl]
    refine .step _ _ (jmpExt_step (k := 8) rfl (by decide) (Q := fun st => st = ⟨s, fb⟩) rfl) ?_
    rintro _ rfl
    refine .done _ (.inr ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩)
    · obtain ⟨ha, hd, hm⟩ := ht
      exact ⟨by simpa [EntryAligned, hregs] using ha, hdf.trans hd, hdmem ▸ by simpa [hregs] using hm⟩
    · simp [hregs]
    · simp [SysV.SavedRegs, hregs]
    · simp [argRegs, hregs]
    · simp [xmmArgs, xmmOf, hzmms]
    · rw [hdmem]; exact Outside.refl _ _
  · intro hz
    have hv : v = 1 := hzf.mp (by simpa [CondCode.interp] using hz)
    subst hv
    obtain ⟨-, htdf, hmt⟩ := ht
    simp only [InPlaceFrame, ↓reduceIte] at hmt
    have hD := sep_data hmt
    obtain ⟨mW, ⟨-, hSz, -⟩, hpW⟩ := sep_last hD
    have hb := hSz.1
    obtain ⟨-, -, hn⟩ := hb
    change _ + (24 + _) ≤ 2 ^ 47 at hn
    have hT24 : (t.regs.rdi.toBitVec + 24).toNat = t.regs.rdi.toBitVec.toNat + 24 := by
      rw [BitVec.toNat_add, show (24 : BitVec 64).toNat = 24 from rfl]; lia
    have hBA : ByteArray.At t.regs.rdi.toBitVec r t.dmem :=
      SizeAt.byteArray_at hSz hpW (by
        have := bytesAt_of_sep hD (by rw [hT24]; simp; lia)
        rw [hT24] at this; exact this)
    -- the spans of the block are inside the body spans
    have hrdS : ∀ a, Region (t.regs.rdi.toBitVec + 8) 8 a → (bodySpans 0 t (1, r)).1 a := by
      rintro a ⟨i, hi, rfl⟩
      obtain ⟨Rs, hRs⟩ := hBA.size_sep
      refine ⟨mem_of_sep_bytes hRs (by rw [Int.toBytes_length]; exact hi), ?_⟩
      rintro ⟨j, hj, e⟩
      rw [BitVec.add_assoc, show (8 : BitVec 64) = .ofNat 64 8 from rfl, ← BitVec.ofNat_add] at e
      exact off_ne _ (by lia) (by lia) (by lia) e
    have hwrS : ∀ a, Region (t.regs.rdi.toBitVec + 24) r.size a → (bodySpans 0 t (1, r)).2 a := by
      rintro a ⟨i, hi, rfl⟩
      refine ⟨.inr ⟨rfl, i, hi, rfl⟩, ?_⟩
      rintro ⟨j, hj, e⟩
      rw [BitVec.add_assoc, show (24 : BitVec 64) = .ofNat 64 24 from rfl, ← BitVec.ofNat_add] at e
      exact off_ne _ (by lia) (by lia) (by lia) e
    have hj8 : zf.prog[8]? =
        some (.instr (jmpInstr "asm_extern__fallback_AsmExternTests_InPlace_zeroFirst")) := rfl
    letI : Kraken.WellFormedLayout zf.body := setLayout zf.prog 8 (jmpInstr ".Lfallback") _ hj8
    have hrun := (zf_body (t.regs.rdi.toBitVec + 24)
      (t.regs.rdi.toBitVec + 8) r _).run s
      ⟨by rw [hregs], by rw [hregs], by rw [hregs, hdmem]; exact hBA, by rw [hregs, hdmem]; exact hD⟩
    rw [show (Loc.idx 3).index zf.body = 3 from rfl, setLayout_addrOf] at hrun
    have hrun' := (bridge [("asm_extern__fallback_AsmExternTests_InPlace_zeroFirst", fb)] (m := 7)
      hj8 (by decide)
      (addrOf_succ_label (k := 7) rfl).symm (by decide) hrun).checkedSWith_of
      (sp := stepSpans 0 t (1, r))
      (fun _ a h => ⟨hrdS a h, fun ⟨_, hi, _⟩ => absurd hi (Nat.not_lt_zero _)⟩)
      (fun _ a h => ⟨hwrS a h, fun ⟨_, hi, _⟩ => absurd hi (Nat.not_lt_zero _)⟩)
    refine eventually_trans _ _ _ _ hrun' ?_
    rintro ⟨st, pc⟩ ⟨e, he, hpc, hko, hrax, hrdi, hst⟩
    simp only [List.mem_singleton] at he
    subst he
    simp only [Exit.At, setLayout_addrOf] at hpc
    subst hpc
    obtain ⟨hsp, hsaved, hdf', hout⟩ := hko
    dsimp only at hsp hsaved hdf' hout hrax hrdi hst
    rw [hregs] at hsp hrax hrdi hst
    have hnb : (if r.size = 0 then r.data.toList else 0 :: r.data.toList.drop 1) =
        (zeroFirst.proto r).data.toList := (zeroFirst_data r).symm
    rw [hnb] at hst
    have hret : st.dmem =⋆ RetCell ra st.regs.rsp.toBitVec ⋆
        (Eq ((zeroFirst.proto r).data.toList.At (t.regs.rdi.toBitVec + 24)) ⋆
          (Reserve 0 t.regs.rsp.toBitVec ⋆ (Consts zf.prog ⋆ (StackArgs sa t.regs.rsp.toBitVec ⋆
            (RcCell t.regs.rdi.toBitVec 1 ⋆ WithPre R fun m => SizeAt t.regs.rdi.toBitVec r m ∧
              SysVFn.Pre ByteArray (restArgs t sa) m))))) := by
      rw [hsp, Std.ExtHashMap.sep_comm_l]; exact hst
    refine .step _ _ (retWith_step (k := 11) rfl hret ?_ (Q := fun u => u = _) rfl) ?_
    · intro i hi
      refine .inl ⟨⟨by rw [hsp]; exact mem_of_sep_bytes hmt (by rw [Int.toBytes_length]; exact hi),
        ?_⟩, fun ⟨_, hj, _⟩ => absurd hj (Nat.not_lt_zero _)⟩
      rintro ⟨j, hj, e⟩
      rw [hsp] at e
      exact sep_bytes_ne hm (by rw [Int.toBytes_length]; exact hj)
        (by rw [Int.toBytes_length]; exact hi) e.symm
    rintro _ rfl
    refine .done _ (.inl ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩)
    · simp [Reg64s.set64, hrax]
    · rw [← hdmem]; exact Outside.mono hwrS hout
    · refine ⟨by simp [Reg64s.set64, Reg64s.get64, hsp], hdf'.trans (hdf.trans htdf), ?_, ?_⟩
      · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hsaved
        rw [hregs] at h1 h2 h3 h4 h5 h6
        exact ⟨h1, h2, h3, h4, h5, h6⟩
      · have hret' := hret
        rw [hsp] at hret'
        have hl : (zeroFirst.proto r).data.toList.length = r.size := by
          rw [Array.length_toList, ByteArray.size_data, zeroFirst_size]
        open Std.ExtHashMap in
        exact sep_owned (sep_mono (fun _ h => ⟨_, Int.toBytes_length _ _, h⟩)
          (fun _ h => sep_mono (fun _ h => ⟨_, hl, h⟩)
            (fun _ h => sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ h => h)
              (fun _ h => sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ h => h)
                (fun _ (h : WithPre R _ _) => h.1) h) h) h) h) h) hret')
    · rw [InPlace.spec_ret]
      have hrax' : ({ st with regs := st.regs.set64 .rsp (st.regs.get64 .rsp + 8) } :
          MachineData).regs.rax.toBitVec = t.regs.rdi.toBitVec := by
        simp [Reg64s.set64, hrax]
      rw [hrax']
      obtain ⟨mW', ⟨-, hSz', -⟩, hpW'⟩ := sep_last hst
      refine SizeAt.byteArray_at (m' := mW') ⟨?_, ?_⟩ hpW' ?_
      · rw [zeroFirst_size]; exact hSz'.1
      · rw [zeroFirst_size]; exact hSz'.2
      · have := bytesAt_of_sep hst (by rw [hT24]; simp [zeroFirst_size]; lia)
        rw [hT24] at this; exact this


/-- The certificate. -/
theorem zf_certified :
    CertifiedInPlace zf.prog "zeroFirst" "asm_extern__fallback_AsmExternTests_InPlace_zeroFirst"
      zeroFirst.proto 0 0 [] :=
  ⟨zf_implements, zf_admits, by decide +kernel⟩

/-- `zeroFirst`, implemented by `zf.prog`. -/
@[asm_extern zf_implements] def zeroFirst := zeroFirst.proto

/-- The first-exit theorem for `zeroFirst`: the guard's step may read the count; every later step
is checked against `stepSpans`, which exclude it. -/
theorem zf_firstExit [L : Kraken.WellFormedLayout zf.prog] (hal : ConstsAligned zf.prog)
    (fb : Int64) (hfb : ¬ Kraken.Program.ContainsAddr zf.prog fb) (R : Mem 64 → Prop) (ra : Int64)
    (hra : ¬ Kraken.Program.ContainsAddr zf.prog ra) (t : MachineData) (g : Int32 × ByteArray)
    (ht : PreInPlace 0 zf.prog R ByteArray [] ra t g) :
    step1CWith [("asm_extern__fallback_AsmExternTests_InPlace_zeroFirst", fb)] (guardSpans 0 t g).1 (guardSpans 0 t g).2
      zf.prog.toExecutable ⟨t, L.start⟩
      (FirstExit zf.prog.toExecutable [("asm_extern__fallback_AsmExternTests_InPlace_zeroFirst", fb)]
        (stepSpans 0 t g) ra fb (RetInPlace 0 zf.prog R zeroFirst.proto [] ra t g)
        (Intact 0 (InPlaceFrame zf.prog R ByteArray [] t g) ra t)) :=
  zf_certified.firstExit hal fb hfb 0 R ra hra [] rfl t g ht trivial

/-- The stack-frame theorem for `zeroFirst`, with the stub at index 8. -/
example [L : Kraken.WellFormedLayout zf.prog] (hal : ConstsAligned zf.prog)
    (fb : Int64) (hfb : ¬ Kraken.Program.ContainsAddr zf.prog fb) (R : Mem 64 → Prop) (ra : Int64)
    (hra : ¬ Kraken.Program.ContainsAddr zf.prog ra) (t : MachineData) (g : Int32 × ByteArray)
    (ht : PreInPlace 0 zf.prog R ByteArray [] ra t g) :=
  zf_certified.firstReturn hal fb hfb 0 R ra hra [] rfl t g ht trivial (js := 8) rfl

/-! The theorems use only the standard axioms. -/

/-- info: 'AsmExternTests.InPlace.zf_implements' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms zf_implements

/-- info: 'AsmExtern.CertifiedInPlace.firstExit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CertifiedInPlace.firstExit

/-! ## Accesses to the count that the profile admits and the spans exclude -/

/-- A second read of the count, as a branch back to the guard would make: the guard, run as a
later step, is not a checked body step. -/
example [Kraken.WellFormedLayout zf.prog] {ext : List (Kraken.Label × Int64)} {d : Nat}
    {t s : MachineData} {g : Int32 × ByteArray} {Q : MachineState → Prop}
    (hs : s.regs.rdi = t.regs.rdi) :
    ¬ step1CWith ext (bodySpans d t g).1 (bodySpans d t g).2 zf.prog.toExecutable
      ⟨s, zf.prog.toExecutable.addrOf 1⟩ Q :=
  guard_not_body rfl hs

/-- A routine that the profile admits and whose body touches the count: a read through a copy
of the pointer (index 4), a store through it (5), a read through an index register (6), and a
read through `rdi` after it changed (8). -/
def bad.prog : Program := ⸨prog|
zeroFirst:
  cmpl $1, (%rdi)
  jne .Lfallback
  movq %rdi, %rcx
  movl (%rcx), %eax
  movb $0, 3(%rcx)
  movl (%rdx,%rdi,1), %eax
  subq $8, %rdi
  movl 8(%rdi), %eax
  addq $8, %rdi
  movq %rdi, %rax
  jmp .Ldone
.Lfallback:
  jmp asm_extern__fallback_AsmExternTests_InPlace_zeroFirst
.Ldone:
  ret⸩

theorem bad_admits :
    Profile.admitsInPlace bad.prog "zeroFirst"
      "asm_extern__fallback_AsmExternTests_InPlace_zeroFirst" .rdi [] = true := by
  decide +kernel

set_option hygiene false in
/-- The step at index `k` of `bad.prog`, to the instruction's tree. -/
local macro "bad_step" k:num : tactic => `(tactic| (
  unfold step1CWith
  rw [stepWith_eq_tree _ (k := $k) rfl]
  letI : Kraken.Labels := bad.prog.toExecutable.labelsWith ext
  simp only [Profile.tree, Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp,
    checked_exec]))

section
variable [Kraken.WellFormedLayout bad.prog] {ext : List (Kraken.Label × Int64)} {d : Nat}
  {t s : MachineData} {g : Int32 × ByteArray} {Q : MachineState → Prop}

example (hs : s.regs.rcx = t.regs.rdi) :
    ¬ step1CWith ext (bodySpans d t g).1 (bodySpans d t g).2 bad.prog.toExecutable
      ⟨s, bad.prog.toExecutable.addrOf 4⟩ Q := by
  bad_step 4
  refine body_load_rc (i := 0) (by decide) ⟨0, by decide, ?_⟩
  simp [AddrExpr.interp, ConstExpr.interp!, BitVec.toAddressSize, BitVec.signed, BitVec.take]
  show s.regs.rcx.toBitVec = _
  rw [hs]

example (hs : s.regs.rcx = t.regs.rdi) :
    ¬ step1CWith ext (bodySpans d t g).1 (bodySpans d t g).2 bad.prog.toExecutable
      ⟨s, bad.prog.toExecutable.addrOf 5⟩ Q := by
  bad_step 5
  simp only [MachineData.set]
  refine body_store_rc (i := 0) (by decide) ⟨3, by decide, ?_⟩
  simp [AddrExpr.interp, ConstExpr.interp!, BitVec.toAddressSize, BitVec.signed, BitVec.take]
  show BitVec.ofInt 64 (s.regs.rcx.toBitVec.toInt + 3) = _
  rw [BitVec.ofInt_add, BitVec.ofInt_toInt, hs]
  rfl

example (hs : s.regs.rdx = 0) (hs' : s.regs.rdi = t.regs.rdi) :
    ¬ step1CWith ext (bodySpans d t g).1 (bodySpans d t g).2 bad.prog.toExecutable
      ⟨s, bad.prog.toExecutable.addrOf 6⟩ Q := by
  bad_step 6
  refine body_load_rc (i := 0) (by decide) ⟨0, by decide, ?_⟩
  simp [AddrExpr.interp, ConstExpr.interp!, BitVec.toAddressSize, BitVec.signed, BitVec.take]
  show BitVec.ofInt 64 (s.regs.rdx.toBitVec.toInt + s.regs.rdi.toBitVec.toInt) = _
  rw [hs, hs']
  simp

example (hs : s.regs.rdi.toBitVec = t.regs.rdi.toBitVec - 8) :
    ¬ step1CWith ext (bodySpans d t g).1 (bodySpans d t g).2 bad.prog.toExecutable
      ⟨s, bad.prog.toExecutable.addrOf 8⟩ Q := by
  bad_step 8
  refine body_load_rc (i := 0) (by decide) ⟨0, by decide, ?_⟩
  simp [AddrExpr.interp, ConstExpr.interp!, BitVec.toAddressSize, BitVec.signed, BitVec.take]
  show BitVec.ofInt 64 (s.regs.rdi.toBitVec.toInt + 8) = _
  rw [BitVec.ofInt_add, BitVec.ofInt_toInt, hs, show BitVec.ofInt 64 8 = 8 from rfl,
    BitVec.sub_add_cancel]
end

end AsmExternTests.InPlace
