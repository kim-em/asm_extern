/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExternTests.Limbs

open Kraken.X64 Kraken.X64.Stack Kraken.Stack AsmExtern AsmExternTests.Limbs

public section

namespace AsmExternTests.SubN

/-! ## The prototype -/

/-- `r` holds `n + 1` limbs, `n = r.size / 8 - 1`; the result holds `x - y - [bin ≠ 0]` modulo
`2 ^ (64 n)`, over the low `n` limbs of `x` and `y` (zero past their ends), in limbs `0` to
`n - 1`, and the borrow out (1 if `x < y + [bin ≠ 0]`, else 0) in limb `n`. As for `addN`, the
prototype works on a copy of `r`, so a test can tell the two paths apart by the result's address. -/
def subN.proto (r : ByteArray) (x y : @& ByteArray) (bin : UInt64) : ByteArray :=
  go subLimb x y (r.size / 8 - 1) 0 (bin != 0) (r.extract 0 r.size)

/-! ## The routine -/

/-- `subN`. The guard and three size checks, each of which leaves for the stub
`.Lfallback: jmp asm_extern__fallback_AsmExternTests_SubN_subN` with the arguments as they came;
then the object pointer saved on the stack (the routine's stack budget is 8), the limb loop with
the borrow kept in `r9` between iterations, the borrow limb, and `rax` restored from the stack.
The program is that of `addN` with `sbbq` in place of `adcq` in the loop. -/
def sn.prog : Program := ⸨prog|
subN:
  cmpl $1, (%rdi)
  jne .Lfallback
  movq 8(%rdi), %rax
  testq $7, %rax
  jne .Lfallback
  subq $8, %rax
  jb .Lfallback
  cmpq %rax, 8(%rsi)
  jb .Lfallback
  cmpq %rax, 8(%rdx)
  jb .Lfallback
  pushq %rdi
  movq %rax, %r11
  xorl %r10d, %r10d
  movq %rcx, %r9
  leaq 24(%rdi), %rcx
.Lloop:
  cmpq %r11, %r10
  je .Ldone
  negq %r9
  movq 24(%rsi,%r10), %rax
  movq 24(%rdx,%r10), %r8
  sbbq %r8, %rax
  movq %rax, (%rcx,%r10)
  movl $0, %r9d
  adcq $0, %r9
  addq $8, %r10
  jmp .Lloop
.Lfallback:
  jmp asm_extern__fallback_AsmExternTests_SubN_subN
.Ldone:
  negq %r9
  movl $0, %eax
  adcq $0, %rax
  movq %rax, (%rcx,%r10)
  popq %rax
  ret⸩

theorem sn_admits :
    Profile.admitsInPlace sn.prog "subN" "asm_extern__fallback_AsmExternTests_SubN_subN" .rdi [] 8
      = true := by
  decide +kernel

/-- The program of the body: the stub's jump made a jump to its own label `.Lfallback`. -/
abbrev sn.body : Program := sn.prog.set 30 (.instr (jmpInstr ".Lfallback"))

/-! ## The blocks of the body -/

/-- The size checks, from index 3 to the `push`: each failed check reaches `.Lfallback` with the
argument registers, the frame and memory unchanged. -/
theorem sn_checks [Kraken.WellFormedLayout sn.body] (p px py : BitVec 64) (r x y : ByteArray) :
    BlockC (rdS p px py x y) (wrS p r) sn.body (.idx 3) [.label ".Lfallback", .idx 12]
      (fun s => s.regs.rdi.toBitVec = p ∧ s.regs.rsi.toBitVec = px ∧ s.regs.rdx.toBitVec = py ∧
        ByteArray.At s.regs.rdi.toBitVec r s.dmem ∧ ByteArray.At s.regs.rsi.toBitVec x s.dmem ∧
        ByteArray.At s.regs.rdx.toBitVec y s.dmem)
      (fun e s s' => s'.regs.rdi = s.regs.rdi ∧ s'.regs.rsi = s.regs.rsi ∧
        s'.regs.rdx = s.regs.rdx ∧ s'.regs.rcx = s.regs.rcx ∧ s'.regs.r8 = s.regs.r8 ∧
        s'.regs.r9 = s.regs.r9 ∧ s'.regs.rsp = s.regs.rsp ∧ SysV.SavedRegs s s' ∧
        s'.zmms = s.zmms ∧ s'.df = s.df ∧ s'.dmem = s.dmem ∧
        (e = .idx 12 → s'.regs.rax.toNat + 8 = r.size ∧ r.size % 8 = 0 ∧
          s'.regs.rax.toNat ≤ x.size ∧ s'.regs.rax.toNat ≤ y.size)) := by
  asm_exec
  case span => exact span_of (fun _ h => .inl (.inl h)) (span_size h_pre₁)
  case span => exact span_of (fun _ h => .inl (.inr (.inl h))) (span_size h_pre₂)
  case span => exact span_of (fun _ h => .inl (.inr (.inr (.inl h)))) (span_size h_pre₃)
  exact mod8_of_and (Classical.not_not.mp hb₁)

/-! ### The loop -/

/-- One iteration of the loop: limb `i` of the difference stored, and the borrow out of it in `r9`. -/
theorem sn_iter [Kraken.WellFormedLayout sn.body] (p px py d : BitVec 64) (x y : ByteArray) (n : Nat)
    (c₀ : Bool) (rb : List UInt8) (F : Mem 64 → Prop) (hrb : rb.length = 8 * (n + 1))
    (hx : 8 * n ≤ x.size) (hy : 8 * n ≤ y.size)
    (hdx : ∀ a, Foot px x a → ¬ Region d (8 * (n + 1)) a)
    (hdy : ∀ a, Foot py y a → ¬ Region d (8 * (n + 1)) a) :
    BlockC (rdS p px py x y) (Region d (8 * (n + 1))) sn.body ".Lloop"
      [.label ".Lloop", .label ".Ldone"] (LoopInv subLimb d px py x y n c₀ rb F)
      (fun e s s' => KeepsOut (Region d (8 * (n + 1))) s s' ∧
        (e = ".Lloop" → LoopInv subLimb d px py x y n c₀ rb F s' ∧
          8 * n - s'.regs.r10.toNat < 8 * n - s.regs.r10.toNat ∧ () = ()) ∧
        (e ≠ ".Lloop" → LoopInv subLimb d px py x y n c₀ rb F s' ∧ s'.regs.r10.toNat = 8 * n)) := by
  unfold LoopInv
  asm_exec
  all_goals
    have hi : s.regs.r10.toNat + 8 ≤ 8 * n := by
      have : s.regs.r10.toBitVec ≠ s.regs.r11.toBitVec := fun e => hb₁ (by
        first | simp [v, e] | simp [e])
      asm_lia
  case span =>
    exact span_of (fun _ h => .inl (.inr (.inr (.inr (.inl h))))) (span_limb h_pre₂ (by lia))
  case span =>
    exact span_of (fun _ h => .inl (.inr (.inr (.inr (.inr h))))) (span_limb h_pre₃ (by lia))
  case bound =>
    rw [length_upTo, hrb]
    lia
  all_goals
    have h1 : ({ toBitVec := r10₁ } : UInt64).toNat = s.regs.r10.toNat + 8 := by
      rw [hr10₁]; change (8#64 + s.regs.r10.toBitVec).toNat = _; asm_lia
    have hk : s.regs.r10.toNat = 8 * (s.regs.r10.toNat / 8) := by lia
    have hk1 : (s.regs.r10.toNat + 8) / 8 = s.regs.r10.toNat / 8 + 1 := by lia
    have hc : (s.regs.r9.toBitVec != 0#64) = (upTo subLimb x y c₀ (s.regs.r10.toNat / 8)).2 := by
      rw [bne_toBitVec, h_pre₉]
    try rw [h1]
  · simp only [List.length_append, length_upTo, List.length_drop, hrb]; lia
  · rw [limb_toBitVec' x hk, limb_toBitVec' y hk, hc, stored_flag, hk1]
    simp only [upTo, UInt64.toNat_toBitVec]
    rw [subLimb_borrow]
  · exact h_pre₁₀.outside h_out (h_pre₂ ▸ hdx)
  · exact h_pre₁₁.outside h_out (h_pre₃ ▸ hdy)
  · simp only [UInt64.toNat_toBitVec] at h_pre₁₂
    rw [limb_toBitVec' x hk, limb_toBitVec' y hk, hc, ← subLimb_toBitVec, ← leBytes_eq,
      splice _ _ _ (by rw [length_upTo]; lia)] at h_pre₁₂
    rw [hk1, ← List.drop_drop]
    simp only [upTo]
    exact h_pre₁₂

/-- The setup, from after the `push` to the loop head: `r11 = n` limbs before the last, `r10 = 0`,
the borrow `bin` in `r9`, and the data pointer `p + 24` in `rcx`. -/
theorem sn_setup [Kraken.WellFormedLayout sn.body] (p px py : BitVec 64) (x y : ByteArray)
    (n : Nat) (bin : UInt64) (rb : List UInt8) (F : Mem 64 → Prop) (hrb : rb.length = 8 * (n + 1)) :
    BlockC (rdS p px py x y) (Region (p + 24) (8 * (n + 1))) sn.body (.idx 13) [.label ".Lloop"]
      (fun s => s.regs.rdi.toBitVec = p ∧ s.regs.rsi.toBitVec = px ∧ s.regs.rdx.toBitVec = py ∧
        s.regs.rcx = bin ∧ s.regs.rax.toNat = 8 * n ∧ p.toNat + 24 + 8 * (n + 1) ≤ 2 ^ 47 ∧
        ByteArray.At s.regs.rsi.toBitVec x s.dmem ∧ ByteArray.At s.regs.rdx.toBitVec y s.dmem ∧
        (Eq (rb.At (p + 24)) ⋆ F) s.dmem)
      (fun _ s s' => KeepsOut (Region (p + 24) (8 * (n + 1))) s s' ∧
        LoopInv subLimb (p + 24) px py x y n (bin != 0) rb F s') := by
  unfold LoopInv
  asm_exec
  all_goals
    subst hv
    have h0 : ({ toBitVec := BitVec.setWidth 64 0#32 } : UInt64).toNat = 0 := rfl
    simp only [h0, Nat.zero_div, upTo, List.nil_append, List.drop_zero]
  · exact hrb
  · rw [← h_pre₄]
  · rw [h_pre₁]; exact h_pre₉

/-- The tail, from `.Ldone` to the `pop`: the borrow out of the last limb stored as limb `n`. -/
theorem sn_tail [Kraken.WellFormedLayout sn.body] (p px py d : BitVec 64) (x y : ByteArray)
    (n : Nat) (c₀ : Bool) (rb : List UInt8) (F : Mem 64 → Prop) :
    BlockC (rdS p px py x y) (Region d (8 * (n + 1))) sn.body ".Ldone" [.idx 36]
      (fun s => s.regs.rcx.toBitVec = d ∧ s.regs.r10.toNat = 8 * n ∧
        s.regs.rcx.toBitVec.toNat + 8 * (n + 1) ≤ 2 ^ 47 ∧
        ((upTo subLimb x y c₀ n).1 ++ rb.drop (8 * n)).length = 8 * (n + 1) ∧
        ((s.regs.r9 != 0) = (upTo subLimb x y c₀ n).2) ∧
        (Eq (((upTo subLimb x y c₀ n).1 ++ rb.drop (8 * n)).At s.regs.rcx.toBitVec) ⋆ F) s.dmem)
      (fun _ s s' => KeepsOut (Region d (8 * (n + 1))) s s' ∧
        (Eq (((upTo subLimb x y c₀ n).1 ++ leBytes 8 (upTo subLimb x y c₀ n).2.toUInt64).At d) ⋆ F)
          s'.dmem) := by
  asm_exec
  all_goals simp only [List.length_append, length_upTo, List.length_drop] at h_pre₄
  case bound =>
    rw [length_upTo]
    lia
  have hc : (s.regs.r9.toBitVec != 0#64) = (upTo subLimb x y c₀ n).2 := by rw [bne_toBitVec, h_pre₅]
  have hb : ∀ c : Bool, 0#64 + BitVec.ofNat 64 c.toNat = c.toUInt64.toBitVec := by
    intro c; cases c <;> rfl
  simp only [UInt64.toNat_toBitVec, h_pre₂] at h_pre₆
  rw [hc, hb, ← leBytes_eq, splice _ _ _ (length_upTo _ _ _ _ _),
    List.drop_eq_nil_of_le (by simp; lia), List.append_nil, h_pre₁] at h_pre₆
  exact h_pre₆

/-! ## The `push` and the `pop` -/

theorem sn_push [Kraken.WellFormedLayout sn.prog] {ext : List (Kraken.Label × Int64)}
    {rd wr : BitVec 64 → Prop} {s : MachineData} {bs : List UInt8} {R : Mem 64 → Prop}
    (hm : s.dmem =⋆ Eq (bs.At (s.regs.rsp.toBitVec - 8)) ⋆ R) (hl : bs.length = 8)
    (hwr : ∀ i < 8, wr (s.regs.rsp.toBitVec - 8 + .ofNat 64 i)) {Q : MachineState → Prop}
    (h : Q ⟨{ s with
        regs := s.regs.set64 .rsp (s.regs.rsp.toBitVec - 8)
        dmem := Mem.storeInt s.dmem (s.regs.rsp.toBitVec - 8) 8 s.regs.rdi.toBitVec.toInt },
      sn.prog.toExecutable.addrOf (12 + 1)⟩) :
    step1CWith ext rd wr sn.prog.toExecutable ⟨s, sn.prog.toExecutable.addrOf 12⟩ Q := by
  unfold step1CWith
  rw [stepWith_eq_tree _ (k := 12) rfl]
  letI : Kraken.Labels := sn.prog.toExecutable.labelsWith ext
  simp only [Profile.tree, Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp,
    checked_exec]
  have hl' := Mem.loadInt_sep _ _ 8 _ _ hm hl (by decide)
  have ha : s.regs.get64 Reg64.rsp - Width.W64.bytesv = s.regs.rsp.toBitVec - 8 := rfl
  rw [ha, checked_store (s := { s with regs := s.regs.set64 Reg64.rsp (s.regs.rsp.toBitVec - 8) }) (w := .W64) hl']
  refine ⟨hwr, ?_⟩
  rw [checked_done]
  have h1 : s.regs.get (⸨reg| %rdi ⸩) = s.regs.rdi.toBitVec := by
    simp [Reg64s.get, Reg64s.get64, Reg.base, Reg.offset, BitVec.take, BitVec.drop]
  have h2 : Width.W64.bytes = 8 := by rfl
  simp only [h1, h2]
  exact h

theorem sn_pop [Kraken.WellFormedLayout sn.prog] {ext : List (Kraken.Label × Int64)}
    {rd wr : BitVec 64 → Prop} {s : MachineData} {bs : List UInt8} {R : Mem 64 → Prop}
    (hm : s.dmem =⋆ Eq (bs.At s.regs.rsp.toBitVec) ⋆ R) (hl : bs.length = 8)
    (hrd : ∀ i < 8, rd (s.regs.rsp.toBitVec + .ofNat 64 i) ∨ wr (s.regs.rsp.toBitVec + .ofNat 64 i))
    {Q : MachineState → Prop}
    (h : Q ⟨({ s with regs := s.regs.set64 .rsp (s.regs.rsp.toBitVec + 8) }).setReg
        (⸨reg| %rax ⸩) (BitVec.ofInt 64 (Int.ofBytes bs)), sn.prog.toExecutable.addrOf (36 + 1)⟩) :
    step1CWith ext rd wr sn.prog.toExecutable ⟨s, sn.prog.toExecutable.addrOf 36⟩ Q := by
  unfold step1CWith
  rw [stepWith_eq_tree _ (k := 36) rfl]
  letI : Kraken.Labels := sn.prog.toExecutable.labelsWith ext
  simp only [Profile.tree, Instr.interp, Operation.interp, checked_exec]
  have hl' := Mem.loadInt_sep _ _ 8 _ _ hm hl (by decide)
  have ha : s.regs.get64 Reg64.rsp = s.regs.rsp.toBitVec := rfl
  rw [ha, checked_load (w := .W64) hl']
  refine ⟨hrd, ?_⟩
  simp only [MachineData.set, checked_done]
  exact h

open scoped AsmExtern.InPlace

theorem sn_implements :
    ImplementsInPlace sn.prog "subN" "asm_extern__fallback_AsmExternTests_SubN_subN"
      [] subN.proto 8 := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  rintro inst hal fb hfb fa R ra sa hsa t g ⟨ht, -⟩
  obtain ⟨v, r⟩ := g
  have h1 : sn.prog.toExecutable.addrOf 1 = inst.start := by
    rw [addrOf_succ_label (k := 0) rfl, Kraken.Executable.addrOf_zero]; rfl
  rw [Profile.entry_pc rfl (by decide), ← h1]
  have hm := sep_rc ht.2.2
  refine guard_step (k := 1) rfl hm (fun i hi => .inl (mem_of_sep_bytes hm
    (by rw [Int.toBytes_length]; exact hi))) ?_
  intro s hregs hzmms hdf hdmem hzf
  refine .step _ _ (jcc_step (k := 2) (j := 29) rfl (by decide) (Q := Eventually _ _) ?_ ?_)
    (fun _ h => h)
  · intro hnz
    have hv : v ≠ 1 := fun e => by simp [CondCode.interp, hzf.mpr e] at hnz
    rw [← addrOf_succ_label (k := 29) rfl]
    refine .step _ _ (jmpExt_step (k := 30) rfl (by decide) (Q := fun st => st = ⟨s, fb⟩) rfl) ?_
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
    have hcall := ht
    obtain ⟨hal', htdf, hmt⟩ := ht
    simp only [InPlaceFrame, ↓reduceIte] at hmt
    have hE := sep_entry hmt
    obtain ⟨mD, m1, hmD, h1', pD, p1, dD⟩ := sep_disj hE
    obtain ⟨mS, m2, hmS, h2', pS, p2, dS⟩ := sep_disj h1'
    obtain ⟨mK, m3, hmK, h3', pK, p3, dK⟩ := sep_disj h2'
    obtain ⟨mC, m4, -, h4', -, p4, -⟩ := sep_disj h3'
    obtain ⟨mA, m5, -, h5', -, p5, -⟩ := sep_disj h4'
    obtain ⟨mRc, mW, hmRc, hmW, pRc, pW, dRc⟩ := sep_disj h5'
    obtain ⟨hR, hSz, ⟨x, hx⟩, ⟨y, hy⟩, -⟩ := hmW
    have hx : ByteArray.At t.regs.rsi.toBitVec x mW := hx
    have hy : ByteArray.At t.regs.rdx.toBitVec y mW := hy
    have pW1 : Part mW m1 := pW.trans (p5.trans (p4.trans (p3.trans p2)))
    have pW2 : Part mW m2 := pW.trans (p5.trans (p4.trans p3))
    have pRc1 : Part mRc m1 := pRc.trans (p5.trans (p4.trans (p3.trans p2)))
    have pRc2 : Part mRc m2 := pRc.trans (p5.trans (p4.trans p3))
    have pRc3 : Part mRc m3 := pRc.trans (p5.trans p4)
    have pWt : Part mW t.dmem := pW1.trans p1
    have inD : ∀ a, Region (t.regs.rdi.toBitVec + 24) r.size a → a ∈ mD := by
      rintro a ⟨i, hi, rfl⟩; rw [← hmD]; exact (mem_At_iff _ _ _).mpr ⟨i, by simpa using hi, rfl⟩
    have inS : ∀ a, ResSpan 8 t a → a ∈ mS := by
      obtain ⟨sb, hsl, hsb⟩ := hmS
      intro a ha; rw [← hsb]; exact (mem_At_iff _ _ _).mpr (hsl ▸ ha)
    have inK : ∀ a, Region t.regs.rsp.toBitVec 8 a → a ∈ mK := by
      rintro a ⟨i, hi, rfl⟩; rw [← hmK]
      exact (mem_At_iff _ _ _).mpr ⟨i, by simpa [Int.toBytes_length] using hi, rfl⟩
    have inRc : ∀ a, RcSpan t.regs.rdi.toBitVec a → a ∈ mRc := by
      rintro a ⟨i, hi, rfl⟩; rw [← hmRc]
      exact (mem_At_iff _ _ _).mpr ⟨i, by simpa [Int.toBytes_length] using hi, rfl⟩
    have inW : ∀ a, rdS t.regs.rdi.toBitVec t.regs.rsi.toBitVec t.regs.rdx.toBitVec x y a →
        a ∈ mW := by
      rintro a (h | h | h | h | h)
      · exact SizeAt.mem hSz h
      · exact hx.mem_size h
      · exact hy.mem_size h
      · exact hx.mem_data h
      · exact hy.mem_data h
    have nW_D : ∀ a, a ∈ mW → a ∉ mD := fun a h h' => dD a h' (pW1.mem h)
    have nW_S : ∀ a, a ∈ mW → a ∉ mS := fun a h h' => dS a h' (pW2.mem h)
    have nW_Rc : ∀ a, a ∈ mW → a ∉ mRc := fun a h h' => dRc a h' h
    have nD_S : ∀ a, a ∈ mS → a ∉ mD := fun a h h' => dD a h' (pS.mem h)
    have nD_Rc : ∀ a, a ∈ mRc → a ∉ mD := fun a h h' => dD a h' (pRc1.mem h)
    have nS_Rc : ∀ a, a ∈ mRc → a ∉ mS := fun a h h' => dS a h' (pRc2.mem h)
    have nK_S : ∀ a, a ∈ mK → a ∉ mS := fun a h h' => dS a h' (pK.mem h)
    have nK_Rc : ∀ a, a ∈ mRc → a ∉ mK := fun a h h' => dK a h' (pRc3.mem h)
    obtain ⟨-, -, hn⟩ := hSz.1
    change _ + (24 + _) ≤ 2 ^ 47 at hn
    have hT24 : (t.regs.rdi.toBitVec + 24).toNat = t.regs.rdi.toBitVec.toNat + 24 := by
      rw [BitVec.toNat_add, show (24 : BitVec 64).toNat = 24 from rfl]; lia
    have hBA : ByteArray.At t.regs.rdi.toBitVec r t.dmem :=
      SizeAt.byteArray_at hSz pWt (by
        have := bytesAt_of_sep hE (by rw [hT24]; simp; lia)
        rw [hT24] at this; exact this)
    have hrd : ∀ a, rdS t.regs.rdi.toBitVec t.regs.rsi.toBitVec t.regs.rdx.toBitVec x y a →
        (a ∈ t.dmem ∧ ¬ RcSpan t.regs.rdi.toBitVec a) ∧ ¬ ResSpan 8 t a := fun a h =>
      ⟨⟨pWt.mem (inW a h), fun hr => nW_Rc a (inW a h) (inRc a hr)⟩,
        fun hs => nW_S a (inW a h) (inS a hs)⟩
    have hwr : ∀ a, Region (t.regs.rdi.toBitVec + 24) r.size a →
        (bodySpans 8 t (1, r)).2 a ∧ ¬ ResSpan 8 t a := fun a h =>
      ⟨⟨.inr ⟨rfl, h⟩, fun hr => nD_Rc a (inRc a hr) (inD a h)⟩, fun hs => nD_S a (inS a hs) (inD a h)⟩
    have hsp1 : ∀ (u : MachineData) a,
        rdS t.regs.rdi.toBitVec t.regs.rsi.toBitVec t.regs.rdx.toBitVec x y a →
        (stepSpans 8 t (1, r) u).1 a := fun _ a h => ⟨(hrd a h).1, fun hs => absurd hs (hrd a h).2⟩
    have hsp2 : ∀ (u : MachineData) a, Region (t.regs.rdi.toBitVec + 24) r.size a →
        (stepSpans 8 t (1, r) u).2 a := fun _ a h => ⟨(hwr a h).1, fun hs => absurd hs (hwr a h).2⟩
    have hj30 : sn.prog[30]? =
        some (.instr (jmpInstr "asm_extern__fallback_AsmExternTests_SubN_subN")) := rfl
    letI : Kraken.WellFormedLayout sn.body := setLayout sn.prog 30 (jmpInstr ".Lfallback") _ hj30
    have hrunA := (sn_checks t.regs.rdi.toBitVec t.regs.rsi.toBitVec t.regs.rdx.toBitVec r x y).run s
      ⟨by rw [hregs], by rw [hregs], by rw [hregs], by rw [hregs, hdmem]; exact hBA,
       by rw [hregs, hdmem]; exact hx.part pWt, by rw [hregs, hdmem]; exact hy.part pWt⟩
    rw [show (Loc.idx 3).index sn.body = 3 from rfl, setLayout_addrOf] at hrunA
    have hrunA' := (bridge [("asm_extern__fallback_AsmExternTests_SubN_subN", fb)] (m := 29) hj30
      (by decide) (addrOf_succ_label (k := 29) rfl).symm (by decide) hrunA).checkedSWith_of
      (sp := stepSpans 8 t (1, r)) hsp1 hsp2
    refine eventually_trans _ _ _ _ hrunA' ?_
    rintro ⟨s1, pc⟩ ⟨e, he, hpc, hrdi, hrsi, hrdx, hrcx, hr8, hr9, hrsp, hsaved, hzm, hdf1, hdm1, hsz⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    dsimp only at hpc hrdi hrsi hrdx hrcx hr8 hr9 hrsp hsaved hzm hdf1 hdm1 hsz
    rcases he with rfl | rfl
    · simp only [Exit.At] at hpc
      rw [show labelIdx sn.body ".Lfallback" = 29 by decide, setLayout_addrOf] at hpc
      subst hpc
      rw [← addrOf_succ_label (k := 29) rfl]
      refine .step _ _ (jmpExt_step (k := 30) rfl (by decide) (Q := fun st => st = ⟨s1, fb⟩) rfl) ?_
      rintro _ rfl
      refine .done _ (.inr ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩)
      · obtain ⟨ha, hd, hm⟩ := hcall
        exact ⟨by simpa [EntryAligned, hrsp, hregs] using ha, hdf1.trans (hdf.trans hd),
          by rw [hdm1, hdmem, hrsp, hregs]; exact hm⟩
      · rw [hrsp, hregs]
      · simpa [SysV.SavedRegs, hregs] using hsaved
      · simp [argRegs, hrdi, hrsi, hrdx, hrcx, hr8, hr9, hregs]
      · simp [xmmArgs, xmmOf, hzm, hzmms]
      · rw [hdm1, hdmem]; exact Outside.refl _ _
    · simp only [Exit.At, setLayout_addrOf] at hpc
      subst hpc
      obtain ⟨hsz1, hsz8, hszx, hszy⟩ := hsz rfl
      have hE2 := hE
      rw [Std.ExtHashMap.sep_comm_l] at hE2
      obtain ⟨bs, hbl, hE3⟩ := Owned.elim hE2
      have hρ : s1.regs.rsp.toBitVec = t.regs.rsp.toBitVec := by rw [hrsp, hregs]
      have hAR : ∀ i < 8, AboveRed t t.regs.rsp.toBitVec
          (t.regs.rsp.toBitVec - 8 + BitVec.ofNat 64 i) := by
        intro i hi
        show ((t.regs.rsp.toBitVec - (t.regs.rsp.toBitVec - 8 + BitVec.ofNat 64 i)).toNat : Int) ≤
          (t.regs.rsp.toBitVec - t.regs.rsp.toBitVec).toInt + 128
        rw [BitVec.sub_self, BitVec.toInt_zero]
        have : (t.regs.rsp.toBitVec - (t.regs.rsp.toBitVec - 8 + BitVec.ofNat 64 i)).toNat ≤ 8 := by
          bv_omega
        lia
      refine .step _ _ (sn_push (bs := bs) (by rw [hdm1, hdmem, hρ]; exact hE3) hbl
        (fun i hi => ⟨⟨.inl ⟨i, hi, by rw [hρ]; rfl⟩,
          fun hr => nS_Rc _ (inRc _ hr) (inS _ ⟨i, hi, by rw [hρ]; rfl⟩)⟩,
          fun _ => by show AboveRed t s1.regs.rsp.toBitVec _; rw [hρ]; exact hAR i hi⟩)
        (Q := fun st => st = _) rfl) ?_
      rintro _ rfl
      obtain ⟨n, hrn⟩ : ∃ n, r.size = 8 * (n + 1) := ⟨r.size / 8 - 1, by lia⟩
      have hrb : r.data.toList.length = 8 * (n + 1) := by simpa using hrn
      obtain ⟨F, hF⟩ : ∃ F : Mem 64 → Prop, F =
          Eq ((Int.toBytes 8 t.regs.rdi.toBitVec.toInt).At (t.regs.rsp.toBitVec - 8)) ⋆
            (RetCell ra t.regs.rsp.toBitVec ⋆ (Consts sn.prog ⋆ (StackArgs sa t.regs.rsp.toBitVec ⋆
              (RcCell t.regs.rdi.toBitVec 1 ⋆ WithPre R fun m => SizeAt t.regs.rdi.toBitVec r m ∧
                SysVFn.Pre (ByteArray → ByteArray → UInt64 → ByteArray) (restArgs t sa) m)))) :=
        ⟨_, rfl⟩
      have hmu : Mem.storeInt s1.dmem (s1.regs.rsp.toBitVec - 8) 8 s1.regs.rdi.toBitVec.toInt =⋆
          Eq (r.data.toList.At (t.regs.rdi.toBitVec + 24)) ⋆ F := by
        subst hF
        rw [hdm1, hdmem, hρ, hrdi, hregs, Std.ExtHashMap.sep_comm_l]
        exact Mem.storeInt_sep _ _ _ _ _ ⟨hE3, hbl⟩ _
      have hout : Outside (ResSpan 8 t) t.dmem
          (Mem.storeInt s1.dmem (s1.regs.rsp.toBitVec - 8) 8 s1.regs.rdi.toBitVec.toInt) := by
        rw [hdm1, hdmem, hρ]; exact outside_storeInt (region_span (by simp)) _
      have hdx : ∀ a, Foot t.regs.rsi.toBitVec x a →
          ¬ Region (t.regs.rdi.toBitVec + 24) (8 * (n + 1)) a :=
        fun a hf hr => nW_D a (foot_mem hx hf) (inD a (by rw [hrn]; exact hr))
      have hdy : ∀ a, Foot t.regs.rdx.toBitVec y a →
          ¬ Region (t.regs.rdi.toBitVec + 24) (8 * (n + 1)) a :=
        fun a hf hr => nW_D a (foot_mem hy hf) (inD a (by rw [hrn]; exact hr))
      have hxu : ByteArray.At s1.regs.rsi.toBitVec x
          (Mem.storeInt s1.dmem (s1.regs.rsp.toBitVec - 8) 8 s1.regs.rdi.toBitVec.toInt) := by
        rw [hrsi, hregs]
        exact (hx.part pWt).outside hout (fun a hf hs => nW_S a (foot_mem hx hf) (inS a hs))
      have hyu : ByteArray.At s1.regs.rdx.toBitVec y
          (Mem.storeInt s1.dmem (s1.regs.rsp.toBitVec - 8) 8 s1.regs.rdi.toBitVec.toInt) := by
        rw [hrdx, hregs]
        exact (hy.part pWt).outside hout (fun a hf hs => nW_S a (foot_mem hy hf) (inS a hs))
      have hB := ((sn_setup t.regs.rdi.toBitVec t.regs.rsi.toBitVec t.regs.rdx.toBitVec x y n
          t.regs.rcx r.data.toList F hrb).seq
        (BlockC.loopMem (fun s => 8 * n - s.regs.r10.toNat) (fun _ => ())
          (fun _ s' _ => LoopInv subLimb (t.regs.rdi.toBitVec + 24) t.regs.rsi.toBitVec t.regs.rdx.toBitVec x y n
            (t.regs.rcx != 0) r.data.toList F s' ∧ s'.regs.r10.toNat = 8 * n)
          (sn_iter t.regs.rdi.toBitVec t.regs.rsi.toBitVec t.regs.rdx.toBitVec
            (t.regs.rdi.toBitVec + 24) x y n (t.regs.rcx != 0) r.data.toList F hrb (by lia) (by lia)
            hdx hdy))
        (fun _ _ _ h => h.2)).seq
        (sn_tail t.regs.rdi.toBitVec t.regs.rsi.toBitVec t.regs.rdx.toBitVec
          (t.regs.rdi.toBitVec + 24) x y n (t.regs.rcx != 0) r.data.toList F)
        (fun _ s' _ h => by
          obtain ⟨_, _, _, ⟨h1, -, -, -, -, -, h7, h8, h9, -, -, h12⟩, h13⟩ := h
          rw [h13, show 8 * n / 8 = n by lia] at h8 h9 h12
          exact ⟨h1, h13, h7, h8, h9, h12⟩)
      have hrunB := hB.run
        ⟨s1.regs.set64 Reg64.rsp (s1.regs.rsp.toBitVec - 8), s1.zmms, s1.status, s1.df,
          Mem.storeInt s1.dmem (s1.regs.rsp.toBitVec - 8) 8 s1.regs.rdi.toBitVec.toInt⟩
        ⟨by show s1.regs.rdi.toBitVec = _; rw [hrdi, hregs],
         by show s1.regs.rsi.toBitVec = _; rw [hrsi, hregs],
         by show s1.regs.rdx.toBitVec = _; rw [hrdx, hregs],
         by show s1.regs.rcx = _; rw [hrcx, hregs],
         by show s1.regs.rax.toNat = _; lia,
         by lia,
         hxu, hyu, hmu⟩
      rw [show (Loc.idx 13).index sn.body = 13 from rfl, setLayout_addrOf] at hrunB
      have hrunB' := (bridge [("asm_extern__fallback_AsmExternTests_SubN_subN", fb)] (m := 29) hj30
        (by decide) (addrOf_succ_label (k := 29) rfl).symm (by decide) hrunB).checkedSWith_of
        (sp := stepSpans 8 t (1, r)) hsp1 (fun u a h => hsp2 u a (by rw [hrn]; exact h))
      refine eventually_trans _ _ _ _ hrunB' ?_
      rintro ⟨w, pc⟩ ⟨e, he, hpc, s', ⟨s'', ⟨hk1, -⟩, hk2, -⟩, hk3, hmw⟩
      simp only [List.mem_singleton] at he
      subst he
      simp only [Exit.At, setLayout_addrOf] at hpc
      subst hpc
      dsimp only at hk3 hmw
      obtain ⟨hwsp, hwsaved, hwdf, hwout⟩ := (hk1.trans hk2).trans hk3
      dsimp only at hwsp hwsaved hwdf hwout
      have hwρ : w.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 8 := by
        rw [hwsp]; show s1.regs.rsp.toBitVec - 8 = _; rw [hρ]
      have hmw2 := hmw
      rw [hF, Std.ExtHashMap.sep_comm_l] at hmw2
      have hARp : ∀ i < 8, AboveRed t (t.regs.rsp.toBitVec - 8)
          (t.regs.rsp.toBitVec - 8 + BitVec.ofNat 64 i) := by
        intro i hi
        show ((t.regs.rsp.toBitVec - (t.regs.rsp.toBitVec - 8 + BitVec.ofNat 64 i)).toNat : Int) ≤
          (t.regs.rsp.toBitVec - (t.regs.rsp.toBitVec - 8)).toInt + 128
        rw [show t.regs.rsp.toBitVec - (t.regs.rsp.toBitVec - 8) = 8 by bv_omega]
        have : (t.regs.rsp.toBitVec - (t.regs.rsp.toBitVec - 8 + BitVec.ofNat 64 i)).toNat ≤ 8 := by
          bv_omega
        have h8 : (8 : BitVec 64).toInt = 8 := by decide
        lia
      refine .step _ _ (sn_pop (by rw [hwρ]; exact hmw2) (Int.toBytes_length _ _)
        (fun i hi => .inl ⟨⟨(pS.trans p1).mem (inS _ ⟨i, hi, by rw [hwρ]; rfl⟩),
          fun hr => nS_Rc _ (inRc _ hr) (inS _ ⟨i, hi, by rw [hwρ]; rfl⟩)⟩,
          fun _ => by show AboveRed t w.regs.rsp.toBitVec _; rw [hwρ]; exact hARp i hi⟩)
        (Q := fun st => st = _) rfl) ?_
      rintro _ rfl
      have hzρ : (({ w with regs := w.regs.set64 Reg64.rsp (w.regs.rsp.toBitVec + 8) } :
          MachineData).setReg (⸨reg| %rax ⸩)
            (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 t.regs.rdi.toBitVec.toInt)))).regs.rsp.toBitVec =
          t.regs.rsp.toBitVec := by
        rw [Profile.setReg_rax_rsp]
        show (w.regs.rsp.toBitVec + 8) = _
        rw [hwρ]; bv_omega
      have hmz := ret_frame (hF ▸ hmw) (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun _ h => h)
      refine .step _ _ (retWith_step (k := 37) rfl (by rw [hzρ]; exact hmz) ?_ (Q := fun u => u = _) rfl) ?_
      · intro i hi
        rw [hzρ]
        exact .inl ⟨⟨(pK.trans (p2.trans p1)).mem (inK _ ⟨i, hi, rfl⟩),
          fun hr => nK_Rc _ (inRc _ hr) (inK _ ⟨i, hi, rfl⟩)⟩,
          fun hs => absurd (inS _ hs) (nK_S _ (inK _ ⟨i, hi, rfl⟩))⟩
      have hzrax : (({ w with regs := w.regs.set64 Reg64.rsp (w.regs.rsp.toBitVec + 8) } :
          MachineData).setReg (⸨reg| %rax ⸩)
            (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 t.regs.rdi.toBitVec.toInt)))).regs.rax =
          t.regs.rdi := by
        apply UInt64.toBitVec_inj.mp
        show BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 t.regs.rdi.toBitVec.toInt)) = _
        exact BitVec.ofInt_ofBytes_toBytes 64 8 rfl _
      have hzsaved : SysV.SavedRegs w
          (({ w with regs := w.regs.set64 Reg64.rsp (w.regs.rsp.toBitVec + 8) } :
          MachineData).setReg (⸨reg| %rax ⸩)
            (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 t.regs.rdi.toBitVec.toInt)))) :=
        ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      have hzdmem : (({ w with regs := w.regs.set64 Reg64.rsp (w.regs.rsp.toBitVec + 8) } :
          MachineData).setReg (⸨reg| %rax ⸩)
            (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 t.regs.rdi.toBitVec.toInt)))).dmem = w.dmem :=
        rfl
      have hzdf : (({ w with regs := w.regs.set64 Reg64.rsp (w.regs.rsp.toBitVec + 8) } :
          MachineData).setReg (⸨reg| %rax ⸩)
            (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 t.regs.rdi.toBitVec.toInt)))).df = w.df :=
        rfl
      rintro _ rfl
      generalize (({ w with regs := w.regs.set64 Reg64.rsp (w.regs.rsp.toBitVec + 8) } :
          MachineData).setReg (⸨reg| %rax ⸩)
            (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 t.regs.rdi.toBitVec.toInt)))) = z
        at hzρ hzrax hzsaved hzdmem hzdf
      have hsize : ∀ x' y' c, (subN.proto r x' y' c).size = r.size := fun x' y' c =>
        proto_size subLimb r x' y' (c != 0) n hrn
      have hres := proto_eq subLimb r x y (t.regs.rcx != 0) n hrn
      have hresl : ((upTo subLimb x y (t.regs.rcx != 0) n).1 ++
          leBytes 8 (upTo subLimb x y (t.regs.rcx != 0) n).2.toUInt64).length = r.size := by
        simp only [List.length_append, length_upTo, length_leBytes]; lia
      have hmf := hF ▸ hmw
      refine .done _ (.inl ⟨rfl, rfl, hzrax, ?_, ⟨?_, ?_, ?_, ?_⟩, ?_⟩)
      · show Outside _ t.dmem z.dmem
        rw [hzdmem]
        intro a ha
        have hns : ¬ ResSpan 8 t a := fun hs => ha ⟨.inl hs, fun hr => nS_Rc a (inRc a hr) (inS a hs)⟩
        have hnd : ¬ Region (t.regs.rdi.toBitVec + 24) (8 * (n + 1)) a := fun hd =>
          ha ⟨.inr ⟨rfl, by rw [hrn]; exact hd⟩,
            fun hr => nD_Rc a (inRc a hr) (inD a (by rw [hrn]; exact hd))⟩
        exact (hwout a hnd).trans (hout a hns)
      · show z.regs.rsp.toBitVec + 8 = _
        rw [hzρ]
      · show z.df = false
        rw [hzdf, hwdf]; exact hdf1.trans (hdf.trans htdf)
      · have h0 : SysV.SavedRegs t s1 := by simpa [SysV.SavedRegs, hregs] using hsaved
        obtain ⟨a1, b1, c1, d1, e1, f1⟩ := h0
        obtain ⟨a2, b2, c2, d2, e2, f2⟩ := hwsaved
        obtain ⟨a3, b3, c3, d3, e3, f3⟩ := hzsaved
        exact ⟨a3.trans (a2.trans a1), b3.trans (b2.trans b1), c3.trans (c2.trans c1),
          d3.trans (d2.trans d1), e3.trans (e2.trans e1), f3.trans (f2.trans f1)⟩
      · show (Owned 8 t.regs.rsp.toBitVec ⋆ _) z.dmem
        rw [hzdmem]
        refine ret_frame (D' := Owned r.size (t.regs.rdi.toBitVec + 24))
          (S' := Reserve 8 t.regs.rsp.toBitVec) (K' := Owned 8 t.regs.rsp.toBitVec) (W' := R) hmf
          (fun _ h => ⟨_, hresl, h⟩) (fun _ h => ⟨_, Int.toBytes_length _ _, h⟩)
          (fun _ h => ⟨_, Int.toBytes_length _ _, h⟩) (fun _ h => h.1)
      · intro x' hx' y' hy' c hc
        have hx'' : x = x' := (hx.part pWt).unique hx'
        have hy'' : y = y' := (hy.part pWt).unique hy'
        subst hx'' hy''
        have hc' : c = t.regs.rcx := by
          apply UInt64.toBitVec_inj.mp
          have h2 : t.regs.rcx.toBitVec.setWidth 64 = c.toBitVec := hc
          simpa using h2.symm
        subst hc'
        rw [InPlace.spec_ret]
        show ByteArray.At z.regs.rax.toBitVec _ z.dmem
        rw [hzrax, hzdmem]
        obtain ⟨mW', ⟨-, hSz', -⟩, hpW'⟩ := sep_last hmf
        refine SizeAt.byteArray_at (m' := mW') ⟨?_, ?_⟩ hpW' ?_
        · rw [hsize]; exact hSz'.1
        · rw [hsize]; exact hSz'.2
        · have := bytesAt_of_sep hmf (by rw [hT24, hresl]; lia)
          rw [hT24, ← hres] at this; exact this
theorem sn_layout : layoutOk sn.prog = true := by decide +kernel

/-- The certificate. -/
theorem sn_certified :
    CertifiedInPlace sn.prog "subN" "asm_extern__fallback_AsmExternTests_SubN_subN" subN.proto 8 0 [] :=
  ⟨sn_implements, sn_admits, sn_layout⟩

/-- `subN`, implemented by `sn.prog`. -/
@[asm_extern sn_implements] def subN := subN.proto

/-- The stack-frame theorem for `subN`, with the stub at index 30: the first return of every run
is the entry's return address, and each step after the first is checked against spans that
exclude the count and the reservation below the red zone of its `rsp` (`Advance`). -/
example [L : Kraken.WellFormedLayout sn.prog] (hal : ConstsAligned sn.prog)
    (fb : Int64) (hfb : ¬ Kraken.Program.ContainsAddr sn.prog fb) (R : Mem 64 → Prop) (ra : Int64)
    (hra : ¬ Kraken.Program.ContainsAddr sn.prog ra) (t : MachineData) (g : Int32 × ByteArray)
    (ht : PreInPlace 8 sn.prog R (ByteArray → ByteArray → UInt64 → ByteArray) [] ra t g) :=
  sn_certified.firstReturn hal fb hfb 0 R ra hra [] rfl t g ht trivial (js := 30) rfl

/-! The theorems use only the standard axioms. -/

/-- info: 'AsmExternTests.SubN.sn_implements' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sn_implements

/-! ## Non-vacuity -/

section NonVacuity
open Std.ExtHashMap LeanObjectModel

/-- The entry state of the non-vacuity theorems: that of `objCall_satisfiable` with the objects
`nvMem v`, `r` at `objAddr` in `rdi`, and `x = y` at `nvB` in `rsi` and `rdx`. -/
def nvState (v : Int32) (ra : Int64) : MachineData :=
  let t := objEntryState sn.prog 8 0 ra (nvMem v)
  { t with regs := { t.regs with rsi := ⟨nvB⟩, rdx := ⟨nvB⟩ } }

/-- **Non-vacuity, the in-place path.** The count is 1, `r` has 8 bytes (one limb and the borrow
limb) and `x = y` are empty, so every size check passes. -/
theorem sn_pre_fast (ra : Int64) :
    @PreInPlace 8 sn.prog (mkLayout sn.prog sn_layout) (Eq nvSize)
      (ByteArray → ByteArray → UInt64 → ByteArray) _ [] ra (nvState 1 ra) (1, nvR) := by
  letI := mkLayout sn.prog sn_layout
  have ht := objCall_satisfiable sn.prog sn_layout 8 0 (by decide) (by decide) ra (nvMem_above 1)
  refine ⟨ht.1, ht.2.1, ?_⟩
  refine sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ h => h) (fun _ h => sep_mono
    (fun _ h => h) (fun _ h => sep_mono (fun _ h => h) (fun m hm => ?_) h) h) h) ht.2.2
  subst hm
  refine sep_mono (fun _ h => h) (fun m hm => ?_)
    (sep_union_of_disjoint (P := Eq (nvRc 1)) rfl (nvRc_disjoint 1))
  subst hm
  dsimp only
  simp only [↓reduceIte]
  refine sep_mono (fun _ h => h) (fun m hm => ?_)
    (sep_union_of_disjoint (P := Eq nvData) rfl nvData_disjoint)
  subst hm
  exact ⟨rfl, nv_sizeAt, ⟨_, nv_empty⟩, ⟨_, nv_empty⟩, trivial⟩

/-- **Non-vacuity, the fallback path.** The same objects with a count `v ≠ 1`. -/
theorem sn_pre_shared (ra : Int64) (v : Int32) (hv : v ≠ 1) :
    @PreInPlace 8 sn.prog (mkLayout sn.prog sn_layout) (Eq (nvData.union nvSize))
      (ByteArray → ByteArray → UInt64 → ByteArray) _ [] ra (nvState v ra) (v, nvR) := by
  letI := mkLayout sn.prog sn_layout
  have ht := objCall_satisfiable sn.prog sn_layout 8 0 (by decide) (by decide) ra (nvMem_above v)
  refine ⟨ht.1, ht.2.1, ?_⟩
  refine sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ h => h) (fun _ h => sep_mono
    (fun _ h => h) (fun _ h => sep_mono (fun _ h => h) (fun m hm => ?_) h) h) h) ht.2.2
  subst hm
  refine sep_mono (fun _ h => h) (fun m hm => ?_)
    (sep_union_of_disjoint (P := Eq (nvRc v)) rfl (nvRc_disjoint v))
  subst hm
  dsimp only
  simp only [hv, ↓reduceIte]
  have h := sep_union_of_disjoint (P := Eq nvData) rfl nvData_disjoint
  rw [sep_comm] at h
  have he := nv_empty.part ⟨_, h⟩
  exact ⟨rfl, nv_r, ⟨_, he⟩, ⟨_, he⟩, trivial⟩

end NonVacuity

end AsmExternTests.SubN
