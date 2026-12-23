/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExternTests.WordLimbs

open Kraken.X64 Kraken.X64.Stack Kraken.Stack AsmExtern
open AsmExternTests.Limbs hiding go upTo length_upTo go_upTo proto_eq proto_size
open AsmExternTests.WordLimbs

/-! # `submul1`: a limb vector times a limb subtracted in place, with `mulx`, `adcx` and `adox`

`submul1 r x v` subtracts `x * v` from `r`, which holds `n + 1` limbs: limbs `0` to `n - 1` of `r`
get those of `r - x * v`, and limb `n` the borrow out (its old value is not read). The routine has
the shape of `addmul1` (`AddMul1.lean`): `adcx` adds the high word of the previous limb's product
to the low word `p` of this one, with its carry in `CF`, and the subtraction runs through `OF` on
complemented limbs, `m - p - b = ~(~m + p + b)`: `notq`, `adoxq`, `notq`, where the carry of
`~m + p + b` is the borrow of `m - p - b` (`Exec.submul_limb`). `not`, `mulx` and the loop control
write no flag, so both chains stay live from one iteration to the next. The borrow into limb `i` is
`r9 + CF + OF`; after the loop it is folded into `r9` as for `addmul1`.

The loop needs a register for the limb of `r`, and the other caller-saved registers are all in use
(`rax`, `rcx`, `rdx`, `rsi`, `r8` to `r11`), so it takes `rdi`; the routine returns `r` as `r11 - 24`
(`leaq -24(%r11), %rax`).

The gate after the guard reads the flag `asm_extern__cpu_bmi2_adx`. The profile admits the
routine with `[.bmi2, .adx]` and not with `[.bmi2]`, `[.adx]` or `[]`. As for `mul1`,
`@[asm_extern]` certifies it, with `[.bmi2, .adx]`, and the runtime tests run it on both paths. -/

public section

namespace AsmExternTests.SubMul1

/-! ## The prototype -/

/-- One limb of a difference with a product by a limb: for `d = m - (a * v + c)`, the low word of
`d` and the borrow `b` into the next limb, with `d = lo - 2 ^ 64 * b`. -/
def subMulLimb (a v m c : UInt64) : UInt64 × UInt64 :=
  let d : Int := m.toNat - (a.toNat * v.toNat + c.toNat)
  (UInt64.ofInt d, UInt64.ofInt (-(d / 2 ^ 64)))

/-- The limb operation of `submul1`: limb `i` of `r`, minus limb `i` of `x` times `v` and the
borrow. -/
def subMulOp (r x : ByteArray) (v : UInt64) : LimbOp := fun i c =>
  subMulLimb (limb x i) v (limb r i) c

/-- `r` holds `n + 1` limbs, `n = r.size / 8 - 1`; the result holds `r - x * v`, over the low `n`
limbs of `r` and `x` (`x` zero past its end), in limbs `0` to `n`: limbs `0` to `n - 1` are the
difference modulo `2 ^ (64 n)`, and limb `n` is the borrow out. -/
def submul1.proto (r : ByteArray) (x : @& ByteArray) (v : UInt64) : ByteArray :=
  WordLimbs.proto (subMulOp r x v) r

/-! ## The routine -/

/-- `submul1`. The guard and two size checks (`r` holds `n + 1` limbs, `x` at least `n`), each of
which leaves for the stub `.Lfallback: jmp asm_extern__fallback_AsmExternTests_SubMul1_submul1`
with the arguments as they came; then `rcx = 8 n` bytes left, the data pointer `r11 = r + 24`,
`CF = OF = 0` (from the `xor`), and the limb loop, with the borrow limb stored after it. `v` is in
`rdx`, the implicit source of `mulx`. -/
def sm.prog : Program := ⸨prog|
submul1:
  cmpl $1, (%rdi)
  jne .Lfallback
  cmpb $0, asm_extern__cpu_bmi2_adx(%rip)
  je .Lfallback
  movq 8(%rdi), %rax
  testq $7, %rax
  jne .Lfallback
  subq $8, %rax
  jb .Lfallback
  cmpq %rax, 8(%rsi)
  jb .Lfallback
  movq %rax, %rcx
  leaq 24(%rdi), %r11
  xorl %r10d, %r10d
  xorl %r9d, %r9d
.Lloop:
  jrcxz .Ldone
  mulxq 24(%rsi,%r10), %rax, %r8
  adcxq %r9, %rax
  movq (%r11,%r10), %rdi
  notq %rdi
  adoxq %rax, %rdi
  notq %rdi
  movq %rdi, (%r11,%r10)
  movq %r8, %r9
  leaq 8(%r10), %r10
  leaq -8(%rcx), %rcx
  jmp .Lloop
.Lfallback:
  jmp asm_extern__fallback_AsmExternTests_SubMul1_submul1
.Ldone:
  movl $0, %eax
  adcxq %rax, %r9
  adoxq %rax, %r9
  movq %r9, (%r11,%r10)
  leaq -24(%r11), %rax
  ret⸩

theorem sm_admits :
    Profile.admitsInPlace sm.prog "submul1" "asm_extern__fallback_AsmExternTests_SubMul1_submul1" .rdi
      [.bmi2, .adx] = true := by
  decide +kernel

theorem sm_needs_caps :
    [[], [.bmi2], [.adx]].all (fun c => !Profile.admitsInPlace sm.prog "submul1"
      "asm_extern__fallback_AsmExternTests_SubMul1_submul1" .rdi c) = true := by
  decide +kernel

/-- The program of the body: the stub's jump made a jump to its own label `.Lfallback`, and the
gate made `jmp .` (`bridgeGate`). -/
abbrev sm.body : Program :=
  (sm.prog.set 30 (.instr (jmpInstr ".Lfallback"))).set 3 (.instr selfJmp)

/-! ## The blocks of the body -/

/-- The size checks, from index 5 to the setup: each failed check reaches `.Lfallback` with the
argument registers, the frame and memory unchanged. -/
theorem sm_checks [Kraken.WellFormedLayout sm.body] (p px : BitVec 64) (r x : ByteArray) :
    BlockC (rdS p px x) (wrS p r) sm.body (.idx 5) [.label ".Lfallback", .idx 12]
      (fun s => s.regs.rdi.toBitVec = p ∧ s.regs.rsi.toBitVec = px ∧
        ByteArray.At s.regs.rdi.toBitVec r s.dmem ∧ ByteArray.At s.regs.rsi.toBitVec x s.dmem)
      (fun e s s' => s'.regs.rdi = s.regs.rdi ∧ s'.regs.rsi = s.regs.rsi ∧
        s'.regs.rdx = s.regs.rdx ∧ s'.regs.rcx = s.regs.rcx ∧ s'.regs.r8 = s.regs.r8 ∧
        s'.regs.r9 = s.regs.r9 ∧ s'.regs.rsp = s.regs.rsp ∧ SysV.SavedRegs s s' ∧
        s'.zmms = s.zmms ∧ s'.df = s.df ∧ s'.dmem = s.dmem ∧
        (e = .idx 12 → s'.regs.rax.toNat + 8 = r.size ∧ r.size % 8 = 0 ∧
          s'.regs.rax.toNat ≤ x.size)) := by
  asm_exec
  case span => exact span_of (fun _ h => .inl (.inl h)) (span_size h_pre₁)
  case span => exact span_of (fun _ h => .inl (.inr (.inl h))) (span_size h_pre₂)
  exact mod8_of_and (Classical.not_not.mp hb₁)

/-! ## One limb -/

/-- The complement of `s₂ = (r + p + CF) + ~m + OF`, the stored limb, with `p` the low word of
`a * v`: the low word of `m - (a * v + (r + CF + OF))`. -/
abbrev subMulLimbS (a v m r : UInt64) (cf of : Bool) : BitVec 64 :=
  ~~~((r.toBitVec + BitVec.ofNat 64 (a.toNat * v.toNat) + BitVec.ofNat 64 cf.toNat) + ~~~m.toBitVec +
    BitVec.ofNat 64 of.toNat)

/-- The borrow out of one limb as `asm_exec` leaves it: the high word of the product plus the two
flags. -/
abbrev subMulLimbB (a v m r : UInt64) (cf of : Bool) : Nat :=
  (BitVec.ofNat 64 (a.toNat * v.toNat / 2 ^ 64)).toNat +
    (decide (2 ^ 64 ≤ r.toNat + (BitVec.ofNat 64 (a.toNat * v.toNat)).toNat + cf.toNat)).toNat +
    (decide (2 ^ 64 ≤ (r.toBitVec + BitVec.ofNat 64 (a.toNat * v.toNat) +
      BitVec.ofNat 64 cf.toNat).toNat + (~~~m.toBitVec).toNat + of.toNat)).toNat

/-- One limb, from `Exec.submul_limb`: the stored limb plus `a * v + (r + CF + OF)` is `m` plus
`2 ^ 64` times the borrow out. -/
theorem subMulLimb_sum (a v m r : UInt64) (cf of : Bool) :
    (subMulLimbS a v m r cf of).toNat + (a.toNat * v.toNat + (r.toNat + cf.toNat + of.toNat)) =
      m.toNat + 2 ^ 64 * subMulLimbB a v m r cf of := by
  have e := Exec.submul_limb (a := a.toBitVec) (b := v.toBitVec) (c := r.toBitVec) (m := m.toBitVec)
    (cf := cf) (of := of) rfl rfl rfl
  rw [Exec.mul_hi_eq, Exec.mul_lo_eq, Exec.adc_carry_eq, Exec.adc_carry_eq] at e
  simpa only [UInt64.toNat_toBitVec] using e

/-- The limb that `notq` leaves to store: the low word of `m - (a * v + c)`, for the borrow
`c = r + CF + OF`. -/
theorem subMulLimb_fst (a v m c r : UInt64) (cf of : Bool)
    (h : r.toNat + cf.toNat + of.toNat = c.toNat) :
    ~~~(r.toBitVec + BitVec.ofNat 64 (a.toNat * v.toNat) + BitVec.ofNat 64 cf.toNat + ~~~m.toBitVec +
      BitVec.ofNat 64 of.toNat) = (subMulLimb a v m c).1.toBitVec := by
  apply BitVec.eq_of_toNat_eq
  have e := subMulLimb_sum a v m r cf of
  have := (subMulLimbS a v m r cf of).isLt
  change (subMulLimbS a v m r cf of).toNat = (subMulLimb a v m c).1.toNat
  simp only [subMulLimb, UInt64.ofInt, UInt64.toNat_ofNat']
  lia

/-- The borrow out of a limb: the high word of the product plus the two flags. It is the borrow
of `m - (a * v + c)`, which fits in a word, since `a * v + c < 2 ^ 128`. -/
theorem subMulLimb_snd (a v m c r : UInt64) (cf of : Bool)
    (h : r.toNat + cf.toNat + of.toNat = c.toNat) :
    subMulLimbB a v m r cf of = (subMulLimb a v m c).2.toNat := by
  have e := subMulLimb_sum a v m r cf of
  have := (subMulLimbS a v m r cf of).isLt
  have hP : a.toNat * v.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) :=
    Nat.mul_le_mul (by have := a.toNat_lt; lia) (by have := v.toNat_lt; lia)
  have := m.toNat_lt
  have := c.toNat_lt
  simp only [subMulLimb, UInt64.ofInt, UInt64.toNat_ofNat']
  lia

/-- The borrow limb stored after the loop: `r + CF + OF`, added up by `adcxq` and `adoxq` of 0,
which carry nothing out because the sum fits in a word. -/
theorem stored_carry (r c : UInt64) (cf of : Bool) (h : r.toNat + cf.toNat + of.toNat = c.toNat) :
    0#64 + (0#64 + r.toBitVec + BitVec.ofNat 64 cf.toNat) + BitVec.ofNat 64 of.toNat =
      c.toBitVec := by
  apply BitVec.eq_of_toNat_eq
  have := c.toNat_lt
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, UInt64.toNat_toBitVec]
  lia

/-! ## The loop -/

/-- The loop invariant: the byte offset `r10 = 8 i` of limb `i`, with `r10 + rcx = 8 n`; the
limbs `[0, i)` of the difference written at `d = r11`, followed by the rest of `r`'s original
bytes; the borrow into limb `i` in `r9`, `CF` and `OF`, as `r9 + CF + OF`; `v` in `rdx`; and `x`
at `rsi`. `rdi` is the scratch register of the loop. -/
def LoopInv (d px : BitVec 64) (r x : ByteArray) (v : UInt64) (n : Nat) (F : Mem 64 → Prop)
    (s : MachineData) : Prop :=
  s.regs.r11.toBitVec = d ∧ s.regs.rsi.toBitVec = px ∧ s.regs.rdx = v ∧ s.regs.r10.toNat + s.regs.rcx.toNat = 8 * n ∧ s.regs.r10.toNat % 8 = 0 ∧
    s.regs.r11.toBitVec.toNat + 8 * (n + 1) ≤ 2 ^ 47 ∧
    ((upTo (subMulOp r x v) (s.regs.r10.toNat / 8)).1 ++
      r.data.toList.drop s.regs.r10.toNat).length = 8 * (n + 1) ∧
    s.regs.r9.toNat + s.status.cf.toNat + s.status.of.toNat =
      (upTo (subMulOp r x v) (s.regs.r10.toNat / 8)).2.toNat ∧
    ByteArray.At s.regs.rsi.toBitVec x s.dmem ∧
    (Eq (((upTo (subMulOp r x v) (s.regs.r10.toNat / 8)).1 ++
      r.data.toList.drop s.regs.r10.toNat).At s.regs.r11.toBitVec) ⋆ F) s.dmem

/-- One iteration of the loop: limb `i` of the difference stored, and the borrow out of it in
`r9 + CF + OF`. -/
theorem sm_iter [Kraken.WellFormedLayout sm.body] (p d px : BitVec 64) (r x : ByteArray)
    (v : UInt64) (n : Nat) (F : Mem 64 → Prop) (hr : r.size = 8 * (n + 1))
    (hx : 8 * n ≤ x.size)
    (hdx : ∀ a, Foot px x a → ¬ Region d (8 * (n + 1)) a) :
    BlockC (rdS p px x) (Region d (8 * (n + 1))) sm.body ".Lloop"
      [.label ".Lloop", .label ".Ldone"] (LoopInv d px r x v n F)
      (fun e s s' => KeepsOut (Region d (8 * (n + 1))) s s' ∧
        (e = ".Lloop" → LoopInv d px r x v n F s' ∧
          s'.regs.rcx.toNat < s.regs.rcx.toNat ∧ () = ()) ∧
        (e ≠ ".Lloop" → LoopInv d px r x v n F s' ∧ s'.regs.r10.toNat = 8 * n)) := by
  have hrb : r.data.toList.length = 8 * (n + 1) := by simpa using hr
  unfold LoopInv
  asm_exec
  all_goals
    have hrcx : s.regs.rcx.toNat ≠ 0 := fun h => hb₁ (by
      first
        | (apply BitVec.eq_of_toNat_eq; simpa using h)
        | simp [h])
    have hi : s.regs.r10.toNat + 8 ≤ 8 * n := by lia
  case span =>
    exact span_of (fun _ h => .inl (.inr (.inr h))) (span_limb h_pre₂ (by lia))
  all_goals
    have h8 : Int64.toInt 8 = 8 := rfl
    have h1 : ({ toBitVec := s.regs.r10.toBitVec + BitVec.ofInt 64 (Int64.toInt 8) } :
        UInt64).toNat = s.regs.r10.toNat + 8 := by
      rw [h8]; change (s.regs.r10.toBitVec + BitVec.ofInt 64 8).toNat = _; asm_lia
    have hk : s.regs.r10.toNat = 8 * (s.regs.r10.toNat / 8) := by lia
    have hk1 : (s.regs.r10.toNat + 8) / 8 = s.regs.r10.toNat / 8 + 1 := by lia
    have hU : (upTo (subMulOp r x v) (s.regs.r10.toNat / 8)).1.length = s.regs.r10.toNat := by
      rw [length_upTo]; lia
    try rw [h1]
  case bound => rw [hU, hr]; lia
  case bound => rw [hU, hr]; lia
  · simp only [List.length_append, length_upTo, List.length_drop, hrb]; lia
  · rw [List.drop_left' hU, limb_toBitVec' r hk, limb_toBitVec' x hk, h_pre₃, hk1]
    simp only [upTo, subMulOp, UInt64.toNat_ofBitVec, UInt64.toNat_toBitVec]
    exact subMulLimb_snd _ _ _ _ _ _ _ h_pre₈
  · exact h_pre₉.outside h_out (h_pre₂ ▸ hdx)
  · simp only [UInt64.toNat_toBitVec] at h_pre₁₀
    rw [List.drop_left' hU, limb_toBitVec' r hk, limb_toBitVec' x hk, h_pre₃, UInt64.toNat_toBitVec,
      subMulLimb_fst _ _ _ _ _ _ _ h_pre₈, ← leBytes_eq, splice _ _ _ hU] at h_pre₁₀
    rw [hk1, ← List.drop_drop]
    simp only [upTo, subMulOp]
    exact h_pre₁₀

/-- The setup, from after the size checks to the loop head: `rcx = 8 n` bytes left, `r11` the
data pointer `p + 24`, `r10 = 0`, and the borrow `r9 + CF + OF = 0`. -/
theorem sm_setup [Kraken.WellFormedLayout sm.body] (p px : BitVec 64) (r x : ByteArray)
    (v : UInt64) (n : Nat) (F : Mem 64 → Prop) (hr : r.size = 8 * (n + 1)) :
    BlockC (rdS p px x) (Region (p + 24) (8 * (n + 1))) sm.body (.idx 12) [.label ".Lloop"]
      (fun s => s.regs.rdi.toBitVec = p ∧ s.regs.rsi.toBitVec = px ∧ s.regs.rdx = v ∧
        s.regs.rax.toNat = 8 * n ∧ p.toNat + 24 + 8 * (n + 1) ≤ 2 ^ 47 ∧
        ByteArray.At s.regs.rsi.toBitVec x s.dmem ∧ (Eq (r.data.toList.At (p + 24)) ⋆ F) s.dmem)
      (fun _ s s' => KeepsOut (Region (p + 24) (8 * (n + 1))) s s' ∧
        LoopInv (p + 24) px r x v n F s') := by
  unfold LoopInv
  asm_exec
  all_goals
    subst hv_1
    have h0 : ({ toBitVec := BitVec.setWidth 64 0#32 } : UInt64).toNat = 0 := rfl
    simp only [h0, Nat.zero_div, upTo, List.nil_append, List.drop_zero]
  · simpa using hr
  · rfl
  · rw [h_pre₁]; exact h_pre₇

/-- The tail, from `.Ldone` to the `ret`: both flags added into `r9`, which stores the borrow out
of the last limb as limb `n`, and `rax = r11 - 24`, the object `r`. -/
theorem sm_tail [Kraken.WellFormedLayout sm.body] (p d px : BitVec 64) (r x : ByteArray)
    (v : UInt64) (n : Nat) (F : Mem 64 → Prop) (hd : d = p + 24) :
    BlockC (rdS p px x) (Region d (8 * (n + 1))) sm.body ".Ldone" [.idx 37]
      (fun s => s.regs.r11.toBitVec = d ∧ s.regs.r10.toNat = 8 * n ∧
        s.regs.r11.toBitVec.toNat + 8 * (n + 1) ≤ 2 ^ 47 ∧
        ((upTo (subMulOp r x v) n).1 ++ r.data.toList.drop (8 * n)).length = 8 * (n + 1) ∧
        s.regs.r9.toNat + s.status.cf.toNat + s.status.of.toNat =
          (upTo (subMulOp r x v) n).2.toNat ∧
        (Eq (((upTo (subMulOp r x v) n).1 ++ r.data.toList.drop (8 * n)).At
          s.regs.r11.toBitVec) ⋆ F) s.dmem)
      (fun _ s s' => KeepsOut (Region d (8 * (n + 1))) s s' ∧ s'.regs.rax.toBitVec = p ∧
        (Eq (((upTo (subMulOp r x v) n).1 ++ leBytes 8 (upTo (subMulOp r x v) n).2).At d) ⋆ F)
          s'.dmem) := by
  have hrs : r.data.toList.length = r.size := by simp
  asm_exec
  all_goals simp only [List.length_append, length_upTo, List.length_drop] at h_pre₄
  case bound =>
    rw [length_upTo]
    lia
  simp only [UInt64.toNat_toBitVec, h_pre₂] at h_pre₆
  rw [stored_carry _ _ _ _ h_pre₅, ← leBytes_eq, splice _ _ _ (length_upTo _ _),
    List.drop_eq_nil_of_le (by simp; lia), List.append_nil, h_pre₁] at h_pre₆
  exact h_pre₆

open scoped AsmExtern.InPlace

/-- **`submul1` updates its argument in place**, or leaves for the fallback with the call intact. -/
theorem sm_implements :
    ImplementsInPlace sm.prog "submul1" "asm_extern__fallback_AsmExternTests_SubMul1_submul1"
      [.bmi2, .adx] submul1.proto := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  rintro inst hal fb hfb fa R ra sa hsa t g ⟨ht, hfa⟩
  obtain ⟨v, r⟩ := g
  have h1 : sm.prog.toExecutable.addrOf 1 = inst.start := by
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
    -- the gate: to the stub if the flag is 0
    obtain ⟨b, hb⟩ : ∃ b, s.dmem[fa.toBitVec]? = some b :=
      ⟨_, Std.ExtHashMap.getElem?_eq_some_getElem (hdmem ▸ hfa.1)⟩
    refine .step _ _ (gate_step (k := 3) rfl (by decide)
      (lookup_inPlaceExt (by decide) (by decide)) hb (.inl ⟨⟨hfa.1, hfa.2.1⟩, fun h => absurd h hfa.2.2⟩) (Q := Eventually _ _) ?_) (fun _ h => h)
    rintro s hr' hz' hdf' hdm' -
    replace hregs := hr'.trans hregs
    replace hzmms := hz'.trans hzmms
    replace hdf := hdf'.trans hdf
    replace hdmem := hdm'.trans hdmem
    refine .step _ _ (jcc_step (k := 4) (j := 29) rfl (by decide) (Q := Eventually _ _) ?_ ?_)
      (fun _ h => h)
    · rintro -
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
    rintro -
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
    obtain ⟨hR, hSz, ⟨x, hx⟩, -⟩ := hmW
    have hx : ByteArray.At t.regs.rsi.toBitVec x mW := hx
    have pW1 : Part mW m1 := pW.trans (p5.trans (p4.trans (p3.trans p2)))
    have pW2 : Part mW m2 := pW.trans (p5.trans (p4.trans p3))
    have pRc1 : Part mRc m1 := pRc.trans (p5.trans (p4.trans (p3.trans p2)))
    have pRc2 : Part mRc m2 := pRc.trans (p5.trans (p4.trans p3))
    have pRc3 : Part mRc m3 := pRc.trans (p5.trans p4)
    have pWt : Part mW t.dmem := pW1.trans p1
    have inD : ∀ a, Region (t.regs.rdi.toBitVec + 24) r.size a → a ∈ mD := by
      rintro a ⟨i, hi, rfl⟩; rw [← hmD]; exact (mem_At_iff _ _ _).mpr ⟨i, by simpa using hi, rfl⟩
    have inS : ∀ a, ResSpan 0 t a → a ∈ mS := by
      obtain ⟨sb, hsl, hsb⟩ := hmS
      intro a ha; rw [← hsb]; exact (mem_At_iff _ _ _).mpr (hsl ▸ ha)
    have inK : ∀ a, Region t.regs.rsp.toBitVec 8 a → a ∈ mK := by
      rintro a ⟨i, hi, rfl⟩; rw [← hmK]
      exact (mem_At_iff _ _ _).mpr ⟨i, by simpa [Int.toBytes_length] using hi, rfl⟩
    have inRc : ∀ a, RcSpan t.regs.rdi.toBitVec a → a ∈ mRc := by
      rintro a ⟨i, hi, rfl⟩; rw [← hmRc]
      exact (mem_At_iff _ _ _).mpr ⟨i, by simpa [Int.toBytes_length] using hi, rfl⟩
    have inW : ∀ a, rdS t.regs.rdi.toBitVec t.regs.rsi.toBitVec x a → a ∈ mW := by
      rintro a (h | h | h)
      · exact SizeAt.mem hSz h
      · exact hx.mem_size h
      · exact hx.mem_data h
    have nW_D : ∀ a, a ∈ mW → a ∉ mD := fun a h h' => dD a h' (pW1.mem h)
    have nW_S : ∀ a, a ∈ mW → a ∉ mS := fun a h h' => dS a h' (pW2.mem h)
    have nW_Rc : ∀ a, a ∈ mW → a ∉ mRc := fun a h h' => dRc a h' h
    have nD_S : ∀ a, a ∈ mS → a ∉ mD := fun a h h' => dD a h' (pS.mem h)
    have nD_Rc : ∀ a, a ∈ mRc → a ∉ mD := fun a h h' => dD a h' (pRc1.mem h)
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
    have hrd : ∀ a, rdS t.regs.rdi.toBitVec t.regs.rsi.toBitVec x a →
        (a ∈ t.dmem ∧ ¬ RcSpan t.regs.rdi.toBitVec a) ∧ ¬ ResSpan 0 t a := fun a h =>
      ⟨⟨pWt.mem (inW a h), fun hr => nW_Rc a (inW a h) (inRc a hr)⟩,
        fun hs => nW_S a (inW a h) (inS a hs)⟩
    have hwr : ∀ a, Region (t.regs.rdi.toBitVec + 24) r.size a →
        (bodySpans 0 t (1, r)).2 a ∧ ¬ ResSpan 0 t a := fun a h =>
      ⟨⟨.inr ⟨rfl, h⟩, fun hr => nD_Rc a (inRc a hr) (inD a h)⟩, fun hs => nD_S a (inS a hs) (inD a h)⟩
    have hsp1 : ∀ (u : MachineData) a, rdS t.regs.rdi.toBitVec t.regs.rsi.toBitVec x a →
        (stepSpans 0 t (1, r) u).1 a := fun _ a h => ⟨(hrd a h).1, fun hs => absurd hs (hrd a h).2⟩
    have hsp2 : ∀ (u : MachineData) a, Region (t.regs.rdi.toBitVec + 24) r.size a →
        (stepSpans 0 t (1, r) u).2 a := fun _ a h => ⟨(hwr a h).1, fun hs => absurd hs (hwr a h).2⟩
    have hj30 : sm.prog[30]? =
        some (.instr (jmpInstr "asm_extern__fallback_AsmExternTests_SubMul1_submul1")) := rfl
    letI : Kraken.WellFormedLayout (sm.prog.set 30 (.instr (jmpInstr ".Lfallback"))) :=
      setLayout sm.prog 30 (jmpInstr ".Lfallback") _ hj30
    have hg3 : (sm.prog.set 30 (.instr (jmpInstr ".Lfallback")))[3]? =
        some (.instr (Profile.gateInstr "asm_extern__cpu_bmi2_adx")) := rfl
    letI : Kraken.WellFormedLayout sm.body := setLayout _ 3 selfJmp _ hg3
    have hrunA := (sm_checks t.regs.rdi.toBitVec t.regs.rsi.toBitVec r x).run s
      ⟨by rw [hregs], by rw [hregs], by rw [hregs, hdmem]; exact hBA,
       by rw [hregs, hdmem]; exact hx.part pWt⟩
    rw [show (Loc.idx 5).index sm.body = 5 from rfl, setLayout_addrOf, setLayout_addrOf] at hrunA
    have hrunA' := (bridgeGate (inPlaceExt "asm_extern__fallback_AsmExternTests_SubMul1_submul1" fb
        [.bmi2, .adx] fa) (m := 29)
      hj30 (by decide) (addrOf_succ_label (k := 29) rfl).symm hg3 (by decide) hrunA).checkedSWith_of
      (sp := stepSpans 0 t (1, r)) hsp1 hsp2
    refine eventually_trans _ _ _ _ hrunA' ?_
    rintro ⟨s1, pc⟩ ⟨e, he, hpc, hrdi, hrsi, hrdx, hrcx, hr8, hr9, hrsp, hsaved, hzm, hdf1, hdm1, hsz⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    dsimp only at hpc hrdi hrsi hrdx hrcx hr8 hr9 hrsp hsaved hzm hdf1 hdm1 hsz
    rcases he with rfl | rfl
    · simp only [Exit.At] at hpc
      rw [show labelIdx sm.body ".Lfallback" = 29 by decide, setLayout_addrOf, setLayout_addrOf]
        at hpc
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
      obtain ⟨hsz1, hsz8, hszx⟩ := hsz rfl
      have hρ : s1.regs.rsp.toBitVec = t.regs.rsp.toBitVec := by rw [hrsp, hregs]
      obtain ⟨n, hrn⟩ : ∃ n, r.size = 8 * (n + 1) := ⟨r.size / 8 - 1, by lia⟩
      obtain ⟨F, hF⟩ : ∃ F : Mem 64 → Prop, F =
          Reserve 0 t.regs.rsp.toBitVec ⋆ (RetCell ra t.regs.rsp.toBitVec ⋆ (Consts sm.prog ⋆
            (StackArgs sa t.regs.rsp.toBitVec ⋆ (RcCell t.regs.rdi.toBitVec 1 ⋆
              WithPre R fun m => SizeAt t.regs.rdi.toBitVec r m ∧
                SysVFn.Pre (ByteArray → UInt64 → ByteArray) (restArgs t sa) m)))) :=
        ⟨_, rfl⟩
      have hmu : s1.dmem =⋆ Eq (r.data.toList.At (t.regs.rdi.toBitVec + 24)) ⋆ F := by
        subst hF
        rw [hdm1, hdmem]
        exact hE
      have hdx : ∀ a, Foot t.regs.rsi.toBitVec x a →
          ¬ Region (t.regs.rdi.toBitVec + 24) (8 * (n + 1)) a :=
        fun a hf hr => nW_D a (foot_mem hx hf) (inD a (by rw [hrn]; exact hr))
      have hB := ((sm_setup t.regs.rdi.toBitVec t.regs.rsi.toBitVec r x t.regs.rdx n F hrn).seq
        (BlockC.loopMem (fun s => s.regs.rcx.toNat) (fun _ => ())
          (fun _ s' _ => LoopInv (t.regs.rdi.toBitVec + 24) t.regs.rsi.toBitVec
            r x t.regs.rdx n F s' ∧ s'.regs.r10.toNat = 8 * n)
          (sm_iter t.regs.rdi.toBitVec (t.regs.rdi.toBitVec + 24) t.regs.rsi.toBitVec r x
            t.regs.rdx n F hrn (by lia) hdx))
        (fun _ _ _ h => h.2)).seq
        (sm_tail t.regs.rdi.toBitVec (t.regs.rdi.toBitVec + 24) t.regs.rsi.toBitVec r x
          t.regs.rdx n F rfl)
        (fun _ s' _ h => by
          obtain ⟨_, _, _, ⟨h2, -, -, -, -, h7, h8, h9, -, h11⟩, h13⟩ := h
          rw [h13, show 8 * n / 8 = n by lia] at h8 h9 h11
          exact ⟨h2, h13, h7, h8, h9, h11⟩)
      have hrunB := hB.run s1
        ⟨by rw [hrdi, hregs], by rw [hrsi, hregs], by rw [hrdx, hregs], by lia, by lia,
         by rw [hrsi, hregs, hdm1, hdmem]; exact hx.part pWt, hmu⟩
      rw [show (Loc.idx 12).index sm.body = 12 from rfl, setLayout_addrOf, setLayout_addrOf]
        at hrunB
      have hrunB' := (bridgeGate (inPlaceExt "asm_extern__fallback_AsmExternTests_SubMul1_submul1" fb
        [.bmi2, .adx] fa) (m := 29)
        hj30 (by decide) (addrOf_succ_label (k := 29) rfl).symm hg3 (by decide) hrunB).checkedSWith_of
        (sp := stepSpans 0 t (1, r)) hsp1 (fun u a h => hsp2 u a (by rw [hrn]; exact h))
      refine eventually_trans _ _ _ _ hrunB' ?_
      rintro ⟨w, pc⟩ ⟨e, he, hpc, s', ⟨s'', ⟨hk1, -⟩, hk2, -⟩, hk3, hrax, hmw⟩
      simp only [List.mem_singleton] at he
      subst he
      simp only [Exit.At, setLayout_addrOf] at hpc
      subst hpc
      dsimp only at hk3 hrax hmw
      obtain ⟨hwsp, hwsaved, hwdf, hwout⟩ := (hk1.trans hk2).trans hk3
      have hwρ : w.regs.rsp.toBitVec = t.regs.rsp.toBitVec := by rw [hwsp, hρ]
      have hmf := hF ▸ hmw
      have hmz := ret_frame hmf (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun _ h => h)
      refine .step _ _ (retWith_step (k := 37) rfl (by rw [hwρ]; exact hmz) ?_
        (Q := fun u => u = _) rfl) ?_
      · intro i hi
        rw [hwρ]
        exact .inl ⟨⟨(pK.trans (p2.trans p1)).mem (inK _ ⟨i, hi, rfl⟩),
          fun hr => nK_Rc _ (inRc _ hr) (inK _ ⟨i, hi, rfl⟩)⟩,
          fun hs => absurd (inS _ hs) (nK_S _ (inK _ ⟨i, hi, rfl⟩))⟩
      rintro _ rfl
      have hsize : ∀ x' c, (submul1.proto r x' c).size = r.size := fun x' c =>
        proto_size (subMulOp r x' c) r n hrn
      have hres : (submul1.proto r x t.regs.rdx).data.toList = _ :=
        proto_eq (subMulOp r x t.regs.rdx) r n hrn
      have hresl : ((upTo (subMulOp r x t.regs.rdx) n).1 ++ leBytes 8 (upTo (subMulOp r x t.regs.rdx) n).2).length =
          r.size := by
        simp only [List.length_append, length_upTo, length_leBytes]; lia
      have hzrax : ({ w with regs := w.regs.set64 .rsp (w.regs.get64 .rsp + 8) } :
          MachineData).regs.rax = t.regs.rdi := by
        apply UInt64.toBitVec_inj.mp
        simpa [Reg64s.set64] using hrax
      refine .done _ (.inl ⟨rfl, rfl, hzrax, ?_, ⟨?_, ?_, ?_, ?_⟩, ?_⟩)
      · show Outside _ t.dmem w.dmem
        rw [hdm1, hdmem] at hwout
        exact Outside.mono (fun a h => (hwr a (by rw [hrn]; exact h)).1) hwout
      · simp [Reg64s.set64, Reg64s.get64, hwρ]
      · exact hwdf.trans (hdf1.trans (hdf.trans htdf))
      · have h0 : SysV.SavedRegs t s1 := by simpa [SysV.SavedRegs, hregs] using hsaved
        obtain ⟨a1, b1, c1, d1, e1, f1⟩ := h0
        obtain ⟨a2, b2, c2, d2, e2, f2⟩ := hwsaved
        exact ⟨a2.trans a1, b2.trans b1, c2.trans c1, d2.trans d1, e2.trans e1, f2.trans f1⟩
      · show (Owned 8 t.regs.rsp.toBitVec ⋆ _) w.dmem
        refine ret_frame (D' := Owned r.size (t.regs.rdi.toBitVec + 24))
          (S' := Reserve 0 t.regs.rsp.toBitVec) (K' := Owned 8 t.regs.rsp.toBitVec) (W' := R) hmf
          (fun _ h => ⟨_, hresl, h⟩) (fun _ h => h)
          (fun _ h => ⟨_, Int.toBytes_length _ _, h⟩) (fun _ h => h.1)
      · intro x' hx' c hc
        have hx'' : x = x' := (hx.part pWt).unique hx'
        subst hx''
        have hc' : c = t.regs.rdx := by
          apply UInt64.toBitVec_inj.mp
          have h2 : t.regs.rdx.toBitVec.setWidth 64 = c.toBitVec := hc
          simpa using h2.symm
        subst hc'
        rw [InPlace.spec_ret]
        show ByteArray.At (({ w with regs := w.regs.set64 .rsp (w.regs.get64 .rsp + 8) } :
          MachineData).regs.rax.toBitVec) _ w.dmem
        rw [hzrax]
        obtain ⟨mW', ⟨-, hSz', -⟩, hpW'⟩ := sep_last hmf
        refine SizeAt.byteArray_at (m' := mW') ⟨?_, ?_⟩ hpW' ?_
        · rw [hsize]; exact hSz'.1
        · rw [hsize]; exact hSz'.2
        · have := bytesAt_of_sep hmf (by rw [hT24, hresl]; lia)
          rw [hT24, ← hres] at this; exact this

theorem sm_layout : layoutOk sm.prog = true := by decide +kernel

/-- The certificate. -/
theorem sm_certified :
    CertifiedInPlace sm.prog "submul1" "asm_extern__fallback_AsmExternTests_SubMul1_submul1" submul1.proto 0 0
      [.bmi2, .adx] :=
  ⟨sm_implements, sm_admits, sm_layout⟩

/-- `submul1`, implemented by `sm.prog` behind the CPU feature gate. -/
@[asm_extern sm_implements] def submul1 := submul1.proto

/-- The closed gate for the certified `submul1` (`CertifiedInPlace.gate_closed`): with the flag byte
0, the run is at the fallback within 5 steps, with the entry state, and runs no capability row. -/
example [L : Kraken.WellFormedLayout sm.prog] (fb fa : Int64) (t : MachineData) {v : Int32}
    {F : Mem 64 → Prop} (hm : t.dmem =⋆ RcCell t.regs.rdi.toBitVec v ⋆ F)
    (hb : t.dmem[fa.toBitVec]? = some 0) :=
  sm_certified.gate_closed (by decide) fb fa t hm hb

/-- The stack-frame theorem for `submul1`, with the stub at index 30, from the statement and the
profile check with `[.bmi2, .adx]`: every step before the first return or the stub is at an
instruction that the profile admits with BMI2 and ADX, in the run with the flag bound at `fa`. -/
example [L : Kraken.WellFormedLayout sm.prog] (hal : ConstsAligned sm.prog)
    (fb : Int64) (hfb : ¬ Kraken.Program.ContainsAddr sm.prog fb) (fa : Int64) (R : Mem 64 → Prop)
    (ra : Int64) (hra : ¬ Kraken.Program.ContainsAddr sm.prog ra) (t : MachineData)
    (g : Int32 × ByteArray) (ht : PreInPlace 0 sm.prog R (ByteArray → UInt64 → ByteArray) [] ra t g)
    (hfa : GateByte [.bmi2, .adx] 0 fa t) :=
  sm_implements.firstReturn sm_admits hal fb hfb fa R ra hra [] rfl t g ht hfa (js := 30) rfl

/-- The closed gate for `submul1`, from the profile check with `[.bmi2, .adx]`: from the entry, with the flag
byte 0, the run is at the fallback within 5 steps, and runs no capability row on the way. -/
example [L : Kraken.WellFormedLayout sm.prog] (fb fa : Int64) (t : MachineData) {v : Int32}
    {F : Mem 64 → Prop} (hm : t.dmem =⋆ RcCell t.regs.rdi.toBitVec v ⋆ F)
    (hb : t.dmem[fa.toBitVec]? = some 0) :=
  admitsInPlace_gate_closed sm_admits (by decide) fb fa t hm hb

/-! The theorems use only the standard axioms. -/

/-- info: 'AsmExternTests.SubMul1.sm_implements' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sm_implements

/-- info: 'AsmExtern.ImplementsInPlace.firstReturn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ImplementsInPlace.firstReturn

/-- info: 'AsmExtern.admitsInPlace_gate_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms admitsInPlace_gate_closed

/-! ## Non-vacuity -/

section NonVacuity
open Std.ExtHashMap LeanObjectModel

/-- The entry state of the non-vacuity theorems: that of `objCall_satisfiable` with the objects
`nvMem v`, `r` at `objAddr` in `rdi`, the empty `x` at `nvB` in `rsi`, and `v = 3` in `rdx`. -/
def nvState (v : Int32) (ra : Int64) : MachineData :=
  let t := objEntryState sm.prog 0 0 ra (nvMem v)
  { t with regs := { t.regs with rsi := ⟨nvB⟩, rdx := 3 } }

/-- **Non-vacuity, the in-place path.** The count is 1, `r` has 8 bytes (no limb of the difference
and the borrow limb) and `x` is empty, so every size check passes. -/
theorem sm_pre_fast (ra : Int64) :
    @PreInPlace 0 sm.prog (mkLayout sm.prog sm_layout) (Eq nvSize)
      (ByteArray → UInt64 → ByteArray) _ [] ra (nvState 1 ra) (1, nvR) := by
  letI := mkLayout sm.prog sm_layout
  have ht := objCall_satisfiable sm.prog sm_layout 0 0 (by decide) (by decide) ra (nvMem_above 1)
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
  exact ⟨rfl, nv_sizeAt, ⟨_, nv_empty⟩, trivial⟩

/-- **Non-vacuity, the fallback path.** The same objects with a count `v ≠ 1`. -/
theorem sm_pre_shared (ra : Int64) (v : Int32) (hv : v ≠ 1) :
    @PreInPlace 0 sm.prog (mkLayout sm.prog sm_layout) (Eq (nvData.union nvSize))
      (ByteArray → UInt64 → ByteArray) _ [] ra (nvState v ra) (v, nvR) := by
  letI := mkLayout sm.prog sm_layout
  have ht := objCall_satisfiable sm.prog sm_layout 0 0 (by decide) (by decide) ra (nvMem_above v)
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
  exact ⟨rfl, nv_r, ⟨_, he⟩, trivial⟩

/-- **Non-vacuity, the gate.** A flag byte for the entry states: the first byte of the size field
of `r`, at `objAddr + 8`, which is in the entry memory, outside the count cell and the empty
reservation, and holds 8 (`sm_gate_open`), so the gate lets the entry states through. -/
theorem sm_gate_byte (ra : Int64) (v : Int32) :
    GateByte [.bmi2, .adx] 0 (Int64.ofBitVec (objAddr + 8)) (nvState v ra) := by
  simp only [GateByte, Int64.toBitVec_ofBitVec]
  refine ⟨?_, ?_, ?_⟩
  · simp only [nvState, objEntryState, nvMem, nvSize, Std.ExtHashMap.union_eq,
      Std.ExtHashMap.mem_union_iff]
    exact .inr (.inr (.inr (.inl ((mem_At_iff _ _ _).mpr ⟨0, by simp [Int.toBytes_length], by
      simp⟩))))
  · rintro ⟨i, hi, h⟩
    simp only [nvState, objEntryState, objAddr] at h
    rw [show (UInt64.ofNat (2 ^ 33)).toBitVec = BitVec.ofNat 64 (2 ^ 33) from rfl] at h
    bv_omega
  · rintro ⟨i, hi, -⟩
    exact absurd hi (Nat.not_lt_zero _)

/-- The flag byte of `sm_gate_byte` is 8, not 0. -/
theorem sm_gate_open (ra : Int64) (v : Int32) : (nvState v ra).dmem[objAddr + 8]? = some 8 := by
  simp only [nvState, objEntryState, nvMem, nvSize, union_eq, getElem?_union]
  rw [get?_At _ _ _ (by simp [Int.toBytes_length]), get?_At _ _ _ (by simp [Int.toBytes_length])]
  simp only [BitVec.sub_self, BitVec.toNat_zero]
  rw [show (objAddr + 8 - (nvB + 8)).toNat = 2 ^ 64 - 64 by simp [objAddr, nvB]]
  simp [Int.toBytes]
  rfl

end NonVacuity

end AsmExternTests.SubMul1
