/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

import Kraken.Tactics
import Kraken.SeparationTactics
import Kraken.X64.Parser
public import AsmExternal
import AsmExternalTests.Objects
import all Kraken.X64.Semantics
import all Kraken.Mem

/-! # Borrowed arrays of scalars (`docs/objects.md`)

An `Array` is a `lean_array_object` whose elements are `lean_object*` words (`leanArray`).

* `sumU8` and `sumU32`, one program (`sumBoxedProg`) over a borrowed `Array UInt8` or
  `Array UInt32`, whose element words are boxed scalars `2 * x + 1`: the sum of the elements,
  each word shifted right by one. `sumBoxed_impl` proves it for any element type boxed that way.
* `sumU64`, over a borrowed `Array UInt64`: each element word points to a box, read at offset 8.
* `xorF`, over a borrowed `Array Float`: as `sumU64`, and the box holds some binary64 encoding
  of the element, so the routine canonicalizes NaN patterns before it combines them.
* Regressions for reads outside the footprint (`docs/objects.md` §6): `readPastA` (the first
  element word of an empty array) and `readBoxRc` (the reference count in the header of the box
  of the first element of `#[0]`, whose footprint `boxMem` holds the size, the element word and
  the value only) have no specification: the read leaves the memory.

All four routines are proved with a loop invariant, and the attribute admits each.
-/

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.Stack AsmExternal

public section

namespace AsmExternalTests.Arrays

/-! ## Boxed scalars -/

/-- Adds `w >>> 1` for each element word `w`, at `24 + 8 * i`. -/
def sumBoxedProg : Program := ⸨prog|
sumBoxed:
  movq 8(%rdi), %rcx
  xorl %eax, %eax
  xorl %edx, %edx
loop:
  cmpq %rcx, %rdx
  je done
  movq 24(%rdi,%rdx,8), %r9
  shrq $1, %r9
  addq %r9, %rax
  incq %rdx
  jmp loop
done:
  ret
⸩

theorem sumBoxed_admits : FloatProfile.admits sumBoxedProg "sumBoxed" = true := by decide +kernel

theorem ofBytes_word (v : UInt64) :
    BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 v.toNat)) = v.toBitVec := by
  apply BitVec.eq_of_toNat_eq
  rw [ofBytes_toBytes]
  have := v.toNat_lt
  simp only [Int.take, BitVec.toNat_ofInt, UInt64.toNat_toBitVec]
  omega

/-- The word at `p + 24 + 8 * i` of a run of words `ws` at `p + 24`. -/
theorem word_of_bytes (ws : List UInt64) (i : Nat) (hlt : i < ws.length) :
    BitVec.ofInt 64 (Int.ofBytes (List.take 8 (List.drop (8 * i) (wordBytes ws)))) =
      ws[i].toBitVec := by
  rw [wordBytes_slice ws i hlt]
  apply BitVec.eq_of_toNat_eq
  rw [ofBytes_toBytes]
  have := ws[i].toNat_lt
  simp only [Int.take, BitVec.toNat_ofInt, UInt64.toNat_toBitVec]
  omega

/-- One iteration, from `loop:` back to `loop:` or on to `done:`. -/
theorem sumBoxed_loop_body [WellFormedLayout sumBoxedProg] (s : MachineData) (ws : List UInt64)
    (i : Nat)
    {R0 : Mem 64 → Prop} (h : s.dmem =⋆ Eq ((wordBytes ws).At (s.regs.rdi.toBitVec + 24)) ⋆ R0)
    (hn : 8 * ws.length < 2 ^ 64)
    (hrcx : s.regs.rcx.toNat = ws.length) (hrdx : s.regs.rdx.toNat = i) (hi : i ≤ ws.length) :
    Eventually (step1 sumBoxedProg.toExecutable)
      (fun st => st.data.regs.rdi = s.regs.rdi ∧ st.data.regs.rcx = s.regs.rcx ∧
        st.data.regs.rsp = s.regs.rsp ∧ st.data.df = s.df ∧
        SysV.SavedRegs s st.data ∧ st.data.dmem = s.dmem ∧
        ((i = ws.length ∧ st.pc = sumBoxedProg.toExecutable.addrOf 12 ∧
            st.data.regs.rax = s.regs.rax) ∨
         (∃ hlt : i < ws.length, st.pc = sumBoxedProg.toExecutable.addrOf 4 ∧
           st.data.regs.rdx = s.regs.rdx + 1 ∧
           st.data.regs.rax = s.regs.rax + ws[i] >>> 1)))
      ⟨s, sumBoxedProg.toExecutable.addrOf 4⟩ := by
  sym =>
  kstep 2
  tactic =>
  rename_i v status
  have hv : v = s.regs.rdx.toBitVec - s.regs.rcx.toBitVec := by grind
  by_cases hin : i = ws.length
  · have hc : (v == BitVec.zero 64) = true := by
      have e : s.regs.rdx.toBitVec = s.regs.rcx.toBitVec :=
        BitVec.eq_of_toNat_eq (show s.regs.rdx.toNat = s.regs.rcx.toNat by omega)
      rw [hv, e]; simp [BitVec.zero]
    simp only [hc, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact .done _ ⟨rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, .inl ⟨hin, rfl, rfl⟩⟩
  · have hc : (v == BitVec.zero 64) = false := by
      rw [hv]; simp only [BitVec.zero, beq_eq_false_iff_ne]
      intro h0
      have := congrArg BitVec.toNat h0
      have h1 : s.regs.rdx.toBitVec.toNat = i := hrdx
      have h2 : s.regs.rcx.toBitVec.toNat = ws.length := hrcx
      rw [BitVec.toNat_sub, h1, h2] at this
      simp at this
      omega
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    have hlt : i < ws.length := by omega
    have hm8 : BitVec.ofInt 64 (s.regs.rdx.toBitVec.toInt * 8) = s.regs.rdx.toBitVec * 8#64 := by
      apply BitVec.eq_of_toInt_eq
      simp [BitVec.toInt_mul]
    have e : s.regs.rdi.toBitVec + BitVec.ofInt 64 (s.regs.rdx.toBitVec.toInt * 8) + 24#64 -
        (s.regs.rdi.toBitVec + 24) = s.regs.rdx.toBitVec * 8#64 := by rw [hm8]; bv_omega
    have hidx : (s.regs.rdi.toBitVec + BitVec.ofInt 64 (s.regs.rdx.toBitVec.toInt * 8) + 24#64 -
        (s.regs.rdi.toBitVec + 24)).toNat = 8 * i := by
      rw [e, BitVec.toNat_mul]
      have : s.regs.rdx.toBitVec.toNat = i := hrdx
      simp only [this, BitVec.toNat_ofNat]
      omega
    have hin' : (s.regs.rdi.toBitVec + BitVec.ofInt 64 (s.regs.rdx.toBitVec.toInt * 8) + 24#64 -
        (s.regs.rdi.toBitVec + 24)).toNat + 8 ≤ (wordBytes ws).length := by
      rw [hidx, wordBytes_length]; omega
    sym =>
    kstep 1
    case h_mem => tactic =>
      simp (config := { zetaDelta := true })
      exact AsmExternal.FloatStep.consts_slice h (by rw [wordBytes_length]; omega) hin'
    case h_len => exact AsmExternal.FloatStep.slice_length hin'
    kstep 4
    tactic =>
    refine .done _ ⟨rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl,
      .inr ⟨hlt, rfl, ?_, ?_⟩⟩
    · simp (config := { zetaDelta := true })
    · simp (config := { zetaDelta := true }) only [hidx, word_of_bytes ws i hlt]
      apply UInt64.toBitVec_inj.mp
      simp only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq,
        UInt64.toBitVec_add, UInt64.toBitVec_shiftRight]
      rw [BitVec.add_comm]
      rfl

/-- The sum of `val` over the first `i` elements: the loop invariant. -/
def sumTake {α : Type} (val : α → UInt64) (xs : List α) (i : Nat) : UInt64 :=
  (xs.take i).foldl (fun n x => n + val x) 0

theorem sumTake_succ {α : Type} (val : α → UInt64) (xs : List α) (i : Nat) (h : i < xs.length) :
    sumTake val xs (i + 1) = sumTake val xs i + val xs[i] := by
  simp only [sumTake, List.take_add_one, List.getElem?_eq_getElem h, Option.toList_some,
    List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- The routine computes the sum of `val` over the elements of an array whose elements are boxed
so that the word `w` of an element `x` has `w >>> 1 = val x`. -/
theorem sumBoxed_impl {α : Type} [SysVBoxed α] [SysVObj (Array α)]
    (hAt : ∀ p (a : Array α) m, SysVObj.At p a m → leanArray p a.toList m) (L : SysVBoxed.Lawful α)
    (val : α → UInt64) (hval : ∀ w x m, SysVBoxed.Boxed w x m → w >>> 1 = val x) :
    ImplementsFloat sumBoxedProg "sumBoxed"
      (fun a : @& Array α => a.foldl (fun n x => n + val x) 0) := by
  refine ImplementsFloat.introPre (by decide) (by decide) (by decide) ?_
  intro _ R ra sa hsa
  obtain rfl := List.eq_nil_of_length_eq_zero hsa
  rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? rfl]
  intro t hcall
  obtain ⟨m0, ⟨⟨a0, ha0⟩, -⟩, hpart⟩ := SysV.Call.pre hcall
  have ha := (hAt _ _ _ ha0).part L hpart
  obtain ⟨hal, hdf, hmem⟩ := hcall
  simp only [stackArgs_nil, Std.ExtHashMap.emp_sep] at hmem
  generalize hxs : a0.toList = xs at ha
  obtain ⟨⟨hp0, -, hpn⟩, ⟨Rs, hsz⟩, ⟨ws, hwl, ⟨R0, hdat⟩, hb⟩⟩ := ha
  have hn : 8 * ws.length < 2 ^ 64 := by have := t.regs.rdi.toBitVec.isLt; omega
  let Q (st : MachineState) : Prop :=
    st.pc = sumBoxedProg.toExecutable.addrOf 12 ∧ st.data.regs.rax = sumTake val xs xs.length ∧
    st.data.regs.rsp = t.regs.rsp ∧ st.data.df = false ∧ SysV.SavedRegs t st.data ∧
    st.data.dmem = t.dmem
  refine eventually_trans _ Q _ _ ?_ ?_
  · sym =>
    kstep 1
    case h_mem => tactic => simp (config := { zetaDelta := true }); exact hsz
    case h_len => exact Int.toBytes_length _ _
    kstep 2
    tactic =>
    rename_i v1 _ v2 _
    have hv1 : v1 = 0 := by grind
    have hv2 : v2 = 0 := by grind
    refine tailrec_loop
      (onLoop := fun (i : Nat) st =>
        st.pc = sumBoxedProg.toExecutable.addrOf 4 ∧ i ≤ xs.length ∧
        st.data.regs.rdi = t.regs.rdi ∧ st.data.regs.rcx.toNat = xs.length ∧
        st.data.regs.rdx.toNat = i ∧ st.data.regs.rax = sumTake val xs i ∧
        st.data.regs.rsp = t.regs.rsp ∧
        st.data.df = false ∧ SysV.SavedRegs t st.data ∧ st.data.dmem = t.dmem)
      (onExit := fun _ => Q)
      (fun i' i => xs.length - i' < xs.length - i)
      (InvImage.wf (fun i => xs.length - i) Nat.lt_wfRel.wf) 0
      ⟨rfl, Nat.zero_le _, rfl, ?_, ?_, ?_, rfl, hdf, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
      ?_ (fun _ h => h)
    · show (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 ↑xs.length))).toNat = xs.length
      rw [ofBytes_toBytes]
      simp only [Int.take, BitVec.toNat_ofInt]
      omega
    · simp (config := { zetaDelta := true }) [hv2]
    · simp (config := { zetaDelta := true }) [hv1, sumTake]
    · rintro i ⟨s, pc⟩ ⟨hpc, hi, hrdi, hrcx, hrdx, hrax, hrsp, hdf', hsaved, hdm⟩
      dsimp only at hpc hi hrdi hrcx hrdx hrax hrsp hdf' hsaved hdm
      subst hpc
      have h : s.dmem =⋆ Eq ((wordBytes ws).At (s.regs.rdi.toBitVec + 24)) ⋆ R0 := by
        rw [hdm, hrdi]; exact hdat
      refine eventually_weaken _ _ _ _ ?_
        (sumBoxed_loop_body s ws i h hn (hwl ▸ hrcx) hrdx (hwl ▸ hi))
      rintro st ⟨hrdi', hrcx', hrsp', hdf'', hsaved', hdm', hcase⟩
      have hsaved_t : SysV.SavedRegs t st.data :=
        ⟨hsaved'.1.trans hsaved.1, hsaved'.2.1.trans hsaved.2.1,
         hsaved'.2.2.1.trans hsaved.2.2.1, hsaved'.2.2.2.1.trans hsaved.2.2.2.1,
         hsaved'.2.2.2.2.1.trans hsaved.2.2.2.2.1, hsaved'.2.2.2.2.2.trans hsaved.2.2.2.2.2⟩
      rcases hcase with ⟨hi', hpc', hrax'⟩ | ⟨hlt, hpc', hrdx', hrax'⟩
      · obtain rfl : i = xs.length := by omega
        exact .break ⟨hpc', hrax'.trans hrax, hrsp'.trans hrsp, hdf''.trans hdf', hsaved_t,
          hdm'.trans hdm⟩
      · refine .loop (i + 1) ⟨hpc', by omega, hrdi'.trans hrdi, by rw [hrcx']; exact hrcx, ?_,
          ?_, hrsp'.trans hrsp, hdf''.trans hdf', hsaved_t, hdm'.trans hdm⟩
          (by omega) (fun _ h => h)
        · rw [hrdx', UInt64.toNat_add, hrdx]; simp; omega
        · rw [hrax', hrax, sumTake_succ val xs i (by omega),
            hval _ _ _ (hb i hlt (by omega))]
  · rintro ⟨s, pc⟩ ⟨hpc, hrax, hrsp, hdf', hsaved, hdm⟩
    dsimp only at hpc hrax hrsp hdf' hsaved hdm
    subst hpc
    have h_ret : s.dmem =⋆ RetCell ra s.regs.rsp.toBitVec ⋆
        (Owned 0 (s.regs.rsp.toBitVec - 0#64) ⋆ (Consts sumBoxedProg ⋆ R)) := by
      rw [hdm, hrsp]
      exact Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => Std.ExtHashMap.sep_mono
        (fun _ h => h) (fun _ h => Std.ExtHashMap.sep_mono (fun _ h => h)
          (fun _ (h : WithPre R _ _) => h.1) h) h) hmem
    sym => kstep; tactic =>
    refine .done _ ⟨?_, ⟨?_, hdf', hsaved, ?_⟩, ?_⟩
    · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
    · simp (config := { zetaDelta := true }) [hrsp]
    · simp only [stackArgs_nil, Std.ExtHashMap.emp_sep]
      rw [← hrsp]
      exact Owned.intro h_ret (Int.toBytes_length _ _)
    · intro x hx
      have hxa : x.toList = xs :=
        leanArray.unique L (hAt _ _ _ hx) (hxs ▸ (hAt _ _ _ ha0).part L hpart)
      change Holds _ _
      rw [holds_uint64]
      show s.regs.rax = _
      show _ = Array.foldl _ _ x
      rw [hrax, ← Array.foldl_toList, hxa, sumTake, List.take_length]

def sumU8_prototype (a : @& Array UInt8) : UInt64 := a.foldl (fun n x => n + x.toUInt64) 0

def sumU32_prototype (a : @& Array UInt32) : UInt64 := a.foldl (fun n x => n + x.toUInt64) 0

theorem boxedScalar_shift {w : UInt64} {x : Nat} (h : boxedScalar w x) :
    w >>> 1 = UInt64.ofNat x := by
  unfold boxedScalar at h
  apply UInt64.toNat_inj.mp
  have := w.toNat_lt
  have e : (1 : UInt64).toNat % 64 = 1 := rfl
  rw [UInt64.toNat_shiftRight, h, Nat.shiftRight_eq_div_pow, UInt64.toNat_ofNat', e]
  omega

theorem sumU8_spec : ImplementsFloat sumBoxedProg "sumBoxed" sumU8_prototype :=
  sumBoxed_impl (fun _ _ _ h => h) SysVBoxed.lawfulUInt8 UInt8.toUInt64 fun _ x _ h => by
    rw [boxedScalar_shift h]; exact UInt64.toNat_inj.mp (by simp)

theorem sumU32_spec : ImplementsFloat sumBoxedProg "sumBoxed" sumU32_prototype :=
  sumBoxed_impl (fun _ _ _ h => h) SysVBoxed.lawfulUInt32 UInt32.toUInt64 fun _ x _ h => by
    rw [boxedScalar_shift h]; exact UInt64.toNat_inj.mp (by simp)

@[asm_extern sumU8_spec] def sumU8 := sumU8_prototype
@[asm_extern sumU32_spec] def sumU32 := sumU32_prototype

/-! ## Boxed 64-bit values -/

/-- Adds the eight bytes at offset 8 of the box each element word points to. -/
def sumU64Prog : Program := ⸨prog|
sumU64:
  movq 8(%rdi), %rcx
  xorl %eax, %eax
  xorl %edx, %edx
loop:
  cmpq %rcx, %rdx
  je done
  movq 24(%rdi,%rdx,8), %r9
  movq 8(%r9), %r9
  addq %r9, %rax
  incq %rdx
  jmp loop
done:
  ret
⸩

theorem sumU64_admits : FloatProfile.admits sumU64Prog "sumU64" = true := by decide +kernel

/-- The address `8(%r9)`, for `r9` the word `b`. -/
theorem box_addr (b : BitVec 64) :
    BitVec.setWidth 64 (BitVec.ofInt 64 (BitVec.ofNat 64 b.toNat).toInt + BitVec.ofInt 64 0 +
      BitVec.ofInt 64 (Int64.toInt 8)) = b + 8 := by
  simp [BitVec.ofInt_toInt]

/-- One iteration, from `loop:` back to `loop:` or on to `done:`. Element `i` is the word `ws[i]`,
a pointer to a box holding some `v` (`boxedWord`), which the iteration adds. -/
theorem sumU64_loop_body [WellFormedLayout sumU64Prog] (s : MachineData) (ws : List UInt64)
    (i : Nat)
    {R0 : Mem 64 → Prop} (h : s.dmem =⋆ Eq ((wordBytes ws).At (s.regs.rdi.toBitVec + 24)) ⋆ R0)
    (hn : 8 * ws.length < 2 ^ 64)
    (hrcx : s.regs.rcx.toNat = ws.length) (hrdx : s.regs.rdx.toNat = i) (hi : i ≤ ws.length)
    (hbox : ∀ hlt : i < ws.length, ∃ v, boxedWord ws[i] v s.dmem) :
    Eventually (step1 sumU64Prog.toExecutable)
      (fun st => st.data.regs.rdi = s.regs.rdi ∧ st.data.regs.rcx = s.regs.rcx ∧
        st.data.regs.rsp = s.regs.rsp ∧ st.data.df = s.df ∧
        SysV.SavedRegs s st.data ∧ st.data.dmem = s.dmem ∧
        ((i = ws.length ∧ st.pc = sumU64Prog.toExecutable.addrOf 12 ∧
            st.data.regs.rax = s.regs.rax) ∨
         (∃ hlt : i < ws.length, st.pc = sumU64Prog.toExecutable.addrOf 4 ∧
           st.data.regs.rdx = s.regs.rdx + 1 ∧
           ∀ v, boxedWord ws[i] v s.dmem → st.data.regs.rax = s.regs.rax + v)))
      ⟨s, sumU64Prog.toExecutable.addrOf 4⟩ := by
  sym =>
  kstep 2
  tactic =>
  rename_i v status
  have hv : v = s.regs.rdx.toBitVec - s.regs.rcx.toBitVec := by grind
  by_cases hin : i = ws.length
  · have hc : (v == BitVec.zero 64) = true := by
      have e : s.regs.rdx.toBitVec = s.regs.rcx.toBitVec :=
        BitVec.eq_of_toNat_eq (show s.regs.rdx.toNat = s.regs.rcx.toNat by omega)
      rw [hv, e]; simp [BitVec.zero]
    simp only [hc, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact .done _ ⟨rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, .inl ⟨hin, rfl, rfl⟩⟩
  · have hc : (v == BitVec.zero 64) = false := by
      rw [hv]; simp only [BitVec.zero, beq_eq_false_iff_ne]
      intro h0
      have := congrArg BitVec.toNat h0
      have h1 : s.regs.rdx.toBitVec.toNat = i := hrdx
      have h2 : s.regs.rcx.toBitVec.toNat = ws.length := hrcx
      rw [BitVec.toNat_sub, h1, h2] at this
      simp at this
      omega
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    have hlt : i < ws.length := by omega
    obtain ⟨v0, hb0⟩ := hbox hlt
    have ⟨_, R1, hv0⟩ := hb0
    have hm8 : BitVec.ofInt 64 (s.regs.rdx.toBitVec.toInt * 8) = s.regs.rdx.toBitVec * 8#64 := by
      apply BitVec.eq_of_toInt_eq
      simp [BitVec.toInt_mul]
    have e : s.regs.rdi.toBitVec + BitVec.ofInt 64 (s.regs.rdx.toBitVec.toInt * 8) + 24#64 -
        (s.regs.rdi.toBitVec + 24) = s.regs.rdx.toBitVec * 8#64 := by rw [hm8]; bv_omega
    have hidx : (s.regs.rdi.toBitVec + BitVec.ofInt 64 (s.regs.rdx.toBitVec.toInt * 8) + 24#64 -
        (s.regs.rdi.toBitVec + 24)).toNat = 8 * i := by
      rw [e, BitVec.toNat_mul]
      have : s.regs.rdx.toBitVec.toNat = i := hrdx
      simp only [this, BitVec.toNat_ofNat]
      omega
    have hin' : (s.regs.rdi.toBitVec + BitVec.ofInt 64 (s.regs.rdx.toBitVec.toInt * 8) + 24#64 -
        (s.regs.rdi.toBitVec + 24)).toNat + 8 ≤ (wordBytes ws).length := by
      rw [hidx, wordBytes_length]; omega
    sym =>
    kstep 1
    case h_mem => tactic =>
      simp (config := { zetaDelta := true })
      exact AsmExternal.FloatStep.consts_slice h (by rw [wordBytes_length]; omega) hin'
    case h_len => exact AsmExternal.FloatStep.slice_length hin'
    kstep 1
    case h_mem => tactic =>
      simp (config := { zetaDelta := true }) only [hidx, word_of_bytes ws i hlt]
      rw [box_addr]
      exact hv0
    case h_len => exact Int.toBytes_length _ _
    kstep 3
    tactic =>
    refine .done _ ⟨rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl,
      .inr ⟨hlt, rfl, ?_, ?_⟩⟩
    · simp (config := { zetaDelta := true })
    · intro u hu
      obtain rfl := boxedWord.unique hb0 hu
      apply UInt64.toBitVec_inj.mp
      simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, UInt64.toBitVec_add, ofBytes_word]
      rw [BitVec.add_comm]

def sumU64_prototype (a : @& Array UInt64) : UInt64 := a.foldl (· + ·) 0

/-- The routine computes `sumU64_prototype`: each element word points to a box holding the
element, and the box is read at offset 8 only. -/
theorem sumU64_spec : ImplementsFloat sumU64Prog "sumU64" sumU64_prototype := by
  refine ImplementsFloat.introPre (by decide) (by decide) (by decide) ?_
  intro _ R ra sa hsa
  obtain rfl := List.eq_nil_of_length_eq_zero hsa
  rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? rfl]
  intro t hcall
  obtain ⟨m0, ⟨⟨a0, ha0⟩, -⟩, hpart⟩ := SysV.Call.pre hcall
  have ha := ha0.part SysVBoxed.lawfulUInt64 hpart
  obtain ⟨hal, hdf, hmem⟩ := hcall
  simp only [stackArgs_nil, Std.ExtHashMap.emp_sep] at hmem
  generalize hxs : a0.toList = xs at ha
  obtain ⟨⟨hp0, -, hpn⟩, ⟨Rs, hsz⟩, ⟨ws, hwl, ⟨R0, hdat⟩, hb⟩⟩ := ha
  have hn : 8 * ws.length < 2 ^ 64 := by have := t.regs.rdi.toBitVec.isLt; omega
  let Q (st : MachineState) : Prop :=
    st.pc = sumU64Prog.toExecutable.addrOf 12 ∧ st.data.regs.rax = sumTake id xs xs.length ∧
    st.data.regs.rsp = t.regs.rsp ∧ st.data.df = false ∧ SysV.SavedRegs t st.data ∧
    st.data.dmem = t.dmem
  refine eventually_trans _ Q _ _ ?_ ?_
  · sym =>
    kstep 1
    case h_mem => tactic => simp (config := { zetaDelta := true }); exact hsz
    case h_len => exact Int.toBytes_length _ _
    kstep 2
    tactic =>
    rename_i v1 _ v2 _
    have hv1 : v1 = 0 := by grind
    have hv2 : v2 = 0 := by grind
    refine tailrec_loop
      (onLoop := fun (i : Nat) st =>
        st.pc = sumU64Prog.toExecutable.addrOf 4 ∧ i ≤ xs.length ∧
        st.data.regs.rdi = t.regs.rdi ∧ st.data.regs.rcx.toNat = xs.length ∧
        st.data.regs.rdx.toNat = i ∧ st.data.regs.rax = sumTake id xs i ∧
        st.data.regs.rsp = t.regs.rsp ∧
        st.data.df = false ∧ SysV.SavedRegs t st.data ∧ st.data.dmem = t.dmem)
      (onExit := fun _ => Q)
      (fun i' i => xs.length - i' < xs.length - i)
      (InvImage.wf (fun i => xs.length - i) Nat.lt_wfRel.wf) 0
      ⟨rfl, Nat.zero_le _, rfl, ?_, ?_, ?_, rfl, hdf, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
      ?_ (fun _ h => h)
    · show (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 ↑xs.length))).toNat = xs.length
      rw [ofBytes_toBytes]
      simp only [Int.take, BitVec.toNat_ofInt]
      omega
    · simp (config := { zetaDelta := true }) [hv2]
    · simp (config := { zetaDelta := true }) [hv1, sumTake]
    · rintro i ⟨s, pc⟩ ⟨hpc, hi, hrdi, hrcx, hrdx, hrax, hrsp, hdf', hsaved, hdm⟩
      dsimp only at hpc hi hrdi hrcx hrdx hrax hrsp hdf' hsaved hdm
      subst hpc
      have h : s.dmem =⋆ Eq ((wordBytes ws).At (s.regs.rdi.toBitVec + 24)) ⋆ R0 := by
        rw [hdm, hrdi]; exact hdat
      refine eventually_weaken _ _ _ _ ?_
        (sumU64_loop_body s ws i h hn (hwl ▸ hrcx) hrdx (hwl ▸ hi)
          fun hlt => ⟨_, hdm ▸ hb i hlt (by omega)⟩)
      rintro st ⟨hrdi', hrcx', hrsp', hdf'', hsaved', hdm', hcase⟩
      have hsaved_t : SysV.SavedRegs t st.data :=
        ⟨hsaved'.1.trans hsaved.1, hsaved'.2.1.trans hsaved.2.1,
         hsaved'.2.2.1.trans hsaved.2.2.1, hsaved'.2.2.2.1.trans hsaved.2.2.2.1,
         hsaved'.2.2.2.2.1.trans hsaved.2.2.2.2.1, hsaved'.2.2.2.2.2.trans hsaved.2.2.2.2.2⟩
      rcases hcase with ⟨hi', hpc', hrax'⟩ | ⟨hlt, hpc', hrdx', hrax'⟩
      · obtain rfl : i = xs.length := by omega
        exact .break ⟨hpc', hrax'.trans hrax, hrsp'.trans hrsp, hdf''.trans hdf', hsaved_t,
          hdm'.trans hdm⟩
      · refine .loop (i + 1) ⟨hpc', by omega, hrdi'.trans hrdi, by rw [hrcx']; exact hrcx, ?_,
          ?_, hrsp'.trans hrsp, hdf''.trans hdf', hsaved_t, hdm'.trans hdm⟩
          (by omega) (fun _ h => h)
        · rw [hrdx', UInt64.toNat_add, hrdx]; simp; omega
        · rw [hrax' _ (hdm ▸ hb i hlt (by omega)), hrax, sumTake_succ id xs i (by omega)]
          rfl
  · rintro ⟨s, pc⟩ ⟨hpc, hrax, hrsp, hdf', hsaved, hdm⟩
    dsimp only at hpc hrax hrsp hdf' hsaved hdm
    subst hpc
    have h_ret : s.dmem =⋆ RetCell ra s.regs.rsp.toBitVec ⋆
        (Owned 0 (s.regs.rsp.toBitVec - 0#64) ⋆ (Consts sumU64Prog ⋆ R)) := by
      rw [hdm, hrsp]
      exact Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => Std.ExtHashMap.sep_mono
        (fun _ h => h) (fun _ h => Std.ExtHashMap.sep_mono (fun _ h => h)
          (fun _ (h : WithPre R _ _) => h.1) h) h) hmem
    sym => kstep; tactic =>
    refine .done _ ⟨?_, ⟨?_, hdf', hsaved, ?_⟩, ?_⟩
    · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
    · simp (config := { zetaDelta := true }) [hrsp]
    · simp only [stackArgs_nil, Std.ExtHashMap.emp_sep]
      rw [← hrsp]
      exact Owned.intro h_ret (Int.toBytes_length _ _)
    · intro x hx
      have hxa : x.toList = xs :=
        leanArray.unique SysVBoxed.lawfulUInt64 hx (hxs ▸ ha0.part SysVBoxed.lawfulUInt64 hpart)
      change Holds _ _
      rw [holds_uint64]
      show s.regs.rax = _
      show _ = Array.foldl _ _ x
      rw [hrax, ← Array.foldl_toList, hxa, sumTake, List.take_length]
      rfl


@[asm_extern sumU64_spec] def sumU64 := sumU64_prototype

/-! ## Boxed `Float` values -/

/-- The xor of the bit patterns (`Float.toBits`, so a NaN as `0x7ff8000000000000`) of the
elements. -/
def xorF_prototype (a : @& Array Float) : UInt64 := a.foldl (fun h x => h ^^^ x.toBits) 0

/-- Loads each element word at `24 + 8 * i`, then the eight bytes at offset 8 of the box it
points to; replaces a NaN pattern by the canonical `0x7ff8000000000000`, and xors it into
`rax`. -/
def xorFProg : Program := ⸨prog|
xorF:
  movq 8(%rdi), %rcx
  xorl %eax, %eax
  xorl %edx, %edx
  movabsq $0x7fffffffffffffff, %r8
  movabsq $0x7ff0000000000000, %r10
  movabsq $0x7ff8000000000000, %r11
loop:
  cmpq %rcx, %rdx
  je done
  movq 24(%rdi,%rdx,8), %r9
  movq 8(%r9), %r9
  movq %r9, %rsi
  andq %r8, %rsi
  cmpq %r10, %rsi
  jbe keep
  movq %r11, %r9
keep:
  xorq %r9, %rax
  incq %rdx
  jmp loop
done:
  ret
⸩

/-- One iteration, from `loop:` back to `loop:` or on to `done:`. At index `i = rdx` it either
leaves (when `i` is the size) or xors in `(Float.ofBits v).toBits`, the canonical bits of the
element whose box `ws[i]` holds the word `v`. -/
theorem xorF_loop_body [WellFormedLayout xorFProg] (s : MachineData) (ws : List UInt64)
    (i : Nat)
    {R0 : Mem 64 → Prop} (h : s.dmem =⋆ Eq ((wordBytes ws).At (s.regs.rdi.toBitVec + 24)) ⋆ R0)
    (hn : 8 * ws.length < 2 ^ 64)
    (hrcx : s.regs.rcx.toNat = ws.length) (hrdx : s.regs.rdx.toNat = i) (hi : i ≤ ws.length)
    (hr8 : s.regs.r8 = 0x7fffffffffffffff) (hr10 : s.regs.r10 = 0x7ff0000000000000)
    (hr11 : s.regs.r11 = 0x7ff8000000000000)
    (hbox : ∀ hlt : i < ws.length, ∃ v, boxedWord ws[i] v s.dmem) :
    Eventually (step1 xorFProg.toExecutable)
      (fun st => st.data.regs.rdi = s.regs.rdi ∧ st.data.regs.rcx = s.regs.rcx ∧
        st.data.regs.r8 = s.regs.r8 ∧ st.data.regs.r10 = s.regs.r10 ∧
        st.data.regs.r11 = s.regs.r11 ∧
        st.data.regs.rsp = s.regs.rsp ∧ st.data.df = s.df ∧
        SysV.SavedRegs s st.data ∧ st.data.dmem = s.dmem ∧
        ((i = ws.length ∧ st.pc = xorFProg.toExecutable.addrOf 21 ∧
            st.data.regs.rax = s.regs.rax) ∨
         (∃ hlt : i < ws.length, st.pc = xorFProg.toExecutable.addrOf 7 ∧
           st.data.regs.rdx = s.regs.rdx + 1 ∧
           ∀ v, boxedWord ws[i] v s.dmem →
             st.data.regs.rax = s.regs.rax ^^^ (Float.ofBits v).toBits)))
      ⟨s, xorFProg.toExecutable.addrOf 7⟩ := by
  sym =>
  kstep 2
  tactic =>
  rename_i v status
  have hv : v = s.regs.rdx.toBitVec - s.regs.rcx.toBitVec := by grind
  by_cases hin : i = ws.length
  · have hc : (v == BitVec.zero 64) = true := by
      have e : s.regs.rdx.toBitVec = s.regs.rcx.toBitVec :=
        BitVec.eq_of_toNat_eq (show s.regs.rdx.toNat = s.regs.rcx.toNat by omega)
      rw [hv, e]; simp [BitVec.zero]
    simp only [hc, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact .done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl,
      .inl ⟨hin, rfl, rfl⟩⟩
  · have hc : (v == BitVec.zero 64) = false := by
      rw [hv]; simp only [BitVec.zero, beq_eq_false_iff_ne]
      intro h0
      have := congrArg BitVec.toNat h0
      have h1 : s.regs.rdx.toBitVec.toNat = i := hrdx
      have h2 : s.regs.rcx.toBitVec.toNat = ws.length := hrcx
      rw [BitVec.toNat_sub, h1, h2] at this
      simp at this
      omega
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    have hlt : i < ws.length := by omega
    obtain ⟨v0, hb0⟩ := hbox hlt
    have ⟨_, R1, hv0⟩ := hb0
    have hm8 : BitVec.ofInt 64 (s.regs.rdx.toBitVec.toInt * 8) = s.regs.rdx.toBitVec * 8#64 := by
      apply BitVec.eq_of_toInt_eq
      simp [BitVec.toInt_mul]
    have e : s.regs.rdi.toBitVec + BitVec.ofInt 64 (s.regs.rdx.toBitVec.toInt * 8) + 24#64 -
        (s.regs.rdi.toBitVec + 24) = s.regs.rdx.toBitVec * 8#64 := by rw [hm8]; bv_omega
    have hidx : (s.regs.rdi.toBitVec + BitVec.ofInt 64 (s.regs.rdx.toBitVec.toInt * 8) + 24#64 -
        (s.regs.rdi.toBitVec + 24)).toNat = 8 * i := by
      rw [e, BitVec.toNat_mul]
      have : s.regs.rdx.toBitVec.toNat = i := hrdx
      simp only [this, BitVec.toNat_ofNat]
      omega
    have hin' : (s.regs.rdi.toBitVec + BitVec.ofInt 64 (s.regs.rdx.toBitVec.toInt * 8) + 24#64 -
        (s.regs.rdi.toBitVec + 24)).toNat + 8 ≤ (wordBytes ws).length := by
      rw [hidx, wordBytes_length]; omega
    sym =>
    kstep 1
    case h_mem => tactic =>
      simp (config := { zetaDelta := true })
      exact AsmExternal.FloatStep.consts_slice h (by rw [wordBytes_length]; omega) hin'
    case h_len => exact AsmExternal.FloatStep.slice_length hin'
    kstep 1
    case h_mem => tactic =>
      simp (config := { zetaDelta := true }) only [hidx, word_of_bytes ws i hlt]
      rw [box_addr]
      exact hv0
    case h_len => exact Int.toBytes_length _ _
    kstep 4
    tactic =>
    split
    · rename_i hcf
      sym => kstep 3; tactic =>
      refine .done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl,
        .inr ⟨hlt, rfl, ?_, ?_⟩⟩
      · simp (config := { zetaDelta := true })
      · intro u hu
        obtain rfl : u = v0 := boxedWord.unique hu hb0
        simp (config := { zetaDelta := true }) only [ofBytes_word] at hcf ⊢
        simp only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq, hr8, hr10] at hcf ⊢
        apply UInt64.toBitVec_inj.mp
        simp only [UInt64.toBitVec_xor, F64.toBits_ofBits, F64.canon, F64.isNaNBits]
        generalize u.toBitVec = b at hcf ⊢
        simp only [BitVec.unsigned, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq,
          BitVec.zero_eq] at hcf
        simp only [show UInt64.toBitVec 9223372036854775807 = 0x7fffffffffffffff#64 from rfl,
          show UInt64.toBitVec 9218868437227405312 = 0x7ff0000000000000#64 from rfl] at hcf ⊢
        by_cases hn : 0x7ff0000000000000#64 < b &&& 0x7fffffffffffffff#64 <;>
          simp only [hn, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true]
        all_goals first
          | rfl
          | (exfalso; generalize b &&& 0x7fffffffffffffff#64 = a at hcf hn; bv_omega)
    · rename_i hcf
      sym => kstep 4; tactic =>
      refine .done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl,
        .inr ⟨hlt, rfl, ?_, ?_⟩⟩
      · simp (config := { zetaDelta := true })
      · intro u hu
        obtain rfl : u = v0 := boxedWord.unique hu hb0
        simp (config := { zetaDelta := true }) only [ofBytes_word] at hcf ⊢
        simp only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq, hr8, hr10,
          hr11] at hcf ⊢
        apply UInt64.toBitVec_inj.mp
        simp only [UInt64.toBitVec_xor, F64.toBits_ofBits, F64.canon, F64.isNaNBits]
        generalize u.toBitVec = b at hcf ⊢
        simp only [BitVec.unsigned, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq,
          BitVec.zero_eq] at hcf
        simp only [show UInt64.toBitVec 9223372036854775807 = 0x7fffffffffffffff#64 from rfl,
          show UInt64.toBitVec 9218868437227405312 = 0x7ff0000000000000#64 from rfl,
          show UInt64.toBitVec 9221120237041090560 = 0x7ff8000000000000#64 from rfl] at hcf ⊢
        by_cases hn : 0x7ff0000000000000#64 < b &&& 0x7fffffffffffffff#64 <;>
          simp only [hn, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true]
        all_goals first
          | rfl
          | (exfalso; generalize b &&& 0x7fffffffffffffff#64 = a at hcf hn; bv_omega)


/-- The xor of the bits of the first `i` elements: the loop invariant. -/
def xorTake (xs : List Float) (i : Nat) : UInt64 := (xs.take i).foldl (fun h x => h ^^^ x.toBits) 0

theorem xorTake_succ (xs : List Float) (i : Nat) (h : i < xs.length) :
    xorTake xs (i + 1) = xorTake xs i ^^^ xs[i].toBits := by
  simp only [xorTake, List.take_add_one, List.getElem?_eq_getElem h, Option.toList_some,
    List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- The routine computes `xorF_prototype`. Each box holds some binary64 encoding of its element
(`instSysVBoxedFloat`), any NaN pattern among them, and the routine canonicalizes it. -/
theorem xorF_spec : ImplementsFloat xorFProg "xorF" xorF_prototype := by
  refine ImplementsFloat.introPre (by decide) (by decide) (by decide) ?_
  intro _ R ra sa hsa
  obtain rfl := List.eq_nil_of_length_eq_zero hsa
  rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? rfl]
  intro t hcall
  obtain ⟨m0, ⟨⟨a0, ha0⟩, -⟩, hpart⟩ := SysV.Call.pre hcall
  have ha := ha0.part SysVBoxed.lawfulFloat hpart
  obtain ⟨hal, hdf, hmem⟩ := hcall
  simp only [stackArgs_nil, Std.ExtHashMap.emp_sep] at hmem
  generalize hxs : a0.toList = xs at ha
  obtain ⟨⟨hp0, -, hpn⟩, ⟨Rs, hsz⟩, ⟨ws, hwl, ⟨R0, hdat⟩, hb⟩⟩ := ha
  have hlen : xs.length = ws.length := hwl.symm
  have hn : 8 * ws.length < 2 ^ 64 := by have := t.regs.rdi.toBitVec.isLt; omega
  let Q (st : MachineState) : Prop :=
    st.pc = xorFProg.toExecutable.addrOf 21 ∧ st.data.regs.rax = xorTake xs xs.length ∧
    st.data.regs.rsp = t.regs.rsp ∧ st.data.df = false ∧ SysV.SavedRegs t st.data ∧
    st.data.dmem = t.dmem
  refine eventually_trans _ Q _ _ ?_ ?_
  · sym =>
    kstep 1
    case h_mem => tactic => simp (config := { zetaDelta := true }); exact hsz
    case h_len => exact Int.toBytes_length _ _
    kstep 5
    tactic =>
    rename_i v1 _ v2 _
    have hv1 : v1 = 0 := by grind
    have hv2 : v2 = 0 := by grind
    refine tailrec_loop
      (onLoop := fun (i : Nat) st =>
        st.pc = xorFProg.toExecutable.addrOf 7 ∧ i ≤ xs.length ∧
        st.data.regs.rdi = t.regs.rdi ∧ st.data.regs.rcx.toNat = xs.length ∧
        st.data.regs.rdx.toNat = i ∧ st.data.regs.rax = xorTake xs i ∧
        st.data.regs.r8 = 0x7fffffffffffffff ∧ st.data.regs.r10 = 0x7ff0000000000000 ∧
        st.data.regs.r11 = 0x7ff8000000000000 ∧ st.data.regs.rsp = t.regs.rsp ∧
        st.data.df = false ∧ SysV.SavedRegs t st.data ∧ st.data.dmem = t.dmem)
      (onExit := fun _ => Q)
      (fun i' i => xs.length - i' < xs.length - i)
      (InvImage.wf (fun i => xs.length - i) Nat.lt_wfRel.wf) 0
      ⟨rfl, Nat.zero_le _, rfl, ?_, ?_, ?_, rfl, rfl, rfl, rfl, hdf, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
        rfl⟩
      ?_ (fun _ h => h)
    · show (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 ↑xs.length))).toNat = xs.length
      rw [ofBytes_toBytes]
      simp only [Int.take, BitVec.toNat_ofInt]
      omega
    · simp (config := { zetaDelta := true }) [hv2]
    · simp (config := { zetaDelta := true }) [hv1, xorTake]
    · rintro i ⟨s, pc⟩ ⟨hpc, hi, hrdi, hrcx, hrdx, hrax, hr8, hr10, hr11, hrsp, hdf', hsaved, hdm⟩
      dsimp only at hpc hi hrdi hrcx hrdx hrax hr8 hr10 hr11 hrsp hdf' hsaved hdm
      subst hpc
      have h : s.dmem =⋆ Eq ((wordBytes ws).At (s.regs.rdi.toBitVec + 24)) ⋆ R0 := by
        rw [hdm, hrdi]; exact hdat
      refine eventually_weaken _ _ _ _ ?_
        (xorF_loop_body s ws i h hn (hlen ▸ hrcx) hrdx (hlen ▸ hi) hr8 hr10 hr11
          fun hlt => let ⟨v, _, hv⟩ := hb i hlt (by omega); ⟨v, hdm ▸ hv⟩)
      rintro st ⟨hrdi', hrcx', hr8', hr10', hr11', hrsp', hdf'', hsaved', hdm', hcase⟩
      have hsaved_t : SysV.SavedRegs t st.data :=
        ⟨hsaved'.1.trans hsaved.1, hsaved'.2.1.trans hsaved.2.1,
         hsaved'.2.2.1.trans hsaved.2.2.1, hsaved'.2.2.2.1.trans hsaved.2.2.2.1,
         hsaved'.2.2.2.2.1.trans hsaved.2.2.2.2.1, hsaved'.2.2.2.2.2.trans hsaved.2.2.2.2.2⟩
      rcases hcase with ⟨hi', hpc', hrax'⟩ | ⟨hlt, hpc', hrdx', hrax'⟩
      · obtain rfl : i = xs.length := by omega
        exact .break ⟨hpc', hrax'.trans hrax, hrsp'.trans hrsp, hdf''.trans hdf', hsaved_t,
          hdm'.trans hdm⟩
      · refine .loop (i + 1) ⟨hpc', by omega, hrdi'.trans hrdi, by rw [hrcx']; exact hrcx, ?_,
          ?_, hr8'.trans hr8, hr10'.trans hr10, hr11'.trans hr11, hrsp'.trans hrsp,
          hdf''.trans hdf', hsaved_t, hdm'.trans hdm⟩
          (by omega) (fun _ h => h)
        · rw [hrdx', UInt64.toNat_add, hrdx]; simp; omega
        · obtain ⟨v, hv, hbw⟩ := hb i hlt (by omega)
          rw [hrax' v (hdm ▸ hbw), hrax, xorTake_succ xs i (by omega), hv]
  · rintro ⟨s, pc⟩ ⟨hpc, hrax, hrsp, hdf', hsaved, hdm⟩
    dsimp only at hpc hrax hrsp hdf' hsaved hdm
    subst hpc
    have h_ret : s.dmem =⋆ RetCell ra s.regs.rsp.toBitVec ⋆
        (Owned 0 (s.regs.rsp.toBitVec - 0#64) ⋆ (Consts xorFProg ⋆ R)) := by
      rw [hdm, hrsp]
      exact Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => Std.ExtHashMap.sep_mono
        (fun _ h => h) (fun _ h => Std.ExtHashMap.sep_mono (fun _ h => h)
          (fun _ (h : WithPre R _ _) => h.1) h) h) hmem
    sym => kstep; tactic =>
    refine .done _ ⟨?_, ⟨?_, hdf', hsaved, ?_⟩, ?_⟩
    · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
    · simp (config := { zetaDelta := true }) [hrsp]
    · simp only [stackArgs_nil, Std.ExtHashMap.emp_sep]
      rw [← hrsp]
      exact Owned.intro h_ret (Int.toBytes_length _ _)
    · intro x hx
      have hxa : x.toList = xs :=
        leanArray.unique SysVBoxed.lawfulFloat hx (hxs ▸ ha0.part SysVBoxed.lawfulFloat hpart)
      change Holds _ _
      rw [holds_uint64]
      show s.regs.rax = _
      rw [hrax, xorF_prototype, ← Array.foldl_toList, hxa, xorTake, List.take_length]

theorem xorF_admits : FloatProfile.admits xorFProg "xorF" = true := by decide +kernel

@[asm_extern xorF_spec] def xorF := xorF_prototype

/-! ## Reads outside the footprint -/

/-- The address of the box of `boxMem`. -/
def boxPtr : BitVec 64 := objAddr + 64

/-- The footprint of the `Array UInt64` `#[0]` at `objAddr`: `m_size = 1` at `objAddr + 8`, the
element word `boxPtr` at `objAddr + 24`, and the value `0` at `boxPtr + 8`. The header of the
box, at `boxPtr`, is not part of it. -/
def boxMem : Mem 64 :=
  ((Int.toBytes 8 1).At (objAddr + 8)).union
    (((Int.toBytes 8 boxPtr.toNat).At (objAddr + 24)).union ((Int.toBytes 8 0).At (boxPtr + 8)))

open Std.ExtHashMap in
theorem boxMem_disjoint₁ :
    ((Int.toBytes 8 boxPtr.toNat).At (objAddr + 24)).inter ((Int.toBytes 8 0).At (boxPtr + 8)) =
      ∅ := by
  rw [eq_empty_iff_forall_not_mem]; intro a
  rw [inter_eq, mem_inter_iff]
  simp only [boxPtr, objAddr, mem_At_iff, Int.toBytes_length]
  rintro ⟨⟨i, hi, rfl⟩, ⟨j, hj, h⟩⟩
  bv_omega

open Std.ExtHashMap in
theorem boxMem_disjoint₂ :
    ((Int.toBytes 8 1).At (objAddr + 8)).inter
      (((Int.toBytes 8 boxPtr.toNat).At (objAddr + 24)).union ((Int.toBytes 8 0).At (boxPtr + 8))) =
      ∅ := by
  rw [eq_empty_iff_forall_not_mem]; intro a
  rw [inter_eq, mem_inter_iff, union_eq, mem_union_iff]
  simp only [boxPtr, objAddr, mem_At_iff, Int.toBytes_length]
  rintro ⟨⟨i, hi, rfl⟩, ⟨j, hj, h⟩ | ⟨j, hj, h⟩⟩ <;> bv_omega

theorem boxMem_above : ObjMemAbove boxMem := by
  intro a ha
  simp only [boxMem, boxPtr, objAddr, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff,
    mem_At_iff, Int.toBytes_length] at ha
  rcases ha with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ <;> bv_omega

open Std.ExtHashMap in
/-- The element word of `boxMem`. -/
theorem boxMem_word : Readable (Int.toBytes 8 boxPtr.toNat) (objAddr + 24) boxMem := by
  have h1 := sep_union_of_disjoint
    (P := Eq ((Int.toBytes 8 1).At (objAddr + 8))) rfl boxMem_disjoint₂
  have h2 := sep_union_of_disjoint
    (P := Eq ((Int.toBytes 8 boxPtr.toNat).At (objAddr + 24))) rfl boxMem_disjoint₁
  exact Readable.of_sep_right h1 fun m hm => hm ▸ ⟨_, h2⟩

open Std.ExtHashMap in
theorem leanArray_box : leanArray objAddr [(0 : UInt64)] boxMem := by
  have h1 := sep_union_of_disjoint
    (P := Eq ((Int.toBytes 8 1).At (objAddr + 8))) rfl boxMem_disjoint₂
  have h2 := sep_union_of_disjoint
    (P := Eq ((Int.toBytes 8 boxPtr.toNat).At (objAddr + 24))) rfl boxMem_disjoint₁
  have hw : wordBytes [UInt64.ofBitVec boxPtr] = Int.toBytes 8 boxPtr.toNat := by
    simp [wordBytes]
  refine ⟨⟨by decide, by decide, by decide⟩, ⟨_, h1⟩, [UInt64.ofBitVec boxPtr], rfl, ?_, ?_⟩
  · rw [hw]
    exact boxMem_word
  · intro i hw hx
    obtain rfl : i = 0 := by simp at hw; omega
    show boxedWord (UInt64.ofBitVec boxPtr) 0 boxMem
    refine ⟨⟨by decide, by decide, by decide⟩, ?_⟩
    show Readable (Int.toBytes 8 0) (boxPtr + 8) boxMem
    exact Readable.of_sep_right h1 fun m hm => hm ▸ Readable.of_sep_right h2 fun m' hm' =>
      hm' ▸ ⟨emp, by rw [sep_emp]⟩

theorem eventually_cases {σ : Type} {trans : σ → (σ → Prop) → Prop} {post : σ → Prop} {s : σ}
    (h : Eventually trans post s) :
    post s ∨ ∃ mid, trans s mid ∧ ∀ m, mid m → Eventually trans post m := by
  cases h with
  | done _ hq => exact .inl hq
  | step _ mid hs hr => exact .inr ⟨mid, hs, hr⟩

/-- Loads the first element word and reads the header of the box it points to. -/
def readBoxRc : Program := ⸨prog|
readBoxRc:
  movq 24(%rdi), %rax
  movq (%rax), %rax
  ret
⸩

theorem readBoxRc_admits : FloatProfile.admits readBoxRc "readBoxRc" = true := by decide +kernel

theorem readBoxRc_not (f : Array UInt64 → UInt64) : ¬ ImplementsFloat readBoxRc "readBoxRc" f := by
  intro h
  letI := mkFloatLayout readBoxRc (by decide)
  obtain ⟨hm, hev⟩ := ImplementsFloat.eventually_obj (#[0] : Array UInt64) leanArray_box
    boxMem_above h (by decide) 0
  generalize hpc' : Option.get _ _ = pc at hev
  have : pc = readBoxRc.toExecutable.addrOf 1 := by
    rw [← hpc']
    simp only [Kraken.label?_eq_some_addrOf (show readBoxRc.findIdx? (·.isLabel "readBoxRc") = some 0
      from rfl), Option.get_some]
    exact IntProfile.addrOf_eq_of_labels (Nat.le_succ 0) fun m h1 h2 => by
      obtain rfl : m = 0 := by omega
      exact ⟨_, rfl⟩
  subst this
  cases hev with
  | done _ hq => exact absurd hq.1 (by decide)
  | step _ mid hstep hrest =>
    unfold step1 at hstep
    rw [IntProfile.step_eq_tree (k := 1) rfl] at hstep
    letI : Kraken.Labels := readBoxRc.toExecutable.labels
    letI : AddressSize := ⟨.W64⟩
    simp [IntProfile.tree, Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp,
      MachineData.load, Kraken.require_access, Kraken.Effects.All] at hstep
    generalize hA : AddrExpr.interp (⸨mem| 24(%rdi) ⸩ : AddrExpr) _ _ = A at hstep
    obtain rfl : A = objAddr + 24 := by rw [← hA]; rfl
    obtain ⟨R1, hR1⟩ := boxMem_word
    have hload : Mem.loadInt (objEntryState readBoxRc 0 0 0 boxMem).dmem (objAddr + 24) 8 =
        some (Int.ofBytes (Int.toBytes 8 boxPtr.toNat)) :=
      AsmExternal.Frame.loadInt_union (Mem.loadInt_sep _ _ _ _ _ hR1 (Int.toBytes_length _ _) (by decide))
    simp only [hload] at hstep
    simp only [show (objAddr + 24).toNat + 8 ≤ UInt64.size from by decide, ↓reduceDIte] at hstep
    simp [Kraken.Effects.All, MachineData.set] at hstep
    rcases eventually_cases (hrest _ hstep) with hq | ⟨mid2, hstep2, -⟩
    · exact absurd hq.1 (by decide)
    · unfold step1 at hstep2
      rw [IntProfile.step_eq_tree (k := 2) rfl] at hstep2
      simp [IntProfile.tree, Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp,
        MachineData.load, Kraken.require_access] at hstep2
      generalize hA2 : AddrExpr.interp (⸨mem| (%rax) ⸩ : AddrExpr) _ _ = A at hstep2
      obtain rfl : A = boxPtr := by rw [← hA2]; rfl
      have hO : boxPtr ∉ boxMem := by
        simp only [boxMem, boxPtr, objAddr, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff,
          mem_At_iff, Int.toBytes_length, not_or]
        refine ⟨?_, ?_, ?_⟩ <;> rintro ⟨i, hi, h⟩ <;> bv_omega
      have hn : Mem.loadInt (objEntryState readBoxRc 0 0 0 boxMem).dmem boxPtr 8 = none :=
        Objects.loadInt_none (i := 0) (by omega)
          (Objects.objEntryState_get?_none_of _ (by decide) 0 0 (by decide) (by decide) 0 _
            (by decide) hO)
      simp only [MachineData.setReg] at hstep2
      simp only [hn] at hstep2
      split at hstep2 <;> exact hstep2

/-- Reads the first element word, which an empty array does not have. -/
def readPastA : Program := ⸨prog|
readPastA:
  movq 24(%rdi), %rax
  ret
⸩

theorem readPastA_admits : FloatProfile.admits readPastA "readPastA" = true := by decide +kernel

theorem readPastA_not (f : Array UInt64 → UInt64) :
    ¬ ImplementsFloat readPastA "readPastA" f := by
  intro h
  obtain ⟨mid, hstep⟩ := Objects.first_step (#[] : Array UInt64) leanArray_empty
    emptyObjMem_above h (by decide) rfl _ rfl rfl (by decide)
  letI := mkFloatLayout readPastA (by decide)
  letI : Kraken.Labels := readPastA.toExecutable.labels
  letI : AddressSize := ⟨.W64⟩
  simp [IntProfile.tree, Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp,
    MachineData.load, Kraken.require_access] at hstep
  generalize hA : AddrExpr.interp (⸨mem| 24(%rdi) ⸩ : AddrExpr) _ _ = A at hstep
  obtain rfl : A = objAddr + 24 := by rw [← hA]; rfl
  have hn : Mem.loadInt (objEntryState readPastA 0 0 0).dmem (objAddr + 24) 8 = none :=
    Objects.loadInt_none (i := 0) (by omega)
      (Objects.objEntryState_get?_none _ (by decide) 0 0 (by decide) (by decide) 0 _ (by decide)
        (by decide))
  simp only [hn] at hstep
  split at hstep <;> exact hstep

end AsmExternalTests.Arrays
