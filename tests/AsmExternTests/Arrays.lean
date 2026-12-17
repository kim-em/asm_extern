/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

import Kraken.Tactics
import Kraken.SeparationTactics
import Kraken.X64.Parser
public import AsmExtern
import AsmExternTests.Objects
import all Kraken.X64.Semantics
import all Kraken.Mem

/-! # Borrowed arrays of scalars

An `Array` is a `lean_array_object` whose elements are `lean_object*` words (`IsArray`).

* `sumU8` and `sumU32`, one program (`sumBoxedProg`) over a borrowed `Array UInt8` or
  `Array UInt32`, whose element words are boxed scalars `2 * x + 1`: the sum of the elements,
  each word shifted right by one. `sumBoxed_impl` proves it for any element type boxed that way.
* `sumU64`, over a borrowed `Array UInt64`: each element word points to a box, read at offset 8.
* `xorF`, over a borrowed `Array Float`: as `sumU64`, and the box holds some binary64 encoding
  of the element, so the routine canonicalizes NaN patterns before it combines them.
* Regressions for reads outside the footprint: `readPastA` (the first
  element word of an empty array) and `readBoxRc` (the reference count in the header of the box
  of the first element of `#[0]`, whose footprint `boxMem` holds the size, the element word and
  the value only) have no specification: the read leaves the memory.

`sumU8` and `sumU32` are proved with a loop invariant by hand, `sumU64` and `xorF` by `asm_exec`
with a block spec for the loop, and the attribute admits each.
-/

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.Stack AsmExtern

public section

namespace AsmExternTests.Arrays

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

theorem sumBoxed_admits : Profile.admits sumBoxedProg "sumBoxed" = true := by decide +kernel

/-- The word at `p + 24 + 8 * i` of a run of words `ws` at `p + 24`. -/
theorem word_of_bytes (ws : List UInt64) (i : Nat) (hlt : i < ws.length) :
    BitVec.ofInt 64
        (Int.ofBytes (List.take 8 (List.drop (8 * i) (LeanFFI.wordBytes (ws.map UInt64.toNat))))) =
      ws[i].toBitVec := by
  rw [wordBytes_slice ws i hlt]
  apply BitVec.eq_of_toNat_eq
  rw [ofBytes_toBytes]
  have := ws[i].toNat_lt
  simp only [Int.take, BitVec.toNat_ofInt, UInt64.toNat_toBitVec]
  lia

/-- One iteration, from `loop:` back to `loop:` or on to `done:`. -/
theorem sumBoxed_loop_body [WellFormedLayout sumBoxedProg] (s : MachineData) (ws : List UInt64)
    (i : Nat)
    {R0 : Mem 64 → Prop}
    (h : s.dmem =⋆ Eq ((LeanFFI.wordBytes (ws.map UInt64.toNat)).At (s.regs.rdi.toBitVec + 24)) ⋆ R0)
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
        BitVec.eq_of_toNat_eq (show s.regs.rdx.toNat = s.regs.rcx.toNat by lia)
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
      lia
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    have hlt : i < ws.length := by lia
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
      lia
    have hin' : (s.regs.rdi.toBitVec + BitVec.ofInt 64 (s.regs.rdx.toBitVec.toInt * 8) + 24#64 -
        (s.regs.rdi.toBitVec + 24)).toNat + 8 ≤ (LeanFFI.wordBytes (ws.map UInt64.toNat)).length := by
      rw [hidx, LeanFFI.wordBytes_length, List.length_map]; lia
    sym =>
    kstep 1
    case h_mem => tactic =>
      simp (config := { zetaDelta := true })
      exact AsmExtern.FloatStep.consts_slice h (by rw [LeanFFI.wordBytes_length, List.length_map]; lia) hin'
    case h_len => exact AsmExtern.FloatStep.slice_length hin'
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
theorem sumBoxed_impl {α : Type} [LeanFFI.LeanRepr α] [SysVBoxed α] [SysVObj (Array α)]
    [SysVObj.Lawful (Array α)]
    (hF : ∀ p (a : Array α) m, SysVObj.Foot p a m → (SysVObj.array α).Foot p a m)
    (val : α → UInt64) (hval : ∀ w x m, SysVBoxed.Foot w x m → w >>> 1 = val x) :
    Implements sumBoxedProg "sumBoxed"
      (fun a : @& Array α => a.foldl (fun n x => n + val x) 0) := by
  refine Implements.introPre (by decide) (by decide) (by decide) ?_
  intro _ R ra sa hsa
  obtain rfl := List.eq_nil_of_length_eq_zero hsa
  rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? rfl]
  intro t hcall
  obtain ⟨m0, ⟨⟨a0, ha0⟩, -⟩, hpart⟩ := SysV.Call.pre hcall
  have ha := SysVObj.Lawful.part ha0 hpart
  obtain ⟨hal, hdf, hmem⟩ := hcall
  simp only [stackArgs_nil, Std.ExtHashMap.emp_sep] at hmem
  obtain ⟨⟨hp0, -, hpn⟩, ⟨Rs, hsz⟩, ⟨ws, hwl, ⟨R0, hdat⟩, hb⟩⟩ := hF _ _ _ (SysVObj.Lawful.foot ha)
  generalize hxs : a0.toList = xs at hpn hsz hwl hb
  have hn : 8 * ws.length < 2 ^ 64 := by have := t.regs.rdi.toBitVec.isLt; lia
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
      lia
    · simp (config := { zetaDelta := true }) [hv2]
    · simp (config := { zetaDelta := true }) [hv1, sumTake]
    · rintro i ⟨s, pc⟩ ⟨hpc, hi, hrdi, hrcx, hrdx, hrax, hrsp, hdf', hsaved, hdm⟩
      dsimp only at hpc hi hrdi hrcx hrdx hrax hrsp hdf' hsaved hdm
      subst hpc
      have h : s.dmem =⋆
          Eq ((LeanFFI.wordBytes (ws.map UInt64.toNat)).At (s.regs.rdi.toBitVec + 24)) ⋆ R0 := by
        rw [hdm, hrdi]; exact hdat
      refine eventually_weaken _ _ _ _ ?_
        (sumBoxed_loop_body s ws i h hn (hwl ▸ hrcx) hrdx (hwl ▸ hi))
      rintro st ⟨hrdi', hrcx', hrsp', hdf'', hsaved', hdm', hcase⟩
      have hsaved_t : SysV.SavedRegs t st.data :=
        ⟨hsaved'.1.trans hsaved.1, hsaved'.2.1.trans hsaved.2.1,
         hsaved'.2.2.1.trans hsaved.2.2.1, hsaved'.2.2.2.1.trans hsaved.2.2.2.1,
         hsaved'.2.2.2.2.1.trans hsaved.2.2.2.2.1, hsaved'.2.2.2.2.2.trans hsaved.2.2.2.2.2⟩
      rcases hcase with ⟨hi', hpc', hrax'⟩ | ⟨hlt, hpc', hrdx', hrax'⟩
      · obtain rfl : i = xs.length := by lia
        exact .break ⟨hpc', hrax'.trans hrax, hrsp'.trans hrsp, hdf''.trans hdf', hsaved_t,
          hdm'.trans hdm⟩
      · refine .loop (i + 1) ⟨hpc', by lia, hrdi'.trans hrdi, by rw [hrcx']; exact hrcx, ?_,
          ?_, hrsp'.trans hrsp, hdf''.trans hdf', hsaved_t, hdm'.trans hdm⟩
          (by lia) (fun _ h => h)
        · rw [hrdx', UInt64.toNat_add, hrdx]; simp; lia
        · rw [hrax', hrax, sumTake_succ val xs i (by lia),
            hval _ _ _ (hb i hlt (by lia))]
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
      have hxa : x.toList = xs := by rw [SysVObj.Lawful.unique hx ha, hxs]
      change Holds _ _
      rw [holds_uint64]
      show s.regs.rax = _
      show _ = Array.foldl _ _ x
      rw [hrax, ← Array.foldl_toList, hxa, sumTake, List.take_length]

def sumU8.prototype (a : @& Array UInt8) : UInt64 := a.foldl (fun n x => n + x.toUInt64) 0

def sumU32.prototype (a : @& Array UInt32) : UInt64 := a.foldl (fun n x => n + x.toUInt64) 0

theorem boxScalar_shift {w : UInt64} {x : Nat} (h : w.toNat = 2 * x + 1) :
    w >>> 1 = UInt64.ofNat x := by
  apply UInt64.toNat_inj.mp
  have := w.toNat_lt
  have e : (1 : UInt64).toNat % 64 = 1 := rfl
  rw [UInt64.toNat_shiftRight, h, Nat.shiftRight_eq_div_pow, UInt64.toNat_ofNat', e]
  lia

theorem sumU8.spec : Implements sumBoxedProg "sumBoxed" sumU8.prototype :=
  sumBoxed_impl (fun _ _ _ h => h) UInt8.toUInt64 fun _ x _ h => by
    rw [boxScalar_shift h]; exact UInt64.toNat_inj.mp (by simp)

theorem sumU32.spec : Implements sumBoxedProg "sumBoxed" sumU32.prototype :=
  sumBoxed_impl (fun _ _ _ h => h) UInt32.toUInt64 fun _ x _ h => by
    rw [boxScalar_shift h]; exact UInt64.toNat_inj.mp (by simp)

@[asm_extern sumU8.spec] def sumU8 := sumU8.prototype
@[asm_extern sumU32.spec] def sumU32 := sumU32.prototype

/-! ## Boxed 64-bit values

`asm_exec` proves one iteration of the loop (`iter_blk`): the element word at `24 + 8 * i`, read
from the element words at index `i` (`rdx`), points to a box, whose value at offset 8 it reads
from the box facts of the array. `Block.loop` gives the loop from it, and `asm_exec using` the
routine. -/

/-- Adds the eight bytes at offset 8 of the box each element word points to. -/
def sumU64.prog : Program := ⸨prog|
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

theorem sumU64_admits : Profile.admits sumU64.prog "sumU64" = true := by decide +kernel

/-- What an iteration needs at `loop:`: the element words `ws` at `rdi + 24`, their boxes, which
hold the elements `xs`, the number of elements in `rcx` and the index `rdx` at most that. -/
def sumU64.Head (ws xs : List UInt64) (R : Mem 64 → Prop) (s : MachineData) : Prop :=
  (Eq ((LeanFFI.wordBytes (ws.map UInt64.toNat)).At (s.regs.rdi.toBitVec + 24)) ⋆ R) s.dmem ∧
  (∀ i (hw : i < ws.length) (hx : i < xs.length), SysVBoxed.Foot ws[i] xs[i] s.dmem) ∧
  ws.length = xs.length ∧ s.regs.rcx.toNat = ws.length ∧ s.regs.rdx.toNat ≤ ws.length ∧
  8 * ws.length < 2 ^ 64

/-- One iteration, from `loop:` back to `loop:` or on to `done:`. -/
theorem sumU64.iter_blk [WellFormedLayout sumU64.prog] (ws xs : List UInt64) (R : Mem 64 → Prop) :
    Block sumU64.prog "loop" ["loop", "done"] (sumU64.Head ws xs R)
      (fun e s s' => Keeps s s' ∧ s'.regs.rdi = s.regs.rdi ∧ s'.regs.rcx = s.regs.rcx ∧
        (e = "loop" → s.regs.rdx.toNat < ws.length ∧ s'.regs.rdx.toNat = s.regs.rdx.toNat + 1 ∧
          s'.regs.rax = s.regs.rax + xs[s.regs.rdx.toNat]?.getD 0) ∧
        (e = "done" → s.regs.rdx.toNat = ws.length ∧ s'.regs.rax = s.regs.rax)) := by
  unfold sumU64.Head
  asm_exec

theorem sum_drop {xs : List UInt64} {i : Nat} (h : i < xs.length) :
    (xs.drop i).sum = xs[i] + (xs.drop (i + 1)).sum := by
  rw [List.drop_eq_getElem_cons h, List.sum_cons]

/-- The invariant at `loop:`, for the state `s₀` at the first visit and `a` elements left: the
sum of `rax` and the elements from `rdx` on is the one at `s₀`. -/
def sumU64.Inv (ws xs : List UInt64) (R : Mem 64 → Prop) (s₀ : MachineData) (a : Nat)
    (s : MachineData) : Prop :=
  sumU64.Head ws xs R s ∧ a = ws.length - s.regs.rdx.toNat ∧ Keeps s₀ s ∧
    s.regs.rdi = s₀.regs.rdi ∧ s.regs.rcx = s₀.regs.rcx ∧
    s.regs.rax + (xs.drop s.regs.rdx.toNat).sum = s₀.regs.rax + (xs.drop s₀.regs.rdx.toNat).sum

/-- The loop, from one iteration (`Block.loop`). -/
theorem sumU64.loop_blk [WellFormedLayout sumU64.prog] (ws xs : List UInt64) (R : Mem 64 → Prop) :
    Block sumU64.prog "loop" ["done"] (sumU64.Head ws xs R)
      (fun _ s₀ s' => Keeps s₀ s' ∧
        s'.regs.rax = s₀.regs.rax + (xs.drop s₀.regs.rdx.toNat).sum) := by
  refine Block.loop (sumU64.Inv ws xs R) (· < ·) Nat.lt_wfRel.wf
    (fun s hs => ⟨_, hs, rfl, Keeps.refl s, rfl, rfl, rfl⟩) fun s₀ a => ?_
  refine (sumU64.iter_blk ws xs R).mono (fun s h => h.1) ?_
  rintro e he s s' ⟨⟨hmem, hbox, hl, hcx0, hdx, hn⟩, ha, hk, hdi, hcx, hsum⟩
    ⟨hk', hdi', hcx', hL, hD⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · obtain ⟨hlt, hdx', hax⟩ := hL rfl
    refine .inl ⟨rfl, ws.length - s'.regs.rdx.toNat, (by lia), ⟨?_, ?_, hl, ?_, (by lia), hn⟩, rfl,
      hk.trans hk', hdi'.trans hdi, hcx'.trans hcx, ?_⟩
    · rw [hk'.2.2.2, hdi']; exact hmem
    · rw [hk'.2.2.2]; exact hbox
    · rw [hcx']; exact hcx0
    · have hi : s.regs.rdx.toNat < xs.length := by lia
      rw [← hsum, hax, hdx', sum_drop hi, List.getElem?_eq_getElem hi, Option.getD_some]
      ac_rfl
  · obtain ⟨hdx', hax⟩ := hD rfl
    refine .inr ⟨(by simp), hk.trans hk', ?_⟩
    rw [hax, ← hsum, hdx', List.drop_eq_nil_of_le (by lia), List.sum_nil, UInt64.add_zero]

def sumU64.prototype (a : @& Array UInt64) : UInt64 := a.foldl (· + ·) 0

theorem foldl_add (xs : List UInt64) (c : UInt64) : xs.foldl (· + ·) c = c + xs.sum := by
  induction xs generalizing c with
  | nil => simp
  | cons x xs ih => rw [List.foldl_cons, ih, List.sum_cons]; ac_rfl

/-- The routine computes `sumU64.prototype`, from the loop with the element words `ws` and their
frame `R_a₂`, which `asm_exec` introduces. -/
theorem sumU64.spec : Implements sumU64.prog "sumU64" sumU64.prototype := by
  asm_exec using sumU64.loop_blk ws a.toList R_a₂
  show _ = (a.foldl (· + ·) (0 : UInt64)).toBitVec
  rw [← Array.foldl_toList, foldl_add]
  rfl

@[asm_extern sumU64.spec] def sumU64 := sumU64.prototype

/-! ## Boxed `Float` values

As `sumU64`: the box of element `i` holds some binary64 encoding of it, which `asm_exec` writes
`boxBits h i`, and `ofBits_boxBits` relates to the element. -/

/-- The xor of the bit patterns (`Float.toBits`, so a NaN as `0x7ff8000000000000`) of the
elements. -/
def xorF.prototype (a : @& Array Float) : UInt64 := a.foldl (fun h x => h ^^^ x.toBits) 0

/-- Loads each element word at `24 + 8 * i`, then the eight bytes at offset 8 of the box it
points to; replaces a NaN pattern by the canonical `0x7ff8000000000000`, and xors it into
`rax`. -/
def xorF.prog : Program := ⸨prog|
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

/-- What an iteration needs at `loop:`, as for `sumU64`, and the three masks in `r8`, `r10` and
`r11`. -/
def xorF.Head (ws : List UInt64) (xs : List Float) (R : Mem 64 → Prop) (s : MachineData) : Prop :=
  (Eq ((LeanFFI.wordBytes (ws.map UInt64.toNat)).At (s.regs.rdi.toBitVec + 24)) ⋆ R) s.dmem ∧
  (∀ i (hw : i < ws.length) (hx : i < xs.length), SysVBoxed.Foot ws[i] xs[i] s.dmem) ∧
  ws.length = xs.length ∧ s.regs.rcx.toNat = ws.length ∧ s.regs.rdx.toNat ≤ ws.length ∧
  8 * ws.length < 2 ^ 64 ∧ s.regs.r8 = 0x7fffffffffffffff ∧ s.regs.r10 = 0x7ff0000000000000 ∧
  s.regs.r11 = 0x7ff8000000000000

/-- One iteration, from `loop:` back to `loop:` or on to `done:`. `asm_exec` leaves the value xored
in, the canonical bits of the encoding `boxBits h_pre₂ i` that the box holds: they are the bits
of the element. -/
theorem xorF.iter_blk [WellFormedLayout xorF.prog] (ws : List UInt64) (xs : List Float)
    (R : Mem 64 → Prop) :
    Block xorF.prog "loop" ["loop", "done"] (xorF.Head ws xs R)
      (fun e s s' => Keeps s s' ∧ s'.regs.rdi = s.regs.rdi ∧ s'.regs.rcx = s.regs.rcx ∧
        s'.regs.r8 = s.regs.r8 ∧ s'.regs.r10 = s.regs.r10 ∧ s'.regs.r11 = s.regs.r11 ∧
        (e = "loop" → s.regs.rdx.toNat < ws.length ∧ s'.regs.rdx.toNat = s.regs.rdx.toNat + 1 ∧
          s'.regs.rax = s.regs.rax ^^^ (xs[s.regs.rdx.toNat]?.getD 0).toBits) ∧
        (e = "done" → s.regs.rdx.toNat = ws.length ∧ s'.regs.rax = s.regs.rax)) := by
  unfold xorF.Head
  asm_exec
  subst hrax₁
  have hi : s.regs.rdx.toNat < xs.length := by asm_lia
  rw [List.getElem?_eq_getElem hi, Option.getD_some, ← Exec.ofBits_boxBits h_pre₂ (by lia) hi]
  generalize Exec.boxBits h_pre₂ _ = u
  simp only [h_pre₇, h_pre₈, h_pre₉, F64.toBits_ofBits, F64.canon, F64.isNaNBits]
  generalize u.toBitVec = b
  simp only [show UInt64.toBitVec 9223372036854775807 = 0x7fffffffffffffff#64 from rfl,
    show UInt64.toBitVec 9218868437227405312 = 0x7ff0000000000000#64 from rfl,
    show UInt64.toBitVec 9221120237041090560 = 0x7ff8000000000000#64 from rfl]
  by_cases hn : 0x7ff0000000000000#64 < b &&& 0x7fffffffffffffff#64 <;>
    simp only [hn, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true] <;>
    split <;> first
      | rfl
      | (rename_i h
         simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
         generalize b &&& 0x7fffffffffffffff#64 = a at h hn
         exfalso; bv_omega)

/-- The xor of the bits of the elements from `i` on. -/
def xorFrom (xs : List Float) (i : Nat) : UInt64 :=
  ((xs.drop i).map Float.toBits).foldl (· ^^^ ·) 0

theorem foldl_xor (l : List UInt64) (c : UInt64) :
    l.foldl (· ^^^ ·) c = c ^^^ l.foldl (· ^^^ ·) 0 := by
  induction l generalizing c with
  | nil => simp
  | cons x l ih => rw [List.foldl_cons, ih, List.foldl_cons, ih (0 ^^^ x)]; simp [UInt64.xor_assoc]

theorem xorFrom_succ {xs : List Float} {i : Nat} (h : i < xs.length) :
    xorFrom xs i = xs[i].toBits ^^^ xorFrom xs (i + 1) := by
  rw [xorFrom, List.drop_eq_getElem_cons h, List.map_cons, List.foldl_cons, foldl_xor, xorFrom]
  simp

/-- The invariant at `loop:`, as for `sumU64`, with the xor of the bits. -/
def xorF.Inv (ws : List UInt64) (xs : List Float) (R : Mem 64 → Prop) (s₀ : MachineData) (a : Nat)
    (s : MachineData) : Prop :=
  xorF.Head ws xs R s ∧ a = ws.length - s.regs.rdx.toNat ∧ Keeps s₀ s ∧
    s.regs.rdi = s₀.regs.rdi ∧ s.regs.rcx = s₀.regs.rcx ∧
    s.regs.rax ^^^ xorFrom xs s.regs.rdx.toNat = s₀.regs.rax ^^^ xorFrom xs s₀.regs.rdx.toNat

/-- The loop, from one iteration (`Block.loop`). -/
theorem xorF.loop_blk [WellFormedLayout xorF.prog] (ws : List UInt64) (xs : List Float)
    (R : Mem 64 → Prop) :
    Block xorF.prog "loop" ["done"] (xorF.Head ws xs R)
      (fun _ s₀ s' => Keeps s₀ s' ∧
        s'.regs.rax = s₀.regs.rax ^^^ xorFrom xs s₀.regs.rdx.toNat) := by
  refine Block.loop (xorF.Inv ws xs R) (· < ·) Nat.lt_wfRel.wf
    (fun s hs => ⟨_, hs, rfl, Keeps.refl s, rfl, rfl, rfl⟩) fun s₀ a => ?_
  refine (xorF.iter_blk ws xs R).mono (fun s h => h.1) ?_
  rintro e he s s' ⟨⟨hmem, hbox, hl, hcx0, hdx, hn, h8, h10, h11⟩, ha, hk, hdi, hcx, hx⟩
    ⟨hk', hdi', hcx', h8', h10', h11', hL, hD⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · obtain ⟨hlt, hdx', hax⟩ := hL rfl
    refine .inl ⟨rfl, ws.length - s'.regs.rdx.toNat, (by lia),
      ⟨?_, ?_, hl, ?_, (by lia), hn, h8'.trans h8, h10'.trans h10, h11'.trans h11⟩, rfl,
      hk.trans hk', hdi'.trans hdi, hcx'.trans hcx, ?_⟩
    · rw [hk'.2.2.2, hdi']; exact hmem
    · rw [hk'.2.2.2]; exact hbox
    · rw [hcx']; exact hcx0
    · have hi : s.regs.rdx.toNat < xs.length := by lia
      rw [← hx, hax, hdx', xorFrom_succ hi, List.getElem?_eq_getElem hi, Option.getD_some,
        UInt64.xor_assoc]
  · obtain ⟨hdx', hax⟩ := hD rfl
    refine .inr ⟨(by simp), hk.trans hk', ?_⟩
    rw [hax, ← hx, hdx', xorFrom, List.drop_eq_nil_of_le (by lia)]
    simp

/-- The routine computes `xorF.prototype`. Each box holds some binary64 encoding of its element
(`instSysVBoxedFloat`), any NaN pattern among them, and the routine canonicalizes it. -/
theorem xorF.spec : Implements xorF.prog "xorF" xorF.prototype := by
  asm_exec using xorF.loop_blk ws a.toList R_a₂
  show _ = (a.foldl (fun h x => h ^^^ x.toBits) (0 : UInt64)).toBitVec
  rw [← Array.foldl_toList, ← List.foldl_map (g := (· ^^^ ·)), xorFrom]
  simp

theorem xorF_admits : Profile.admits xorF.prog "xorF" = true := by decide +kernel

@[asm_extern xorF.spec] def xorF := xorF.prototype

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
theorem boxMem_word :
    ∃ R : Mem 64 → Prop, boxMem =⋆ Eq ((Int.toBytes 8 boxPtr.toNat).At (objAddr + 24)) ⋆ R := by
  have h1 := sep_union_of_disjoint
    (P := Eq ((Int.toBytes 8 1).At (objAddr + 8))) rfl boxMem_disjoint₂
  have h2 := sep_union_of_disjoint
    (P := Eq ((Int.toBytes 8 boxPtr.toNat).At (objAddr + 24))) rfl boxMem_disjoint₁
  exact sep_of_sep_right h1 fun m hm => hm ▸ ⟨_, h2⟩

open Std.ExtHashMap in
/-- The size field of `boxMem`. -/
theorem boxMem_size :
    ∃ R : Mem 64 → Prop, boxMem =⋆ Eq ((Int.toBytes 8 1).At (objAddr + 8)) ⋆ R :=
  ⟨_, sep_union_of_disjoint (P := Eq ((Int.toBytes 8 1).At (objAddr + 8))) rfl boxMem_disjoint₂⟩

open Std.ExtHashMap in
/-- The payload of the box of `boxMem`. -/
theorem boxMem_box :
    ∃ R : Mem 64 → Prop, boxMem =⋆ Eq ((Int.toBytes 8 0).At (boxPtr + 8)) ⋆ R := by
  have h1 := sep_union_of_disjoint
    (P := Eq ((Int.toBytes 8 1).At (objAddr + 8))) rfl boxMem_disjoint₂
  have h2 := sep_union_of_disjoint
    (P := Eq ((Int.toBytes 8 boxPtr.toNat).At (objAddr + 24))) rfl boxMem_disjoint₁
  exact sep_of_sep_right h1 fun m hm => hm ▸ sep_of_sep_right h2 fun m' hm' =>
    hm' ▸ ⟨emp, by rw [sep_emp]⟩

/-- `boxMem` holds the `Array UInt64` `#[0]` at `objAddr`: a heap of the array and its box. -/
theorem array_box : SysVObj.At objAddr (#[0] : Array UInt64) boxMem := by
  obtain ⟨_, hs⟩ := boxMem_size
  obtain ⟨_, hw⟩ := boxMem_word
  obtain ⟨_, hb⟩ := boxMem_box
  refine ⟨.ofList [(2 ^ 33, (⟨1, 0, 0, LeanFFI.Layout.tagArray⟩, .array 1 [2 ^ 33 + 64])),
      (2 ^ 33 + 64, (⟨1, 16, 0, 0⟩, .ctor [] (LeanFFI.leBytes 8 0)))],
    encodesView_ofList (by decide) (by decide) ?_, by decide, _, 1, [2 ^ 33 + 64], rfl, rfl, rfl,
    fun i hw _ => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      LeanFFI.FootAt, LeanFFI.Obj.footprint]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [leBytes_eq_toBytes]; exact bytesAt_of_sep hs (by decide)
    · have : LeanFFI.wordBytes [2 ^ 33 + 64] = Int.toBytes 8 boxPtr.toNat := by
        simp [LeanFFI.wordBytes, leBytes_eq_toBytes, boxPtr, objAddr]
      rw [this]; exact bytesAt_of_sep hw (by decide)
    · simp only [LeanFFI.wordBytes, List.flatMap_nil, List.nil_append]
      rw [leBytes_eq_toBytes]; exact bytesAt_of_sep hb (by decide)
  · obtain rfl : i = 0 := by simp at hw; lia
    exact ⟨show LeanFFI.IsObjPtr (2 ^ 33 + 64) by decide, _, rfl, rfl, rfl⟩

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

theorem readBoxRc_admits : Profile.admits readBoxRc "readBoxRc" = true := by decide +kernel

theorem readBoxRc_not (f : Array UInt64 → UInt64) : ¬ Implements readBoxRc "readBoxRc" f := by
  intro h
  letI := mkLayout readBoxRc (by decide)
  obtain ⟨hm, hev⟩ := Implements.eventually_obj (#[0] : Array UInt64) array_box
    boxMem_above h (by decide) 0
  generalize hpc' : Option.get _ _ = pc at hev
  have : pc = readBoxRc.toExecutable.addrOf 1 := by
    rw [← hpc']
    simp only [Kraken.label?_eq_some_addrOf (show readBoxRc.findIdx? (·.isLabel "readBoxRc") = some 0
      from rfl), Option.get_some]
    exact Profile.addrOf_eq_of_labels (Nat.le_succ 0) fun m h1 h2 => by
      obtain rfl : m = 0 := by lia
      exact ⟨_, rfl⟩
  subst this
  cases hev with
  | done _ hq => exact absurd hq.1 (by decide)
  | step _ mid hstep hrest =>
    unfold step1 at hstep
    rw [Profile.step_eq_tree (k := 1) rfl] at hstep
    letI : Kraken.Labels := readBoxRc.toExecutable.labels
    letI : AddressSize := ⟨.W64⟩
    simp [Profile.tree, Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp,
      MachineData.load, Kraken.require_access, Kraken.Effects.All] at hstep
    generalize hA : AddrExpr.interp (⸨mem| 24(%rdi) ⸩ : AddrExpr) _ _ = A at hstep
    obtain rfl : A = objAddr + 24 := by rw [← hA]; rfl
    obtain ⟨R1, hR1⟩ := boxMem_word
    have hload : Mem.loadInt (objEntryState readBoxRc 0 0 0 boxMem).dmem (objAddr + 24) 8 =
        some (Int.ofBytes (Int.toBytes 8 boxPtr.toNat)) :=
      AsmExtern.Frame.loadInt_union (Mem.loadInt_sep _ _ _ _ _ hR1 (Int.toBytes_length _ _) (by decide))
    simp only [hload] at hstep
    simp only [show (objAddr + 24).toNat + 8 ≤ UInt64.size from by decide, ↓reduceDIte] at hstep
    simp [Kraken.Effects.All, MachineData.set] at hstep
    rcases eventually_cases (hrest _ hstep) with hq | ⟨mid2, hstep2, -⟩
    · exact absurd hq.1 (by decide)
    · unfold step1 at hstep2
      rw [Profile.step_eq_tree (k := 2) rfl] at hstep2
      simp [Profile.tree, Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp,
        MachineData.load, Kraken.require_access] at hstep2
      generalize hA2 : AddrExpr.interp (⸨mem| (%rax) ⸩ : AddrExpr) _ _ = A at hstep2
      obtain rfl : A = boxPtr := by rw [← hA2]; rfl
      have hO : boxPtr ∉ boxMem := by
        simp only [boxMem, boxPtr, objAddr, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff,
          mem_At_iff, Int.toBytes_length, not_or]
        refine ⟨?_, ?_, ?_⟩ <;> rintro ⟨i, hi, h⟩ <;> bv_omega
      have hn : Mem.loadInt (objEntryState readBoxRc 0 0 0 boxMem).dmem boxPtr 8 = none :=
        Objects.loadInt_none (i := 0) (by lia)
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

theorem readPastA_admits : Profile.admits readPastA "readPastA" = true := by decide +kernel

theorem readPastA_not (f : Array UInt64 → UInt64) :
    ¬ Implements readPastA "readPastA" f := by
  intro h
  obtain ⟨mid, hstep⟩ := Objects.first_step (#[] : Array UInt64) array_empty
    emptyObjMem_above h (by decide) rfl _ rfl rfl (by decide)
  letI := mkLayout readPastA (by decide)
  letI : Kraken.Labels := readPastA.toExecutable.labels
  letI : AddressSize := ⟨.W64⟩
  simp [Profile.tree, Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp,
    MachineData.load, Kraken.require_access] at hstep
  generalize hA : AddrExpr.interp (⸨mem| 24(%rdi) ⸩ : AddrExpr) _ _ = A at hstep
  obtain rfl : A = objAddr + 24 := by rw [← hA]; rfl
  have hn : Mem.loadInt (objEntryState readPastA 0 0 0).dmem (objAddr + 24) 8 = none :=
    Objects.loadInt_none (i := 0) (by lia)
      (Objects.objEntryState_get?_none _ (by decide) 0 0 (by decide) (by decide) 0 _ (by decide)
        (by decide))
  simp only [hn] at hstep
  split at hstep <;> exact hstep

end AsmExternTests.Arrays
