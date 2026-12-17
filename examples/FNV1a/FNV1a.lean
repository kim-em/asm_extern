/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExtern
import Kraken.SeparationTactics
import Kraken.Tactics

/-!
# FNV-1a over a borrowed `ByteArray`

`ByteArray.fnv1a` below is compiled to a nine-instruction loop that reads the bytes of its
argument, a Lean `ByteArray` passed as a borrowed `lean_object*`. The file has
four parts:

1. `fnv1a.prototype`, the 64-bit FNV-1a hash, in plain Lean;
2. `prog`, the assembly: it loads the size field `m_size` at offset 8 of the object, then hashes
   the bytes at offset 24 one at a time;
3. `fnv1a.spec`, a proof that `prog` computes `fnv1a.prototype` under the System V calling
   convention, in Kraken's model of x86-64. `asm_exec` does not handle loops, so the proof is
   written out: the loop is proved with `tailrec_loop` and an invariant (the index, and the hash
   of the bytes before it), one iteration at a time (`loop_body`);
4. the one-line `@[asm_extern fnv1a.spec] def ByteArray.fnv1a := fnv1a.prototype`.

The object is a read-only fact about memory (`SysVObj.At`): the proof reads the size and the
bytes from its footprint (`SysVObj.Lawful.foot`), and every load's bounds goal (that the byte at
`rdx` lies inside the data) comes from the loop condition `rdx < m_size`.
-/

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.Stack AsmExtern

public section

namespace FNV1a

/-! ## The prototype -/

/-- The FNV-1a 64-bit offset basis. -/
def offsetBasis : UInt64 := 14695981039346656037

/-- The FNV 64-bit prime, `2^40 + 2^8 + 0xb3`. -/
def prime : UInt64 := 1099511628211

/-- One step of FNV-1a: xor in the byte, then multiply by the prime. -/
def fnvStep (h : UInt64) (x : UInt8) : UInt64 := (h ^^^ x.toUInt64) * prime

/-- FNV-1a, 64-bit, over the bytes of `b`. -/
def fnv1a.prototype (b : @& ByteArray) : UInt64 := b.data.foldl fnvStep offsetBasis

-- The published test vectors (Fowler, Noll, Vo).
#guard fnv1a.prototype ByteArray.empty == 0xcbf29ce484222325
#guard fnv1a.prototype "a".toUTF8 == 0xaf63dc4c8601ec8c
#guard fnv1a.prototype "foobar".toUTF8 == 0x85944171f73967e8

/-! ## The assembly -/

/-- `rdi` is the object; `rcx` its size, `rdx` the index, `rax` the hash and `r8` the prime. -/
def prog : Program := ⸨prog|
fnv1a:
  movq 8(%rdi), %rcx
  movabsq $0xcbf29ce484222325, %rax
  movabsq $0x100000001b3, %r8
  xorl %edx, %edx
loop:
  cmpq %rcx, %rdx
  je done
  movb 24(%rdi,%rdx), %r9b
  xorb %r9b, %al
  imulq %r8, %rax
  incq %rdx
  jmp loop
done:
  ret
⸩

/-! ## The proof -/

/-- The hash of the first `i` bytes: the loop invariant. -/
def hashTake (bs : List UInt8) (i : Nat) : UInt64 := (bs.take i).foldl fnvStep offsetBasis

theorem hashTake_succ (bs : List UInt8) (i : Nat) (h : i < bs.length) :
    hashTake bs (i + 1) = fnvStep (hashTake bs i) bs[i] := by
  simp only [hashTake, List.take_add_one, List.getElem?_eq_getElem h, Option.toList_some,
    List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- One iteration, from `loop:` back to `loop:` or on to `done:`. At index `i = rdx` it either
leaves (when `i` is the size) or hashes the byte `bs[i]`, read from the object's data. -/
theorem loop_body [WellFormedLayout prog] (s : MachineData) (bs : List UInt8) (i : Nat)
    {R0 : Mem 64 → Prop} (h : s.dmem =⋆ Eq (bs.At (s.regs.rdi.toBitVec + 24)) ⋆ R0) (hn : bs.length < 2 ^ 64)
    (hrcx : s.regs.rcx.toNat = bs.length) (hrdx : s.regs.rdx.toNat = i)
    (hr8 : s.regs.r8 = 1099511628211) (hi : i ≤ bs.length) :
    Eventually (step1 prog.toExecutable)
      (fun st => st.data.regs.rdi = s.regs.rdi ∧ st.data.regs.rcx = s.regs.rcx ∧
        st.data.regs.r8 = s.regs.r8 ∧ st.data.regs.rsp = s.regs.rsp ∧ st.data.df = s.df ∧
        SysV.SavedRegs s st.data ∧ st.data.dmem = s.dmem ∧
        ((i = bs.length ∧ st.pc = prog.toExecutable.addrOf 13 ∧ st.data.regs.rax = s.regs.rax) ∨
         (∃ hlt : i < bs.length, st.pc = prog.toExecutable.addrOf 5 ∧
           st.data.regs.rdx = s.regs.rdx + 1 ∧
           st.data.regs.rax = fnvStep s.regs.rax bs[i])))
      ⟨s, prog.toExecutable.addrOf 5⟩ := by
  sym =>
  kstep 2
  tactic =>
  rename_i v status
  have hv : v = s.regs.rdx.toBitVec - s.regs.rcx.toBitVec := by grind
  by_cases hin : i = bs.length
  · have hc : (v == BitVec.zero 64) = true := by
      have e : s.regs.rdx.toBitVec = s.regs.rcx.toBitVec :=
        BitVec.eq_of_toNat_eq (show s.regs.rdx.toNat = s.regs.rcx.toNat by lia)
      rw [hv, e]; simp [BitVec.zero]
    simp only [hc, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact .done _ ⟨rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, .inl ⟨hin, rfl, rfl⟩⟩
  · have hc : (v == BitVec.zero 64) = false := by
      rw [hv]; simp only [BitVec.zero, beq_eq_false_iff_ne]
      intro h0
      have := congrArg BitVec.toNat h0
      have h1 : s.regs.rdx.toBitVec.toNat = i := hrdx
      have h2 : s.regs.rcx.toBitVec.toNat = bs.length := hrcx
      rw [BitVec.toNat_sub, h1, h2] at this
      simp at this
      lia
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    have hlt : i < bs.length := by lia
    have hin' : ((s.regs.rdi.toBitVec + s.regs.rdx.toBitVec + 24#64) -
        (s.regs.rdi.toBitVec + 24)).toNat + 1 ≤ bs.length := by
      have e : s.regs.rdi.toBitVec + s.regs.rdx.toBitVec + 24#64 - (s.regs.rdi.toBitVec + 24) =
          s.regs.rdx.toBitVec := by bv_omega
      rw [e]; show s.regs.rdx.toNat + 1 ≤ _; lia
    have hidx : (s.regs.rdi.toBitVec + s.regs.rdx.toBitVec + 24#64 -
        (s.regs.rdi.toBitVec + 24)).toNat = i := by
      have e : s.regs.rdi.toBitVec + s.regs.rdx.toBitVec + 24#64 - (s.regs.rdi.toBitVec + 24) =
          s.regs.rdx.toBitVec := by bv_omega
      rw [e]; exact hrdx
    sym =>
    kstep 1
    case h_mem => tactic =>
      simp (config := { zetaDelta := true })
      exact AsmExtern.FloatStep.consts_slice h (by lia) hin'
    case h_len => exact AsmExtern.FloatStep.slice_length hin'
    kstep 4
    tactic =>
    refine .done _ ⟨rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, .inr ⟨hlt, rfl, ?_, ?_⟩⟩
    · simp (config := { zetaDelta := true })
    · simp (config := { zetaDelta := true }) only [hidx, List.drop_eq_getElem_cons hlt,
        List.take_succ_cons, List.take_zero, Nat.shiftRight_zero, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, setWidth_replaceLow8, replaceLow_xor8, Int.ofBytes_cons]
      rw [hr8]
      apply UInt64.toBitVec_inj.mp
      simp [fnvStep, prime, Int.ofBytes]

/-- The routine computes `fnv1a.prototype`: the prologue reads the size, the loop runs
`tailrec_loop` with the invariant `rax = hashTake bs i`, and the epilogue returns. The value of
the argument is read from the entry memory, and the memory holds at most one `ByteArray` at `rdi`
(`SysVObj.Lawful.unique`). -/
theorem fnv1a.spec : Implements prog "fnv1a" fnv1a.prototype := by
  refine Implements.introPre (by decide) (by decide) (by decide) ?_
  intro _ R ra sa hsa
  obtain rfl := List.eq_nil_of_length_eq_zero hsa
  rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? rfl]
  intro t hcall
  obtain ⟨m0, ⟨⟨b0, hb0⟩, -⟩, hpart⟩ := SysV.Call.pre hcall
  have hb := SysVObj.Lawful.part hb0 hpart
  obtain ⟨hal, hdf, hmem⟩ := hcall
  simp only [stackArgs_nil, Std.ExtHashMap.emp_sep] at hmem
  obtain ⟨⟨hp0, -, hpn⟩, ⟨Rs, hsz⟩, ⟨R0, hdat⟩⟩ := SysVObj.Lawful.foot hb
  generalize hbs : b0.data.toList = bs at hpn hsz hdat
  have hn : bs.length < 2 ^ 64 := by have := t.regs.rdi.toBitVec.isLt; lia
  let Q (st : MachineState) : Prop :=
    st.pc = prog.toExecutable.addrOf 13 ∧ st.data.regs.rax = hashTake bs bs.length ∧
    st.data.regs.rsp = t.regs.rsp ∧ st.data.df = false ∧ SysV.SavedRegs t st.data ∧
    st.data.dmem = t.dmem
  refine eventually_trans _ Q _ _ ?_ ?_
  · sym =>
    kstep 1
    case h_mem => tactic => simp (config := { zetaDelta := true }); exact hsz
    case h_len => exact Int.toBytes_length _ _
    kstep 3
    tactic =>
    rename_i v32 _
    have hv32 : v32 = 0 := by grind
    refine tailrec_loop
      (onLoop := fun (i : Nat) st =>
        st.pc = prog.toExecutable.addrOf 5 ∧ i ≤ bs.length ∧
        st.data.regs.rdi = t.regs.rdi ∧ st.data.regs.rcx.toNat = bs.length ∧
        st.data.regs.rdx.toNat = i ∧ st.data.regs.rax = hashTake bs i ∧
        st.data.regs.r8 = 1099511628211 ∧ st.data.regs.rsp = t.regs.rsp ∧
        st.data.df = false ∧ SysV.SavedRegs t st.data ∧ st.data.dmem = t.dmem)
      (onExit := fun _ => Q)
      (fun i' i => bs.length - i' < bs.length - i)
      (InvImage.wf (fun i => bs.length - i) Nat.lt_wfRel.wf) 0
      ⟨rfl, Nat.zero_le _, rfl, ?_, ?_, rfl, rfl, rfl, hdf, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
      ?_ (fun _ h => h)
    · show (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 ↑bs.length))).toNat = bs.length
      rw [ofBytes_toBytes]
      simp only [Int.take, BitVec.toNat_ofInt]
      lia
    · simp (config := { zetaDelta := true }) [hv32]
    · rintro i ⟨s, pc⟩ ⟨hpc, hi, hrdi, hrcx, hrdx, hrax, hr8, hrsp, hdf', hsaved, hdm⟩
      dsimp only at hpc hi hrdi hrcx hrdx hrax hr8 hrsp hdf' hsaved hdm
      subst hpc
      have h : s.dmem =⋆ Eq (bs.At (s.regs.rdi.toBitVec + 24)) ⋆ R0 := by rw [hdm, hrdi]; exact hdat
      refine eventually_weaken _ _ _ _ ?_ (loop_body s bs i h hn hrcx hrdx hr8 hi)
      rintro st ⟨hrdi', hrcx', hr8', hrsp', hdf'', hsaved', hdm', hcase⟩
      have hsaved_t : SysV.SavedRegs t st.data :=
        ⟨hsaved'.1.trans hsaved.1, hsaved'.2.1.trans hsaved.2.1,
         hsaved'.2.2.1.trans hsaved.2.2.1, hsaved'.2.2.2.1.trans hsaved.2.2.2.1,
         hsaved'.2.2.2.2.1.trans hsaved.2.2.2.2.1, hsaved'.2.2.2.2.2.trans hsaved.2.2.2.2.2⟩
      rcases hcase with ⟨rfl, hpc', hrax'⟩ | ⟨hlt, hpc', hrdx', hrax'⟩
      · exact .break ⟨hpc', hrax'.trans hrax, hrsp'.trans hrsp, hdf''.trans hdf', hsaved_t,
          hdm'.trans hdm⟩
      · refine .loop (i + 1) ⟨hpc', hlt, hrdi'.trans hrdi, by rw [hrcx']; exact hrcx, ?_,
          ?_, hr8'.trans hr8, hrsp'.trans hrsp, hdf''.trans hdf', hsaved_t, hdm'.trans hdm⟩
          (Nat.sub_lt_sub_left hlt (Nat.lt_succ_self i)) (fun _ h => h)
        · rw [hrdx', UInt64.toNat_add, hrdx]; simp; exact Nat.lt_of_le_of_lt hlt hn
        · rw [hrax', hrax, hashTake_succ bs i hlt]
  · rintro ⟨s, pc⟩ ⟨hpc, hrax, hrsp, hdf', hsaved, hdm⟩
    dsimp only at hpc hrax hrsp hdf' hsaved hdm
    subst hpc
    have h_ret : s.dmem =⋆ RetCell ra s.regs.rsp.toBitVec ⋆
        (Owned 0 (s.regs.rsp.toBitVec - 0#64) ⋆ (Consts prog ⋆ R)) := by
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
      have hxb : x.data.toList = bs := by rw [SysVObj.Lawful.unique hx hb, hbs]
      change Holds _ _
      rw [holds_uint64]
      show s.regs.rax = _
      rw [hrax, fnv1a.prototype, ← Array.foldl_toList, hxb, hashTake, List.take_length]

/-- The program is admitted by the profile (also checked by `@[asm_extern]`). -/
theorem fnv1a_admits : Profile.admits prog "fnv1a" = true := by decide +kernel

end FNV1a

/-! ## The binding -/

/-- FNV-1a, 64-bit, computed by the verified loop. -/
@[asm_extern FNV1a.fnv1a.spec] def ByteArray.fnv1a := FNV1a.fnv1a.prototype
