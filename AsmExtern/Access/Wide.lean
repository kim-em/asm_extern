/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExtern.Access.Stack
import all Kraken.Separation
import all Kraken.Mem

/-!
# The access rule for 16-byte loads

`movdqu` from memory loads 16 bytes with `MachineData.loadAvx`, without an alignment check.
`loadAvx_eq` writes that load as `readTree`: one read span of `n` bytes, then the continuation
with the value there, or a failure if memory does not hold them. `readTree_ok` is the analogue of
`memOkS_load` for `readTree`: a constant, an indexed address or a stack load reads only what
`ReadOKS` allows.
-/

open Kraken (Labels label!)
open Kraken.X64 Kraken.X64.Stack

@[expose] public section

namespace AsmExtern.Profile

/-- An `n`-byte read at `addr` in memory `m`: one read span, then `k` with the value there, or `e`
if `m` does not hold the bytes. -/
def readTree (m : Mem 64) (addr : BitVec 64) (n : Nat) (k : Int → Effects) (e : Effects) :
    Effects :=
  Kraken.require_access .require_read_access addr (UInt64.ofNat n) fun _ =>
    match Mem.loadInt m addr n with
    | some i => k i
    | none => e

/-- A vector load without the alignment check is a `readTree`. -/
theorem loadAvx_eq (s : MachineData) (addr : BitVec 64) (w : AvxWidth)
    (ret : w.type → MachineData → Effects) :
    s.loadAvx addr w ret = readTree s.dmem addr w.bytes (fun i => ret (.ofInt _ i) s)
      (.unimplemented "AVX nonmem load not supported") := by
  simp only [MachineData.loadAvx, Bool.false_and, Bool.false_eq_true, ↓reduceIte, readTree]
  rfl

/-- A read whose bytes memory holds, at an address whose spans satisfy `ok`. -/
theorem readTree_some {m : Mem 64} {addr : BitVec 64} {n : Nat} {k : Int → Effects}
    {e : Effects} {i : Int} (hi : Mem.loadInt m addr n = some i) (hn : n < 2 ^ 64)
    {ok : Std.Rco Kraken.AddressBound → Prop} {P Q : MachineState → Prop}
    (hok : ∀ sp, SpanOf addr n sp → ok sp) (hk : (k i).All Q → SafeR ok P (k i))
    (hall : (readTree m addr n k e).All Q) : SafeR ok P (readTree m addr n k e) := by
  unfold readTree at hall ⊢
  rw [Kraken.Effects.All_require_read_access, hi] at hall
  simp only [hi]
  refine safeR_require_access_of _ _ (fun sp hsp => hok sp fun a h1 h2 => ?_) _ (hk hall)
  obtain ⟨j, hj, hx⟩ := hsp a h1 h2
  exact ⟨j, by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hn] at hj; exact hj, hx⟩

section
variable [Labels] {t : Program} {base : BitVec 64} {G : Prop} {r : BitVec 64} {S K : Nat}
  {f : Frame}

/-- **A memory source of `n` bytes with stack memory** in frame `f`, read by a `readTree` whose
failure `e` has no successful outcome: a constant, an indexed address or a stack load, as in
`memOkS_load`. -/
theorem readTree_ok (hC : ConstsOK t base) {n : Nat} (hn : n < 2 ^ 64) {a : AddrExpr}
    (hc : memOkS t S K f n a = true) (hG : idxM a = true → G) (s : MachineData)
    (hs : Env t base r S K f s) (p : Std.Rco Int64) (k : Int → Effects) (e : Effects)
    (P Q : MachineState → Prop) (he : ¬ e.All Q)
    (hk : ∀ i, (k i).All Q → SafeR (ReadOKS base (dataSize t) G s.dmem r S K f) P (k i))
    (hall : (readTree s.dmem ((@AddrExpr.interp _ ⟨.W64⟩ a s.regs p).zeroExtend 64) n k e).All Q) :
    SafeR (ReadOKS base (dataSize t) G s.dmem r S K f) P
      (readTree s.dmem ((@AddrExpr.interp _ ⟨.W64⟩ a s.regs p).zeroExtend 64) n k e) := by
  have hS := hs.hS
  have hK := hs.hK
  unfold maxStack at hS
  unfold maxStackArgs at hK
  by_cases hst : stackRead S K f n a = true
  · -- A stack load: inside the reservation above the load floor, or the stack arguments.
    unfold stackRead at hst
    split at hst
    · rename_i d hd
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, inReserve, inArgs] at hst
      have haddr := stack_addr hd s.regs p
      rw [hs.rsp, frame_addr] at haddr
      obtain ⟨X, hX⟩ := hs.stack
      have hfl : loadFloor f ≤ d := hst.1.2
      have hlo : -((readLo f : Nat) : Int) ≤ d - f.depth := by
        unfold readLo; unfold loadFloor at hfl; split at hfl <;> simp_all <;> lia
      rcases hst.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hoff := stack_offset r (d - f.depth) S (by lia)
        have hoff' := stack_offset r (d - f.depth) (min S (readLo f)) (by lia)
        obtain ⟨v, hv⟩ := loadInt_owned hX (by lia) ((S : Int) + (d - f.depth)).toNat n
          (by lia) (by lia)
        rw [haddr.trans hoff] at hall ⊢
        exact readTree_some hv hn (fun sp hsp => .inr (.inl (inConsts_of_offset
          (hoff.symm.trans hoff') (by lia) (by lia) sp hsp))) (hk v) hall
      · have hoff := stack_offset_args r (d - f.depth) h1
        rw [Std.ExtHashMap.sep_comm_l] at hX
        obtain ⟨v, hv⟩ := loadInt_owned hX (by lia) (d - f.depth - 8).toNat n (by lia) (by lia)
        rw [haddr.trans hoff] at hall ⊢
        exact readTree_some hv hn (fun sp hsp => .inr (.inr (inConsts_of_offset rfl (by lia)
          (by lia) sp hsp))) (hk v) hall
    · cases hst
  have hm : memOk t n a = true := by simpa [memOkS, hst] using hc
  by_cases hk' : constOk t n a = true
  · -- A constant: inside the constants.
    obtain ⟨b, i, disp⟩ := a
    match b, i, disp, hk' with
    | some .rip, none, .sub (.label l) .after_current_instruction, hk' =>
      simp only [constOk] at hk'
      split at hk'
      · rename_i o ho
        have ho' : o + n ≤ dataSize t := of_decide_eq_true hk'
        have haddr : ((@AddrExpr.interp _ ⟨.W64⟩
            ⟨some .rip, none, .sub (.label l) .after_current_instruction⟩
            s.regs p).zeroExtend 64 : BitVec 64) = base + .ofNat 64 o := by
          rw [← hC.1 l o ho]
          simp only [AddrExpr.interp, ConstExpr.interp!, Width.bits, BitVec.setWidth_eq,
            Int.add_zero]
          rw [BitVec.ofInt_add, ofInt_toInt64, ofInt_toInt64, Int64.toBitVec_sub, BitVec.add_comm]
          exact BitVec.sub_add_cancel ..
        obtain ⟨R, hR⟩ := hasConsts_sub hs.consts hC.2 o n ho'
        have hv := Mem.loadInt_sep _ _ n R _ hR (by simp [dataSize] at ho' ⊢; lia) (by lia)
        rw [haddr] at hall ⊢
        refine readTree_some hv hn (fun sp hsp => .inl (.inl fun x h1 h2 => ?_)) (hk _) hall
        obtain ⟨j, hj, rfl⟩ := hsp x h1 h2
        have hb := base.isLt
        refine ⟨o + j, by lia, ?_⟩
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        lia
      · cases hk'
  · -- An indexed address: inside data memory, when the load succeeds.
    have hi : indexedOk a = true := by simpa [memOk, hk'] using hm
    have hb : idxM a = true := by
      obtain ⟨b, idx, disp⟩ := a
      cases b with
      | none => simp [indexedOk] at hi
      | some b => cases b with
        | rip => simp [indexedOk] at hi
        | reg r =>
          cases r
          all_goals first
            | rfl
            | (cases disp <;> simp (config := { decide := true }) [indexedOk] at hi)
    generalize ((@AddrExpr.interp _ ⟨.W64⟩ a s.regs p).zeroExtend 64 : BitVec 64) = addr at hall ⊢
    cases h : Mem.loadInt s.dmem addr n with
    | none =>
      unfold readTree at hall
      rw [Kraken.Effects.All_require_read_access, h] at hall
      exact (he hall).elim
    | some i =>
      refine readTree_some h hn (fun sp hsp => .inl (.inr ⟨hG hb, fun x h1 h2 => ?_⟩)) (hk i) hall
      obtain ⟨j, hj, rfl⟩ := hsp x h1 h2
      unfold Mem.loadInt at h
      obtain ⟨bs, hbs, -⟩ := Option.map_eq_some_iff.mp h
      have := mem_of_loadBytes hbs j hj
      have he' : BitVec.ofNat 64 ((addr.toNat + j) % 2 ^ 64) = addr + BitVec.ofNat 64 j := by
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_add, Nat.mod_eq_of_lt (show j < 2 ^ 64 by lia)]
      rw [he']
      exact this

/-- **A 16-byte vector load** (`movdqu` from memory) of a constant, an indexed address or a stack
load. -/
theorem memOkS_loadAvx (hC : ConstsOK t base) {a : AddrExpr}
    (hc : memOkS t S K f 16 a = true) (hG : idxM a = true → G) (s : MachineData)
    (hs : Env t base r S K f s) (p : Std.Rco Int64)
    (ret : AvxWidth.W128.type → MachineData → Effects) (P Q : MachineState → Prop)
    (hret : ∀ v, (ret v s).All Q → SafeR (ReadOKS base (dataSize t) G s.dmem r S K f) P (ret v s))
    (hall : (@AvxRegOrMem.interp _ _ ⟨.W64⟩ (.mem a) s p ret false).All Q) :
    SafeR (ReadOKS base (dataSize t) G s.dmem r S K f) P
      (@AvxRegOrMem.interp _ _ ⟨.W64⟩ (.mem a) s p ret false) := by
  simp only [AvxRegOrMem.interp, loadAvx_eq] at hall ⊢
  exact readTree_ok hC (by decide) hc hG s hs p _ _ P Q (fun h => h) (fun _ => hret _) hall

end

end AsmExtern.Profile
