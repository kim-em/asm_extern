/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExternal.ABI.Float
public import Kraken.X64.Sep
public import Kraken.Tactics

/-!
# Stepping through `float-v1` routines

`kstep` (Kraken's symbolic execution) does not unfold the SSE semantics, so this file adds the
definitions it needs to its unfolding set, and proves the lemmas a proof uses at a constant load:

* `movScalar_rip_load`: `movss L(%rip), %xmm` reads the four bytes at `L` from a separation-logic
  premise. It is applied with `rw` where `kstep` stops (`MachineData.movScalar` is deliberately
  not unfolded by `kstep`, so that the load stays in this form).
* `get512_set512_self`, `get512_set512_ne`, `low_replaceLow`: the low 32 bits of an xmm
  register after a scalar write.
-/

open Kraken (Labels label! require_access)
open Kraken.X64

@[expose] public section

-- TRACKING: Kraken's kstep does not unfold the SSE semantics; upstream these attributes
attribute [kstep] AvxOperation.interp AvxRegOrMem.interpScalar MachineData.sseScalar
  MachineData.setAvxLegacyReg RegZmms.get RegZmms.setLegacy

namespace AsmExternal.FloatStep

theorem get512_set512_self (s : RegZmms) (r : RegMm) (v : BitVec 512) :
    (s.set512 r v).get512 r = v := by
  cases r <;> rfl

theorem get512_set512_ne (s : RegZmms) (r r' : RegMm) (v : BitVec 512) (h : r ≠ r') :
    (s.set512 r v).get512 r' = s.get512 r' := by
  cases r <;> cases r' <;> first | rfl | exact absurd rfl h

theorem low_replaceLow (old : BitVec 512) (new : BitVec 128) :
    ((old.replaceLow new).setWidth 128).setWidth 32 = new.setWidth 32 := by
  simp only [BitVec.replaceLow]
  ext i hi
  simp [show i < 128 by omega, show i < 512 by omega]
  rw [BitVec.getElem_append]
  simp [show i < 128 by omega]

theorem dataBytes_append (p q : Program) : dataBytes (p ++ q) = dataBytes p ++ dataBytes q := by
  simp [dataBytes]

theorem dataBytes_cons_byteArray (a : ByteArray) (p : Program) :
    dataBytes (.byteArray a :: p) = a.toList ++ dataBytes p := by
  simp [dataBytes]

theorem dataBytes_cons_label (l : Kraken.Label) (p : Program) :
    dataBytes (.label l :: p) = dataBytes p := by
  simp [dataBytes]

theorem dataBytes_nil : dataBytes ([] : Program) = [] := rfl

/-- The address of `L(%rip)` is `L`. -/
theorem rip_addr [Labels] (s : Reg64s) (l : Kraken.Label) (p : Std.Rco Int64) :
    ((@AddrExpr.interp _ ⟨.W64⟩ ⟨some .rip, none, .sub (.label l) .after_current_instruction⟩ s p)
      ).zeroExtend 64 = (label! l).toBitVec := by
  simp only [AddrExpr.interp, ConstExpr.interp!, Int.add_zero, BitVec.ofInt_add,
    ← Int64.toInt_toBitVec, BitVec.ofInt_toInt, Int64.toBitVec_sub]
  rw [BitVec.add_comm, BitVec.sub_add_cancel]
  simp

/-- `movss L(%rip), %xmm`: a 4-byte load from `L`, given the bytes there. -/
theorem movScalar_rip_load {_ : Labels} (s : MachineData) (d : AvxReg .W128) (l : Kraken.Label)
    (p : Std.Rco Int64) (next : MachineData → Effects) (bs : List UInt8) (R : DataMem → Prop)
    (m : DataMem) (h_mem : m =⋆ Eq (bs.At (label! l).toBitVec) ⋆ R) (h_len : bs.length = 4)
    (hm : s.dmem = m) :
    @MachineData.movScalar _ ⟨.W64⟩ s .W32 (.avx d)
        (.mem ⟨some .rip, none, .sub (.label l) .after_current_instruction⟩) p next =
      require_access require_read_access (label! l).toBitVec (UInt64.ofNat 4) (fun _ =>
        next (s.setAvxLegacyReg d ((BitVec.ofInt 32 (Int.ofBytes bs)).zeroExtend 128))) := by
  simp only [MachineData.movScalar, RegOrMem.interp]
  subst hm
  rw [rip_addr, load_sep s _ .W32 _ bs R h_mem h_len]

end AsmExternal.FloatStep
