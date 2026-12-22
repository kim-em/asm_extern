/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

import Kraken.Tactics
import Kraken.X64.Sep
import Kraken.X64.Parser
public import AsmExtern


/-! # `Float32` routines

`fabs` (`Float32.abs`) and `fmin` (`Float32.minimum`) work on the bits in integer registers and
load the canonical NaN `0x7fc00000` from a constant after the code when the result is NaN; `fminOne`
also loads its second operand, `1.0`, from a constant (a RIP-relative `movss`). The proofs use the
bit-level facts of `AsmExtern.ABI.Float32Bits`. `tests/floats/rawnan.c` calls them from C with
raw NaN patterns. -/

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.Stack AsmExtern

public section

namespace AsmExternTests.Float

/-- A 32-bit `cmp x, c` followed by `ja`/`jbe`: the jump-above condition is `c < x`. -/
theorem above_iff (x c : BitVec 32) :
    ((((x - c).toNat : Int) != (x.toNat : Int) - (c.toNat : Int)) = false ∧ (x - c == 0#32) = false) ↔
      c < x := by
  simp only [bne_eq_false_iff_eq, beq_eq_false_iff_ne, ne_eq]
  constructor
  · rintro ⟨h1, h2⟩; bv_omega
  · intro h; constructor <;> bv_omega

namespace Fabs

def prog : Program := ⸨prog|
fabs:
  movd %xmm0, %eax
  andl $0x7fffffff, %eax
  cmpl $0x7f800000, %eax
  jbe .Ldone
  movl $0x7fc00000, %eax
.Ldone:
  movd %eax, %xmm0
  ret
⸩

open AsmExtern.FloatStep

theorem fabs_admits : AsmExtern.Profile.admits prog "fabs" [] = true := by decide +kernel

def fabs.prototype (x : Float32) : Float32 := Float32.abs x

theorem fabs.spec : Implements prog "fabs" fabs.prototype := by
  refine Implements.introConsts (stack := 0) (spec := fun R ra => ?_)
  rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? rfl]
  rintro t ⟨-, hdf, hmem⟩
  sym => kstep; tactic =>
  split <;> (sym => kstep; tactic =>
    refine Eventually.done _ ⟨?_, ⟨?_, hdf, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩, ?_⟩
    · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
    · simp (config := { zetaDelta := true })
    · exact Owned.intro hmem (Int.toBytes_length _ _)
    · rename_i h _
      simp (config := { zetaDelta := true }) only [SysVFn.Spec, entryArgs, xmmOf, HoldsIn, HoldsOut,
        SysVSSE.decode, SysVSSE.encode, SysVSSE.width, List.map] at h ⊢
      simp only [AvxReg.base, get512_set512_self, low_replaceLow, Nat.shiftRight_zero, BitVec.ofNat_toNat] at h ⊢
      generalize t.zmms.get512 RegMm.mm0 = X at h ⊢
      simp (disch := decide) only [BitVec.setWidth_setWidth_of_le, BitVec.setWidth_eq] at h ⊢
      generalize X.setWidth 32 = b at h ⊢
      rintro _ rfl
      simp only [fabs.prototype, F32.toBits_abs, F32.toBits_ofBits, F32.canon, F32.isNaNBits]
      simp only [BitVec.unsigned, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq,
        BitVec.zero_eq] at h
      by_cases hn : 2139095040#32 < b &&& 2147483647#32 <;>
        simp only [hn, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true]
      all_goals first
        | decide
        | (generalize b &&& 2147483647#32 = a at h hn; bv_omega))
#print axioms fabs.spec

end Fabs

@[asm_extern Fabs.fabs.spec] def fabs := Fabs.fabs.prototype

namespace Fmin

def fminCode : Program := ⸨prog|
fmin:
  movd %xmm0, %eax
  movd %xmm1, %ecx
  movl %eax, %edx
  andl $0x7fffffff, %edx
  cmpl $0x7f800000, %edx
  ja .Lnan
  movl %ecx, %edx
  andl $0x7fffffff, %edx
  cmpl $0x7f800000, %edx
  ja .Lnan
  movl %eax, %edx
  sarl $31, %edx
  orl $0x80000000, %edx
  xorl %eax, %edx
  movl %ecx, %esi
  sarl $31, %esi
  orl $0x80000000, %esi
  xorl %ecx, %esi
  cmpl %esi, %edx
  cmoval %ecx, %eax
  movd %eax, %xmm0
  ret
.Lnan:
  movss .LCnan(%rip), %xmm0
  ret
.LCnan:
⸩

def prog : Program := fminCode ++ ([.byteArray ⟨#[0, 0, 0xc0, 0x7f]⟩] : Program)

theorem fmin_admits : AsmExtern.Profile.admits prog "fmin" [] = true := by decide +kernel

open AsmExtern.FloatStep

def fmin.prototype (x y : Float32) : Float32 := Float32.minimum x y

theorem fmin.spec : Implements prog "fmin" fmin.prototype := by
  refine Implements.introConsts (stack := 0) (spec := @fun L R ra => ?_)
  rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? rfl]
  rintro t ⟨-, hdf, hmem⟩
  have hlab : (@Kraken.Labels.label! (Kraken.Executable.labels (Kraken.Layout.apply prog L.toLayout)) ".LCnan") =
      (Kraken.Layout.apply prog L.toLayout).addrOf 27 := by
    rw [Kraken.Labels.label!_of_label? (Kraken.label?_eq_some_addrOf (k := 26) rfl)]
    have h26 : prog[26]? = some (.label ".LCnan") := rfl
    rw [Kraken.Executable.addrOf_succ _ (n := 26)
      (by rw [Kraken.Layout.apply_getElem?, h26]; rfl)]
    simp [Kraken.Layout.size, h26]
  have hc : (Eq (([0, 0, 192, 127] : List UInt8).At
      (@Kraken.Labels.label! (Kraken.Executable.labels (Kraken.Layout.apply prog L.toLayout)) ".LCnan").toBitVec) ⋆
      (Eq ((Int.toBytes 8 ra.toBitVec.toInt).At t.regs.rsp.toBitVec) ⋆
        (Owned 0 (t.regs.rsp.toBitVec - 0#64) ⋆ R))) t.dmem := by
    have hC : Consts prog = Eq (([0, 0, 192, 127] : List UInt8).At
        ((Kraken.Layout.apply prog L.toLayout).addrOf 27).toBitVec) := by
      funext m
      unfold Consts
      have hb : dataBytes prog = [0, 0, 192, 127] := by
        rw [prog, dataBytes_append, show dataBytes fminCode = [] from rfl, dataBytes_cons_byteArray,
          dataBytes_nil]
        simp [ByteArray.toList, ByteArray.toList.loop, ByteArray.size, ByteArray.get!]
      rw [hb, show dataIdx prog = 27 from rfl]
      exact propext eq_comm
    rw [hC] at hmem
    rw [hlab, Std.ExtHashMap.sep_comm_l, Std.ExtHashMap.sep_comm_l (Eq _) (Owned _ _)]
    exact hmem
  sym => kstep; tactic =>
  split <;> rename_i h1
  · sym =>
    kstep
    case h_mem =>
      tactic =>
        simp only [BitVec.setWidth_eq, ofInt_int64]
        asm_exec_norm
        rw [rip_base]
        rw [Kraken.Labels.label!_of_label? (Kraken.label?_eq_some_addrOf (k := 26) rfl)] at hc
        exact hc
    case h_len => tactic => rfl
    kstep; tactic =>
    refine Eventually.done _ ⟨?_, ⟨?_, hdf, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩, ?_⟩
    · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
    · simp (config := { zetaDelta := true })
    · exact Owned.intro hmem (Int.toBytes_length _ _)
    · simp (config := { zetaDelta := true }) only [SysVFn.Spec, entryArgs, xmmOf, HoldsIn,
        HoldsOut, SysVSSE.decode, SysVSSE.encode, SysVSSE.width, List.map] at h1 ⊢
      simp only [AvxReg.base, get512_set512_self, low_replaceLow, Nat.shiftRight_zero,
        BitVec.ofNat_toNat] at h1 ⊢
      simp (disch := decide) only [BitVec.setWidth_setWidth_of_le, BitVec.setWidth_eq,
        BitVec.unsigned, Bool.and_eq_true,
        BitVec.zero_eq, Bool.not_eq_eq_eq_not, Bool.not_true] at h1 ⊢
      generalize (t.zmms.get512 RegMm.mm0).setWidth 32 = a at h1 ⊢
      generalize (t.zmms.get512 RegMm.mm1).setWidth 32 = b at h1 ⊢
      rintro _ rfl _ rfl
      simp only [fmin.prototype, F32.toBits_minimum, F32.toBits_ofBits, F32.canon, F32.isNaNBits]
      rw [show BitVec.ofInt 32 (Int.ofBytes [0, 0, 192, 127]) = 0x7fc00000#32 by decide]
      simp only [above_iff] at h1
      have hk : (2139095040#32 < 2143289344#32 &&& 2147483647#32) := by decide
      simp only [h1, hk, decide_true, ite_true,
        Bool.true_or]
  · sym => kstep; tactic =>
    split <;> rename_i h2
    · sym =>
      kstep
      case h_mem =>
        tactic =>
          simp only [BitVec.setWidth_eq, ofInt_int64]
          asm_exec_norm
          rw [rip_base]
          rw [Kraken.Labels.label!_of_label? (Kraken.label?_eq_some_addrOf (k := 26) rfl)] at hc
          exact hc
      case h_len => tactic => rfl
      kstep; tactic =>
      refine Eventually.done _ ⟨?_, ⟨?_, hdf, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩, ?_⟩
      · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
      · simp (config := { zetaDelta := true })
      · exact Owned.intro hmem (Int.toBytes_length _ _)
      · simp (config := { zetaDelta := true }) only [SysVFn.Spec, entryArgs, xmmOf, HoldsIn,
          HoldsOut, SysVSSE.decode, SysVSSE.encode, SysVSSE.width, List.map] at h1 h2 ⊢
        simp only [AvxReg.base, get512_set512_self, low_replaceLow, Nat.shiftRight_zero,
          BitVec.ofNat_toNat] at h1 h2 ⊢
        simp (disch := decide) only [BitVec.setWidth_setWidth_of_le, BitVec.setWidth_eq,
          BitVec.unsigned, Bool.and_eq_true,
          BitVec.zero_eq, Bool.not_eq_eq_eq_not, Bool.not_true] at h1 h2 ⊢
        generalize (t.zmms.get512 RegMm.mm0).setWidth 32 = a at h1 h2 ⊢
        generalize (t.zmms.get512 RegMm.mm1).setWidth 32 = b at h1 h2 ⊢
        rintro _ rfl _ rfl
        simp only [fmin.prototype, F32.toBits_minimum, F32.toBits_ofBits, F32.canon, F32.isNaNBits]
        rw [show BitVec.ofInt 32 (Int.ofBytes [0, 0, 192, 127]) = 0x7fc00000#32 by decide]
        simp only [above_iff] at h1 h2
        have hk : (2139095040#32 < 2143289344#32 &&& 2147483647#32) := by decide
        simp only [h1, h2, hk, decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false,
          Bool.or_true]
    · sym => kstep; tactic =>
      refine Eventually.done _ ⟨?_, ⟨?_, hdf, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩, ?_⟩
      · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
      · simp (config := { zetaDelta := true })
      · exact Owned.intro hmem (Int.toBytes_length _ _)
      · simp (config := { zetaDelta := true }) only [SysVFn.Spec, entryArgs, xmmOf, HoldsIn,
          HoldsOut, SysVSSE.decode, SysVSSE.encode, SysVSSE.width, List.map] at h1 h2 ⊢
        simp only [AvxReg.base, get512_set512_self, low_replaceLow, Nat.shiftRight_zero,
          BitVec.ofNat_toNat] at h1 h2 ⊢
        simp (disch := decide) only [BitVec.setWidth_setWidth_of_le, BitVec.setWidth_eq,
          BitVec.unsigned, Bool.and_eq_true,
          BitVec.zero_eq, Bool.not_eq_eq_eq_not, Bool.not_true] at h1 h2 ⊢
        generalize (t.zmms.get512 RegMm.mm0).setWidth 32 = a at h1 h2 ⊢
        generalize (t.zmms.get512 RegMm.mm1).setWidth 32 = b at h1 h2 ⊢
        rintro _ rfl _ rfl
        simp only [fmin.prototype, F32.toBits_minimum, F32.toBits_ofBits, F32.canon, F32.isNaNBits]
        simp only [above_iff] at h1 h2 ⊢
        simp only [h1, h2, decide_false, Bool.false_eq_true, ite_false, Bool.or_false, F32.key,
          BitVec.xor_comm]
#print axioms fmin.spec

end Fmin

@[asm_extern Fmin.fmin.spec] def fmin := Fmin.fmin.prototype

namespace FminOne

def fminOneCode : Program := ⸨prog|
fminOne:
  movss .LCone(%rip), %xmm1
  movd %xmm0, %eax
  movd %xmm1, %ecx
  movl %eax, %edx
  andl $0x7fffffff, %edx
  cmpl $0x7f800000, %edx
  ja .Lnan
  movl %ecx, %edx
  andl $0x7fffffff, %edx
  cmpl $0x7f800000, %edx
  ja .Lnan
  movl %eax, %edx
  sarl $31, %edx
  orl $0x80000000, %edx
  xorl %eax, %edx
  movl %ecx, %esi
  sarl $31, %esi
  orl $0x80000000, %esi
  xorl %ecx, %esi
  cmpl %esi, %edx
  cmoval %ecx, %eax
  movd %eax, %xmm0
  ret
.Lnan:
  movss .LCnan(%rip), %xmm0
  ret
.LCone:
⸩

def prog : Program :=
  fminOneCode ++
    ([.byteArray ⟨#[0, 0, 0x80, 0x3f]⟩, .label ".LCnan", .byteArray ⟨#[0, 0, 0xc0, 0x7f]⟩] : Program)

theorem fminOne_admits : AsmExtern.Profile.admits prog "fminOne" [] = true := by decide +kernel

open AsmExtern.FloatStep

def fminOne.prototype (x : Float32) : Float32 := Float32.minimum x (Float32.ofBits 0x3f800000)

theorem fminOne.spec : Implements prog "fminOne" fminOne.prototype := by
  refine Implements.introConsts (stack := 0) (spec := @fun L R ra => ?_)
  rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? rfl]
  rintro t ⟨-, hdf, hmem⟩
  have h27 : prog[27]? = some (.label ".LCone") := rfl
  have h28 : prog[28]? = some (.byteArray ⟨#[0, 0, 0x80, 0x3f]⟩) := rfl
  have hone : (@Kraken.Labels.label! (Kraken.Executable.labels (Kraken.Layout.apply prog L.toLayout)) ".LCone") = (Kraken.Layout.apply prog L.toLayout).addrOf 28 := by
    rw [Kraken.Labels.label!_of_label? (Kraken.label?_eq_some_addrOf (k := 27) rfl)]
    rw [Kraken.Executable.addrOf_succ _ (n := 27)
      (by rw [Kraken.Layout.apply_getElem?, h27]; rfl)]
    simp [Kraken.Layout.size, h27]
  have hnan : (@Kraken.Labels.label! (Kraken.Executable.labels (Kraken.Layout.apply prog L.toLayout)) ".LCnan") = (Kraken.Layout.apply prog L.toLayout).addrOf 28 + 4 := by
    rw [Kraken.Labels.label!_of_label? (Kraken.label?_eq_some_addrOf (k := 29) rfl)]
    rw [Kraken.Executable.addrOf_succ _ (n := 28)
      (by rw [Kraken.Layout.apply_getElem?, h28]; rfl)]
    simp [Kraken.Layout.size, h28]
    rfl
  have hc : (Eq (([0, 0, 128, 63] : List UInt8).At (@Kraken.Labels.label! (Kraken.Executable.labels (Kraken.Layout.apply prog L.toLayout)) ".LCone").toBitVec) ⋆
      (Eq (([0, 0, 192, 127] : List UInt8).At (@Kraken.Labels.label! (Kraken.Executable.labels (Kraken.Layout.apply prog L.toLayout)) ".LCnan").toBitVec) ⋆
      (Eq ((Int.toBytes 8 ra.toBitVec.toInt).At t.regs.rsp.toBitVec) ⋆
        (Owned 0 (t.regs.rsp.toBitVec - 0#64) ⋆ R)))) t.dmem := by
    have hC : Consts prog = Eq (([0, 0, 128, 63] : List UInt8).At ((Kraken.Layout.apply prog L.toLayout).addrOf 28).toBitVec) ⋆
        Eq (([0, 0, 192, 127] : List UInt8).At ((Kraken.Layout.apply prog L.toLayout).addrOf 28 + 4).toBitVec) := by
      have hb : dataBytes prog = [0, 0, 128, 63] ++ [0, 0, 192, 127] := by
        rw [prog, dataBytes_append, show dataBytes fminOneCode = [] from rfl,
          dataBytes_cons_byteArray, dataBytes_cons_label, dataBytes_cons_byteArray, dataBytes_nil]
        simp [ByteArray.toList, ByteArray.toList.loop, ByteArray.size, ByteArray.get!]
      have e1 : Consts prog = Eq (([0, 0, 128, 63] ++ [0, 0, 192, 127] : List UInt8).At
          ((Kraken.Layout.apply prog L.toLayout).addrOf 28).toBitVec) := by
        funext m
        unfold Consts
        rw [hb, show dataIdx prog = 28 from rfl]
        exact propext eq_comm
      rw [e1, Mem.At_append_sep _ _ _ (by decide)]
      simp [Int64.toBitVec_add]
    rw [hC, Std.ExtHashMap.sep_assoc] at hmem
    rw [hone, hnan]
    rw [Std.ExtHashMap.sep_comm_l (Reserve _ _) (Eq _), Std.ExtHashMap.sep_comm_l (RetCell _ _) (Eq _),
      Std.ExtHashMap.sep_comm_l (Reserve _ _) (Eq _), Std.ExtHashMap.sep_comm_l (RetCell _ _) (Eq _)]
      at hmem
    exact hmem
  have hc' := hc
  rw [Std.ExtHashMap.sep_comm_l] at hc'
  sym =>
  kstep
  case h_mem =>
    tactic =>
      simp only [BitVec.setWidth_eq, ofInt_int64]
      asm_exec_norm
      rw [rip_base]
      rw [Kraken.Labels.label!_of_label? (Kraken.label?_eq_some_addrOf (k := 27) rfl)] at hc
      exact hc
  case h_len => tactic => rfl
  kstep; tactic =>
  split <;> rename_i h1
  · sym =>
    kstep
    case h_mem =>
      tactic =>
        simp only [BitVec.setWidth_eq, ofInt_int64]
        asm_exec_norm
        rw [rip_base]
        rw [Kraken.Labels.label!_of_label? (Kraken.label?_eq_some_addrOf (k := 29) rfl)] at hc'
        exact hc'
    case h_len => tactic => rfl
    kstep; tactic =>
    refine Eventually.done _ ⟨?_, ⟨?_, hdf, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩, ?_⟩
    · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
    · simp (config := { zetaDelta := true })
    · exact Owned.intro hmem (Int.toBytes_length _ _)
    · simp (config := { zetaDelta := true }) only [SysVFn.Spec, entryArgs, xmmOf, HoldsIn,
        HoldsOut, SysVSSE.decode, SysVSSE.encode, SysVSSE.width, List.map] at h1 ⊢
      simp (disch := decide) only [AvxReg.base, get512_set512_self, get512_set512_ne, low_replaceLow, Nat.shiftRight_zero,
        BitVec.ofNat_toNat] at h1 ⊢
      simp (disch := decide) only [BitVec.setWidth_setWidth_of_le, BitVec.setWidth_eq,
        BitVec.unsigned, Bool.and_eq_true,
        BitVec.zero_eq, Bool.not_eq_eq_eq_not, Bool.not_true] at h1 ⊢
      generalize (t.zmms.get512 RegMm.mm0).setWidth 32 = a at h1 ⊢
      rintro _ rfl
      simp only [fminOne.prototype, F32.toBits_minimum, F32.toBits_ofBits, F32.canon, F32.isNaNBits]
      have hn1 : ¬ (2139095040#32 < UInt32.toBitVec 1065353216 &&& 2147483647#32) := by decide
      rw [show BitVec.ofInt 32 (Int.ofBytes [0, 0, 192, 127]) = 0x7fc00000#32 by decide]
      simp only [above_iff] at h1
      have hk : (2139095040#32 < 2143289344#32 &&& 2147483647#32) := by decide
      simp only [h1, hk, hn1, decide_true, decide_false, ite_true, Bool.true_or]
  · sym => kstep; tactic =>
    split <;> rename_i h2
    · sym =>
      kstep
      case h_mem =>
        tactic =>
          simp only [BitVec.setWidth_eq, ofInt_int64]
          asm_exec_norm
          rw [rip_base]
          rw [Kraken.Labels.label!_of_label? (Kraken.label?_eq_some_addrOf (k := 29) rfl)] at hc'
          exact hc'
      case h_len => tactic => rfl
      kstep; tactic =>
      refine Eventually.done _ ⟨?_, ⟨?_, hdf, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩, ?_⟩
      · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
      · simp (config := { zetaDelta := true })
      · exact Owned.intro hmem (Int.toBytes_length _ _)
      · simp (config := { zetaDelta := true }) only [SysVFn.Spec, entryArgs, xmmOf, HoldsIn,
          HoldsOut, SysVSSE.decode, SysVSSE.encode, SysVSSE.width, List.map] at h1 h2 ⊢
        simp (disch := decide) only [AvxReg.base, get512_set512_self, get512_set512_ne, low_replaceLow, Nat.shiftRight_zero,
          BitVec.ofNat_toNat] at h1 h2 ⊢
        simp (disch := decide) only [BitVec.setWidth_setWidth_of_le, BitVec.setWidth_eq,
          BitVec.unsigned, Bool.and_eq_true,
          BitVec.zero_eq, Bool.not_eq_eq_eq_not, Bool.not_true] at h1 h2 ⊢
        generalize (t.zmms.get512 RegMm.mm0).setWidth 32 = a at h1 h2 ⊢
        simp only [show BitVec.ofInt 32 (Int.ofBytes [0, 0, 128, 63]) = 0x3f800000#32 by decide] at h1 h2 ⊢
        rintro _ rfl
        simp only [fminOne.prototype, F32.toBits_minimum, F32.toBits_ofBits, F32.canon, F32.isNaNBits]
        simp only [above_iff] at h2
        exact absurd h2 (by decide)
    · sym => kstep; tactic =>
      refine Eventually.done _ ⟨?_, ⟨?_, hdf, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩, ?_⟩
      · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
      · simp (config := { zetaDelta := true })
      · exact Owned.intro hmem (Int.toBytes_length _ _)
      · simp (config := { zetaDelta := true }) only [SysVFn.Spec, entryArgs, xmmOf, HoldsIn,
          HoldsOut, SysVSSE.decode, SysVSSE.encode, SysVSSE.width, List.map] at h1 h2 ⊢
        simp (disch := decide) only [AvxReg.base, get512_set512_self, get512_set512_ne, low_replaceLow, Nat.shiftRight_zero,
          BitVec.ofNat_toNat] at h1 h2 ⊢
        simp (disch := decide) only [BitVec.setWidth_setWidth_of_le, BitVec.setWidth_eq,
          BitVec.unsigned, Bool.and_eq_true,
          BitVec.zero_eq, Bool.not_eq_eq_eq_not, Bool.not_true] at h1 h2 ⊢
        generalize (t.zmms.get512 RegMm.mm0).setWidth 32 = a at h1 h2 ⊢
        simp only [show BitVec.ofInt 32 (Int.ofBytes [0, 0, 128, 63]) = 0x3f800000#32 by decide] at h1 h2 ⊢
        rintro _ rfl
        simp only [fminOne.prototype, F32.toBits_minimum, F32.toBits_ofBits, F32.canon, F32.isNaNBits]
        have hn1 : ¬ (2139095040#32 < UInt32.toBitVec 1065353216 &&& 2147483647#32) := by decide
        simp only [above_iff] at h1 h2 ⊢
        simp only [h1, hn1, decide_false, Bool.false_eq_true, ite_false, Bool.or_false, F32.key,
          BitVec.xor_comm]
        rfl

#print axioms fminOne.spec

end FminOne

@[asm_extern FminOne.fminOne.spec] def fminOne := FminOne.fminOne.prototype

end AsmExternTests.Float
