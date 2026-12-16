/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExtern.Spec
public import AsmExtern.Access.Shape
public import Kraken.X64.Sep
public import Kraken.Tactics

/-!
# Stepping through routines

The lemmas a proof uses where `kstep` (Kraken's symbolic execution) leaves an SSE instruction:

* `movScalar_rip_load`: `movss L(%rip), %xmm` reads the four bytes at `L` from a separation-logic
  premise. It is applied with `rw` where `kstep` stops (`MachineData.movScalar` is deliberately
  not unfolded by `kstep`, so that the load stays in this form).
* `load_consts`: a load at any address `addr` whose offset from the start of the constants leaves
  room for the access reads the constants at that offset. Its one side condition,
  `(addr - base).toNat + n ≤ length`, is the bounds obligation of an indexed load:
  arithmetic on the registers that form the address.
* `loadAvx_consts`: the same for the 16-byte load of `movaps` and `movapd`, which checks the
  alignment of its address; its second side condition is that the offset is a multiple of 16.
* `consts_eq`: the routine's constants as one `List.At`, for a separation-logic premise.
* `get512_set512_self`, `get512_set512_ne`, `low_replaceLow`: the low 32 bits of an xmm
  register after a scalar write.
-/

open Kraken (Labels label! require_access)
open Kraken.X64 Kraken.X64.Stack

@[expose] public section

namespace AsmExtern.FloatStep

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
  simp [show i < 128 by lia, show i < 512 by lia]
  rw [BitVec.getElem_append]
  simp [show i < 128 by lia]

theorem low_replaceLow64 (old : BitVec 512) (new : BitVec 128) :
    ((old.replaceLow new).setWidth 128).setWidth 64 = new.setWidth 64 := by
  simp only [BitVec.replaceLow]
  ext i hi
  simp [show i < 128 by lia, show i < 512 by lia]
  rw [BitVec.getElem_append]
  simp [show i < 128 by lia]

/-- The low `k` bits of `old.replaceLow new`, for `k` at most the width of `new`. -/
theorem setWidth_replaceLow_le {w n k : Nat} (old : BitVec w) (new : BitVec n) (h₁ : k ≤ n)
    (h₂ : n ≤ w) : (old.replaceLow new).setWidth k = new.setWidth k := by
  simp only [BitVec.replaceLow]
  ext i hi
  simp [show i < n by lia, show i < w by lia]
  rw [BitVec.getLsbD_append]
  simp [show i < n by lia]

/-- `ByteArray.toList` (well-founded recursion) as the list of the underlying array, which the
kernel evaluates. -/
theorem byteArray_toList_loop (b : ByteArray) (i : Nat) (r : List UInt8) :
    ByteArray.toList.loop b i r = r.reverse ++ b.data.toList.drop i := by
  induction h : b.size - i generalizing i r with
  | zero =>
    rw [ByteArray.toList.loop]
    have : ¬ i < b.size := by lia
    rw [ite_eq_right_iff.mpr (fun h => absurd h this), List.drop_eq_nil_of_le (by simp only [Array.length_toList]; exact Nat.le_of_not_lt this), List.append_nil]
  | succ n ih =>
    rw [ByteArray.toList.loop]
    have hi : i < b.size := by lia
    simp only [hi, ite_true]
    rw [ih (i + 1) _ (by lia), List.reverse_cons, List.append_assoc, List.singleton_append]
    congr 1
    have hi' : i < b.data.toList.length := by simp only [Array.length_toList]; exact hi
    rw [← List.getElem_cons_drop hi']
    congr 1
    obtain ⟨d⟩ := b
    simp only [ByteArray.size] at hi
    simp [ByteArray.get!, getElem!_pos, hi]

theorem byteArray_toList_eq (b : ByteArray) : b.toList = b.data.toList := by
  rw [ByteArray.toList, byteArray_toList_loop]; simp

/-- The data bytes, in a form that `decide` and `rfl` evaluate (this is `dataBytes`'s definition). -/
theorem dataBytes_eq_data (p : Program) :
    dataBytes p = p.flatMap fun
      | .byteArray a => a.data.toList
      | _ => [] := rfl

/-- `dataBytes` with `ByteArray.toList`, the form of its definition before it was restated
with `a.data.toList`: the same bytes. -/
theorem dataBytes_eq_toList (p : Program) :
    dataBytes p = p.flatMap fun
      | .byteArray a => a.toList
      | _ => [] := by
  unfold dataBytes
  congr 1
  funext d
  cases d <;> simp [byteArray_toList_eq]

theorem dataBytes_append (p q : Program) : dataBytes (p ++ q) = dataBytes p ++ dataBytes q := by
  simp [dataBytes]

theorem dataBytes_cons_byteArray (a : ByteArray) (p : Program) :
    dataBytes (.byteArray a :: p) = a.toList ++ dataBytes p := by
  simp [dataBytes, byteArray_toList_eq]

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

/-- `Consts p` is the data bytes at the address of the first data directive. -/
theorem consts_eq (p : Program) [Kraken.WellFormedLayout p] :
    Consts p = Eq ((dataBytes p).At (p.toExecutable.addrOf (dataIdx p)).toBitVec) := by
  funext m
  exact propext eq_comm

/-- **A load from the constants at a computed address.** If memory holds the bytes `bs` at
`base`, a `w`-byte load at `addr` with `(addr - base).toNat + w.bytes ≤ bs.length` (the bounds
obligation) issues one read of `w` bytes at `addr` and continues with the bytes of `bs` at that
offset. -/
theorem load_consts (s : MachineData) (addr base : BitVec 64) (w : Width)
    (ret : w.type → MachineData → Effects) (bs : List UInt8) (R : DataMem → Prop)
    (m : DataMem) (h_mem : m =⋆ Eq (bs.At base) ⋆ R) (hm : s.dmem = m)
    (h_len : bs.length ≤ 2 ^ 64) (h_in : (addr - base).toNat + w.bytes ≤ bs.length) :
    MachineData.load s addr w ret =
      require_access require_read_access addr (UInt64.ofNat w.bytes) (fun _ =>
        ret (.ofInt w.bits (Int.ofBytes ((bs.drop (addr - base).toNat).take w.bytes))) s) := by
  subst hm
  obtain ⟨R', hR'⟩ := Profile.hasConsts_sub ⟨R, h_mem⟩ h_len _ _ h_in
  have ha : base + BitVec.ofNat 64 (addr - base).toNat = addr := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  rw [ha] at hR'
  exact load_sep s addr w ret _ R' hR' (by simp only [List.length_take, List.length_drop]; lia)

/-- An address at an offset that is a multiple of 16 from a 16-byte aligned base is 16-byte
aligned (16 divides `2^64`, so the sum modulo `2^64` keeps it). -/
theorem toNat_mod16_of_offset {addr base : BitVec 64} (h_base : base.toNat % 16 = 0)
    (h_off : (addr - base).toNat % 16 = 0) : addr.toNat % 16 = 0 := by
  have ha : addr = base + (addr - base) := by
    rw [BitVec.add_comm, BitVec.sub_add_cancel]
  rw [ha, BitVec.toNat_add]
  have h64 : (2 : Nat) ^ 64 = 16 * 2 ^ 60 := by decide
  rw [h64, Nat.mod_mul_right_mod]
  lia

/-- **An aligned 16-byte load from the constants** (`movaps`, `movapd` from memory). If memory
holds the bytes `bs` at a 16-byte aligned `base`, a load at `addr` whose offset from `base` is a
multiple of 16 (the alignment obligation) and leaves room for 16 bytes (the bounds obligation)
does not fault: it issues one read of 16 bytes at `addr` and continues with the bytes of `bs` at
that offset. -/
theorem loadAvx_consts (s : MachineData) (addr base : BitVec 64)
    (ret : AvxWidth.W128.type → MachineData → Effects) (bs : List UInt8) (R : DataMem → Prop)
    (m : DataMem) (h_mem : m =⋆ Eq (bs.At base) ⋆ R) (hm : s.dmem = m)
    (h_len : bs.length ≤ 2 ^ 64) (h_base : base.toNat % 16 = 0)
    (h_in : (addr - base).toNat + 16 ≤ bs.length) (h_off : (addr - base).toNat % 16 = 0) :
    s.loadAvx addr .W128 ret true =
      require_access require_read_access addr (UInt64.ofNat 16) (fun _ =>
        ret (.ofInt _ (Int.ofBytes ((bs.drop (addr - base).toNat).take 16))) s) := by
  subst hm
  obtain ⟨R', hR'⟩ := Profile.hasConsts_sub ⟨R, h_mem⟩ h_len _ _ h_in
  have ha : base + BitVec.ofNat 64 (addr - base).toNat = addr := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  rw [ha] at hR'
  have hal : isAligned 16 addr = true := by
    simp only [isAligned, beq_iff_eq]; exact toNat_mod16_of_offset h_base h_off
  simp only [MachineData.loadAvx, AvxWidth.bytes, hal, Bool.not_true, Bool.and_false,
    Bool.false_eq_true, ↓reduceIte]
  rw [Mem.loadInt_sep _ _ 16 R' _ hR' (by simp only [List.length_take, List.length_drop]; lia)
    (by decide)]

theorem consts_slice_ex {bs : List UInt8} {base : BitVec 64} {R : DataMem → Prop} {m : DataMem}
    (h_mem : m =⋆ Eq (bs.At base) ⋆ R) (h_len : bs.length ≤ 2 ^ 64) {addr : BitVec 64} {n : Nat}
    (h_in : (addr - base).toNat + n ≤ bs.length) :
    ∃ R' : DataMem → Prop, m =⋆ Eq (((bs.drop (addr - base).toNat).take n).At addr) ⋆ R' := by
  obtain ⟨R', hR'⟩ := Profile.hasConsts_sub ⟨R, h_mem⟩ h_len _ _ h_in
  have ha : base + BitVec.ofNat 64 (addr - base).toNat = addr := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  rw [ha] at hR'
  exact ⟨R', hR'⟩

/-- The bytes at a computed address inside the constants, framed: the premise `kstep`'s load
lemma asks for at an integer load from the constants. -/
theorem consts_slice {bs : List UInt8} {base : BitVec 64} {R : DataMem → Prop} {m : DataMem}
    (h_mem : m =⋆ Eq (bs.At base) ⋆ R) (h_len : bs.length ≤ 2 ^ 64) {addr : BitVec 64} {n : Nat}
    (h_in : (addr - base).toNat + n ≤ bs.length) :
    m =⋆ Eq (((bs.drop (addr - base).toNat).take n).At addr) ⋆
      Classical.choose (consts_slice_ex h_mem h_len h_in) :=
  Classical.choose_spec (consts_slice_ex h_mem h_len h_in)

theorem slice_length {bs : List UInt8} {o n : Nat} (h : o + n ≤ bs.length) :
    ((bs.drop o).take n).length = n := by
  simp only [List.length_take, List.length_drop]; lia

/-- `movss`/`movsd` from memory, as the load it performs. -/
theorem movScalar_mem {_ : Labels} (s : MachineData) (n : Width) (d : AvxReg .W128)
    (a : AddrExpr) (p : Std.Rco Int64) (next : MachineData → Effects) :
    @MachineData.movScalar _ ⟨.W64⟩ s n (.avx d) (.mem a) p next =
      s.load (((@AddrExpr.interp _ ⟨.W64⟩ a s.regs p)).zeroExtend 64) n
        (fun v s => next (s.setAvxLegacyReg d (v.zeroExtend _))) := rfl

/-- The address `disp(%base,%index,scale)` at 64-bit addressing. -/
theorem addr_base_index {_ : Labels} (regs : Reg64s) (b i : Reg64) (sc : Width) (d : Int64)
    (p : Std.Rco Int64) :
    ((@AddrExpr.interp _ ⟨.W64⟩ ⟨some (.reg b), some ⟨i, sc⟩, .int64 d⟩ regs p).zeroExtend 64 :
      BitVec 64) = regs.get64 b + regs.get64 i * BitVec.ofNat 64 sc.bytes + d.toBitVec := by
  simp only [AddrExpr.interp, ConstExpr.interp!, BitVec.toAddressSize, BitVec.signed, Width.bits,
    BitVec.setWidth_eq]
  rw [BitVec.ofInt_add, BitVec.ofInt_add, BitVec.ofInt_mul, BitVec.ofInt_toInt,
    BitVec.ofInt_toInt, ← Int64.toInt_toBitVec, BitVec.ofInt_toInt]
  simp [BitVec.take]

/-- The address `disp(%base)` at 64-bit addressing. -/
theorem addr_base {_ : Labels} (regs : Reg64s) (b : Reg64) (d : Int64) (p : Std.Rco Int64) :
    ((@AddrExpr.interp _ ⟨.W64⟩ ⟨some (.reg b), none, .int64 d⟩ regs p).zeroExtend 64 :
      BitVec 64) = regs.get64 b + d.toBitVec := by
  simp only [AddrExpr.interp, ConstExpr.interp!, BitVec.toAddressSize, BitVec.signed, Width.bits,
    BitVec.setWidth_eq]
  rw [BitVec.ofInt_add, BitVec.ofInt_add, BitVec.ofInt_toInt, ← Int64.toInt_toBitVec,
    BitVec.ofInt_toInt]
  simp [BitVec.take]

/-- The value `lea L(%rip), %reg` writes, as Kraken's `kstep` leaves it: the address of `L`. -/
theorem lea_rip (a l : Int64) :
    BitVec.setWidth 64 (BitVec.ofInt 64 a.toInt + BitVec.ofInt 64 0 + BitVec.ofInt 64 (l - a).toInt) =
      l.toBitVec := by
  simp only [← Int64.toInt_toBitVec, BitVec.ofInt_toInt, Int64.toBitVec_sub, BitVec.setWidth_eq]
  simp only [BitVec.ofInt_ofNat, BitVec.add_zero]
  rw [BitVec.add_comm, BitVec.sub_add_cancel]

/-- Address arithmetic as `kstep` leaves it at an integer load, in `BitVec`. -/
theorem ofInt_int64 (a : Int64) : BitVec.ofInt 64 a.toInt = a.toBitVec := by
  rw [← Int64.toInt_toBitVec, BitVec.ofInt_toInt]

theorem rip_base (a l : Int64) : a.toBitVec + (l - a).toBitVec = l.toBitVec := by
  rw [Int64.toBitVec_sub, BitVec.add_comm, BitVec.sub_add_cancel]

theorem ofInt_toInt_mul (x : BitVec 64) (k : Nat) :
    BitVec.ofInt 64 (x.toInt * (k : Int)) = x * BitVec.ofNat 64 k := by
  rw [BitVec.ofInt_mul, BitVec.ofInt_toInt, BitVec.ofInt_natCast]

/-- The offset of a computed address from the start of the constants. -/
theorem add_sub_base (a b c : BitVec 64) : a + b + c - a = b + c := by
  rw [BitVec.add_assoc, BitVec.add_comm, BitVec.add_sub_cancel]

theorem add_sub_base' (a b : BitVec 64) : a + b - a = b := by
  rw [BitVec.add_comm, BitVec.add_sub_cancel]

/-- In an admitted program the constants start right after the last instruction: at the index
`(Profile.code p).length`, which is also the index of a tail label placed there, so the
address `kstep` gives that label is the base of the constants. -/
theorem consts_at_code {p : Program} [Kraken.WellFormedLayout p] {entry : Kraken.Label}
    {S K : Nat} (h : Profile.admits p entry S K = true) :
    Consts p = Eq ((dataBytes p).At
      (p.toExecutable.addrOf (Profile.code p).length).toBitVec) := by
  rw [consts_eq, Profile.addrOf_dataIdx (Profile.shape_of_admits h)]

/-- In an admitted program whose constants need 16-byte alignment, the alignment of the layout,
at the address where `consts_at_code` puts the constants. -/
theorem aligned_at_code {p : Program} [Kraken.WellFormedLayout p] {entry : Kraken.Label}
    {S K : Nat} (h : Profile.admits p entry S K = true) (hc : constAlign p = 16)
    (hal : ConstsAligned p) :
    (p.toExecutable.addrOf (Profile.code p).length).toBitVec.toNat % 16 = 0 := by
  unfold ConstsAligned at hal
  rwa [hc, Profile.addrOf_dataIdx (Profile.shape_of_admits h)] at hal

/-- The constants as the first conjunct of the call's memory, for `load_consts`. -/
theorem consts_frame {p : Program} [Kraken.WellFormedLayout p] {entry : Kraken.Label}
    {S K : Nat} (h : Profile.admits p entry S K = true) {d : Nat} {R : DataMem → Prop} {ra : Int64}
    {t : MachineData}
    (hm : (RetCell ra t.regs.rsp.toBitVec ⋆ (Reserve d t.regs.rsp.toBitVec ⋆ (Consts p ⋆ R)))
      t.dmem) :
    (Eq ((dataBytes p).At (p.toExecutable.addrOf (Profile.code p).length).toBitVec) ⋆
      (RetCell ra t.regs.rsp.toBitVec ⋆ (Reserve d t.regs.rsp.toBitVec ⋆ R))) t.dmem := by
  rw [consts_at_code h] at hm
  rw [Std.ExtHashMap.sep_comm_l (Reserve _ _) (Eq _), Std.ExtHashMap.sep_comm_l (RetCell _ _) (Eq _)]
    at hm
  exact hm

/-- A masked value is at most the mask: the fact `lia` needs for a masked table index. -/
theorem toNat_and_le_right {n : Nat} (x y : BitVec n) : (x &&& y).toNat ≤ y.toNat := by
  rw [BitVec.toNat_and]; exact Nat.and_le_right

/-- A 32-bit index scaled by at most 8, as a natural number: no wrap-around. -/
theorem toNat_setWidth_mul (x : BitVec 32) (k : Nat) (hk : k ≤ 8) :
    (BitVec.setWidth 64 x * BitVec.ofNat 64 k).toNat = x.toNat * k := by
  have := x.isLt
  rw [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by lia : x.toNat < 2 ^ 64), Nat.mod_eq_of_lt (by lia : k < 2 ^ 64)]
  exact Nat.mod_eq_of_lt (by
    have : x.toNat * k ≤ x.toNat * 8 := Nat.mul_le_mul_left _ hk
    lia)

/-- The number of data bytes, in a form that `decide` evaluates (`ByteArray.toList` is defined by
well-founded recursion, which `decide` does not unfold). -/
theorem dataSize_eq_data (p : Program) :
    Profile.dataSize p = (p.flatMap fun
      | .byteArray a => a.data.toList
      | _ => []).length := by
  rw [Profile.dataSize, dataBytes_eq_data]

/-- In an admitted program, the `n` bytes at the `j`-th directive of the tail (a label, say) are
the bytes of the constants at its data offset, framed: the premise `h_mem` of a load of the
constants. -/
theorem tail_slice {p : Program} [Kraken.WellFormedLayout p] {entry : Kraken.Label} {S K : Nat}
    (h : Profile.admits p entry S K = true) {R : DataMem → Prop} {m : DataMem}
    (hm : (Consts p ⋆ R) m) (j n : Nat) (hj : j ≤ (Profile.tail p).length)
    (hn : (((Profile.tail p).take j).map unitSize).sum + n ≤ (dataBytes p).length) :
    ∃ R', m =⋆ Eq ((((dataBytes p).drop (((Profile.tail p).take j).map unitSize).sum).take
      n).At (p.toExecutable.addrOf ((Profile.code p).length + j)).toBitVec) ⋆ R' := by
  rw [consts_at_code h] at hm
  have hlt : (dataBytes p).length < 2 ^ 64 := by
    rw [Profile.dataBytes_eq (Profile.shape_of_admits h)]
    exact Profile.dataSize_tail_lt
  have hlen : (dataBytes p).length ≤ 2 ^ 64 := Nat.le_of_lt hlt
  have ho : (((Profile.tail p).take j).map unitSize).sum < 2 ^ 64 := by lia
  rw [Profile.addrOf_tail j hj]
  have e : ((p.toExecutable.addrOf (Profile.code p).length +
      Int64.ofNat (((Profile.tail p).take j).map unitSize).sum).toBitVec -
      (p.toExecutable.addrOf (Profile.code p).length).toBitVec).toNat =
      (((Profile.tail p).take j).map unitSize).sum := by
    rw [Int64.toBitVec_add, add_sub_base', Int64.toBitVec_ofNat', BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt ho]
  obtain ⟨R', hR'⟩ := consts_slice_ex
    (base := (p.toExecutable.addrOf (Profile.code p).length).toBitVec)
    (R := R) (m := m) hm hlen (addr := (p.toExecutable.addrOf (Profile.code p).length +
      Int64.ofNat (((Profile.tail p).take j).map unitSize).sum).toBitVec) (n := n)
    (by rw [e]; exact hn)
  rw [e] at hR'
  exact ⟨R', hR'⟩

end AsmExtern.FloatStep
