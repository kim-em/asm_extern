/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExternal.ABI.FloatStep

/-!
# Stepping through stack accesses

The lemmas `asm_vcgen` uses at a load from or a store to `disp(%rsp)` (`docs/stack.md`). Memory is
one separation-logic hypothesis; the reservation `[rsp - d, rsp)` is split into owned pieces at
`slotAddr rsp o`, a piece is opened (`Owned.elim`) at its first access, and a store replaces the
bytes of its slot (`store_slot`). The stack arguments are one word per slot (`stackArgs_words`).
-/

open Kraken.X64 Kraken.X64.Stack
open Std.ExtHashMap

@[expose] public section

namespace AsmExternal.StackStep

/-- The address `r + o`. -/
def slotAddr (r : BitVec 64) (o : Int) : BitVec 64 := r + BitVec.ofInt 64 o

theorem slotAddr_add (r : BitVec 64) (o : Int) (n : Nat) :
    slotAddr r o + BitVec.ofNat 64 n = slotAddr r (o + n) := by
  simp only [slotAddr, BitVec.ofInt_add, BitVec.add_assoc, BitVec.ofInt_natCast]

/-- The reservation, as one owned piece at `slotAddr r o`, `o = -d`. -/
theorem reserve_eq (d : Nat) (r : BitVec 64) (o : Int) (h : o = -(d : Int)) :
    Reserve d r = Owned d (slotAddr r o) := by
  subst h
  have : r - BitVec.ofNat 64 d = slotAddr r (-(d : Int)) := by
    simp only [slotAddr, BitVec.ofInt_neg, BitVec.ofInt_natCast, BitVec.sub_eq_add_neg]
  rw [Reserve, this]

/-- The reservation, unfolded, as one owned piece at `slotAddr r o`, `o = -d`. -/
theorem reserve_eq' (d : Nat) (r : BitVec 64) (o : Int) (h : o = -(d : Int)) :
    Owned d (r - BitVec.ofNat 64 d) = Owned d (slotAddr r o) := by
  rw [← Reserve, reserve_eq d r o h]

/-- Split an owned piece in three, at offsets `a` and `a + n` from its start. -/
theorem owned_split3 (r : BitVec 64) (o : Int) (a n b m : Nat) (hm : m = a + n + b)
    (hlt : m < 2 ^ 64) (o₁ o₂ : Int) (h₁ : o₁ = o + a) (h₂ : o₂ = o + a + n) :
    Owned m (slotAddr r o) =
      Owned a (slotAddr r o) ⋆ (Owned n (slotAddr r o₁) ⋆ Owned b (slotAddr r o₂)) := by
  subst hm h₁ h₂
  rw [Owned.split (a + n) b _ (by omega), Owned.split a n _ (by omega), sep_assoc,
    slotAddr_add, slotAddr_add,
    show o + ((a + n : Nat) : Int) = o + a + n by omega]

/-- The words `ws`, from offset `o`, one `Eq` per word. -/
def Words (r : BitVec 64) : Int → List UInt64 → Mem 64 → Prop
  | _, [] => emp
  | o, w :: ws => Eq ((Int.toBytes 8 w.toBitVec.toInt).At (slotAddr r o)) ⋆ Words r (o + 8) ws

theorem eq_words (r : BitVec 64) : ∀ (ws : List UInt64) (o : Int),
    8 * ws.length ≤ 2 ^ 64 →
    Eq ((stackBytes ws).At (slotAddr r o)) = Words r o ws
  | [], o, _ => by rw [stackBytes_nil, eq_nil_At, Words]
  | w :: ws, o, h => by
    rw [stackBytes_cons, Mem.At_append_sep _ _ _ (by simp [Int.toBytes_length] at h ⊢; omega),
      Int.toBytes_length,
      slotAddr_add, eq_words r ws (o + ((8 : Nat) : Int)) (by simp at h; omega)]
    rfl

/-- The stack arguments, one `Eq` per word, from `slotAddr r 8`. -/
theorem stackArgs_words (ws : List UInt64) (r : BitVec 64) (h : ws.length ≤ maxStackArgs) :
    StackArgs ws r = Words r 8 ws := by
  have : r + 8 = slotAddr r 8 := rfl
  rw [StackArgs, this, eq_words r ws 8 (by unfold maxStackArgs at h; omega)]

/-- A framed slot at an address written as another term. -/
theorem sep_addr_congr {m : Mem 64} {bs : List UInt8} {a a' : BitVec 64} {R : Mem 64 → Prop}
    (ha : a = a') (h : m =⋆ Eq (bs.At a') ⋆ R) : m =⋆ Eq (bs.At a) ⋆ R :=
  ha ▸ h

/-- A store to a framed slot replaces its bytes. -/
theorem store_slot {m : Mem 64} {bs : List UInt8} {a a' : BitVec 64} {R : Mem 64 → Prop} {n : Nat}
    (h : m =⋆ Eq (bs.At a) ⋆ R) (hl : bs.length = n) (ha : a' = a) (v : Int) :
    (Eq ((Int.toBytes n v).At a) ⋆ R) (Mem.storeInt m a' n v) :=
  ha ▸ Mem.storeInt_sep a n bs R m ⟨h, hl⟩ v

/-- `movss`/`movsd` from an xmm register to memory, as the store it performs. -/
theorem movScalar_store {_ : Kraken.Labels} (s : MachineData) (n : Width) (a : AddrExpr)
    (r : AvxReg .W128) (p : Std.Rco Int64) (next : MachineData → Effects) :
    @MachineData.movScalar _ ⟨.W64⟩ s n (.mem a) (.avx r) p next =
      @MachineData.set n _ ⟨.W64⟩ s (.mem a) ((s.zmms.get r).take n.bits) p next := rfl

end AsmExternal.StackStep
