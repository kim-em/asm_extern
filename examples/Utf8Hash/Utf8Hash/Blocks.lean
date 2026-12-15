/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import AsmExtern
open Kraken.X64 AsmExtern

def utf8Prog : Program := ⸨prog|
utf8hash:
  movq 8(%rdi), %rcx
  xorl %edx, %edx
  movabsq $0xcbf29ce484222325, %rax
  movabsq $0x100000001b3, %r8
.Lloop:
  leaq 16(%rdx), %r9
  cmpq %rcx, %r9
  ja .Lone
  movb 24(%rdi,%rdx), %sil
  movzbl %sil, %esi
  movb 25(%rdi,%rdx), %r10b
  movzbl %r10b, %r10d
  orl %r10d, %esi
  movb 26(%rdi,%rdx), %r10b
  movzbl %r10b, %r10d
  orl %r10d, %esi
  movb 27(%rdi,%rdx), %r10b
  movzbl %r10b, %r10d
  orl %r10d, %esi
  movb 28(%rdi,%rdx), %r10b
  movzbl %r10b, %r10d
  orl %r10d, %esi
  movb 29(%rdi,%rdx), %r10b
  movzbl %r10b, %r10d
  orl %r10d, %esi
  movb 30(%rdi,%rdx), %r10b
  movzbl %r10b, %r10d
  orl %r10d, %esi
  movb 31(%rdi,%rdx), %r10b
  movzbl %r10b, %r10d
  orl %r10d, %esi
  movb 32(%rdi,%rdx), %r10b
  movzbl %r10b, %r10d
  orl %r10d, %esi
  movb 33(%rdi,%rdx), %r10b
  movzbl %r10b, %r10d
  orl %r10d, %esi
  movb 34(%rdi,%rdx), %r10b
  movzbl %r10b, %r10d
  orl %r10d, %esi
  movb 35(%rdi,%rdx), %r10b
  movzbl %r10b, %r10d
  orl %r10d, %esi
  movb 36(%rdi,%rdx), %r10b
  movzbl %r10b, %r10d
  orl %r10d, %esi
  movb 37(%rdi,%rdx), %r10b
  movzbl %r10b, %r10d
  orl %r10d, %esi
  movb 38(%rdi,%rdx), %r10b
  movzbl %r10b, %r10d
  orl %r10d, %esi
  movb 39(%rdi,%rdx), %r10b
  movzbl %r10b, %r10d
  orl %r10d, %esi
  testl $0x80, %esi
  jne .Lone
.Lhash:
  movb 24(%rdi,%rdx), %sil
  movzbl %sil, %esi
  xorq %rsi, %rax
  imulq %r8, %rax
  movb 25(%rdi,%rdx), %sil
  movzbl %sil, %esi
  xorq %rsi, %rax
  imulq %r8, %rax
  movb 26(%rdi,%rdx), %sil
  movzbl %sil, %esi
  xorq %rsi, %rax
  imulq %r8, %rax
  movb 27(%rdi,%rdx), %sil
  movzbl %sil, %esi
  xorq %rsi, %rax
  imulq %r8, %rax
  movb 28(%rdi,%rdx), %sil
  movzbl %sil, %esi
  xorq %rsi, %rax
  imulq %r8, %rax
  movb 29(%rdi,%rdx), %sil
  movzbl %sil, %esi
  xorq %rsi, %rax
  imulq %r8, %rax
  movb 30(%rdi,%rdx), %sil
  movzbl %sil, %esi
  xorq %rsi, %rax
  imulq %r8, %rax
  movb 31(%rdi,%rdx), %sil
  movzbl %sil, %esi
  xorq %rsi, %rax
  imulq %r8, %rax
.Lhash8:
  movb 32(%rdi,%rdx), %sil
  movzbl %sil, %esi
  xorq %rsi, %rax
  imulq %r8, %rax
  movb 33(%rdi,%rdx), %sil
  movzbl %sil, %esi
  xorq %rsi, %rax
  imulq %r8, %rax
  movb 34(%rdi,%rdx), %sil
  movzbl %sil, %esi
  xorq %rsi, %rax
  imulq %r8, %rax
  movb 35(%rdi,%rdx), %sil
  movzbl %sil, %esi
  xorq %rsi, %rax
  imulq %r8, %rax
  movb 36(%rdi,%rdx), %sil
  movzbl %sil, %esi
  xorq %rsi, %rax
  imulq %r8, %rax
  movb 37(%rdi,%rdx), %sil
  movzbl %sil, %esi
  xorq %rsi, %rax
  imulq %r8, %rax
  movb 38(%rdi,%rdx), %sil
  movzbl %sil, %esi
  xorq %rsi, %rax
  imulq %r8, %rax
  movb 39(%rdi,%rdx), %sil
  movzbl %sil, %esi
  xorq %rsi, %rax
  imulq %r8, %rax
  addq $16, %rdx
  jmp .Lloop
.Lone:
  cmpq %rcx, %rdx
  jae .Ldone
  movb 24(%rdi,%rdx), %sil
  movzbl %sil, %esi
  cmpl $0x80, %esi
  jae .Lmulti
  incq %rdx
  jmp .Lmix
.Lmulti:
  cmpl $0xE0, %esi
  jae .Lthree
  cmpl $0xC2, %esi
  jb .Lbad
  leaq 1(%rdx), %r9
  cmpq %rcx, %r9
  jae .Lbad
  movb 25(%rdi,%rdx), %r10b
  movzbl %r10b, %r10d
  movl %r10d, %r11d
  andl $0xC0, %r11d
  cmpl $0x80, %r11d
  jne .Lbad
  andl $0x1F, %esi
  shll $6, %esi
  andl $0x3F, %r10d
  orl %r10d, %esi
  addq $2, %rdx
  jmp .Lmix
.Lthree:
  cmpl $0xF0, %esi
  jae .Lfour
  leaq 2(%rdx), %r9
  cmpq %rcx, %r9
  jae .Lbad
  movb 25(%rdi,%rdx), %r10b
  movzbl %r10b, %r10d
  movl %r10d, %r11d
  andl $0xC0, %r11d
  cmpl $0x80, %r11d
  jne .Lbad
  movb 26(%rdi,%rdx), %r9b
  movzbl %r9b, %r9d
  movl %r9d, %r11d
  andl $0xC0, %r11d
  cmpl $0x80, %r11d
  jne .Lbad
  andl $0x0F, %esi
  shll $12, %esi
  andl $0x3F, %r10d
  shll $6, %r10d
  orl %r10d, %esi
  andl $0x3F, %r9d
  orl %r9d, %esi
  cmpl $0x800, %esi
  jb .Lbad
  movl %esi, %r11d
  andl $0xF800, %r11d
  cmpl $0xD800, %r11d
  je .Lbad
  addq $3, %rdx
  jmp .Lmix
.Lfour:
  cmpl $0xF8, %esi
  jae .Lbad
  leaq 3(%rdx), %r9
  cmpq %rcx, %r9
  jae .Lbad
  movb 25(%rdi,%rdx), %r10b
  movzbl %r10b, %r10d
  movl %r10d, %r11d
  andl $0xC0, %r11d
  cmpl $0x80, %r11d
  jne .Lbad
  movb 26(%rdi,%rdx), %r9b
  movzbl %r9b, %r9d
  movl %r9d, %r11d
  andl $0xC0, %r11d
  cmpl $0x80, %r11d
  jne .Lbad
  andl $0x07, %esi
  shll $18, %esi
  andl $0x3F, %r10d
  shll $12, %r10d
  orl %r10d, %esi
  andl $0x3F, %r9d
  shll $6, %r9d
  orl %r9d, %esi
  movb 27(%rdi,%rdx), %r10b
  movzbl %r10b, %r10d
  movl %r10d, %r11d
  andl $0xC0, %r11d
  cmpl $0x80, %r11d
  jne .Lbad
  andl $0x3F, %r10d
  orl %r10d, %esi
  cmpl $0x10000, %esi
  jb .Lbad
  cmpl $0x110000, %esi
  jae .Lbad
  addq $4, %rdx
  jmp .Lmix
.Lmix:
  xorq %rsi, %rax
  imulq %r8, %rax
  jmp .Lloop
.Lbad:
  xorl %eax, %eax
.Ldone:
  ret⸩

namespace Utf8

/-- The byte at `i`, `0` past the end. -/
def byte (bs : List UInt8) (i : Nat) : UInt32 := (bs[i]?.getD 0).toUInt32

/-- One step of 64-bit FNV-1a, over a code point. -/
def mix (h : UInt64) (c : UInt32) : UInt64 := (h ^^^ c.toUInt64) * 0x100000001b3

/-- A continuation byte: `10xxxxxx`. -/
def isCont (b : UInt32) : Bool := b &&& 0xC0 == 0x80

/-! One function per block of the routine. -/

/-- The bytes `i` to `i + 15`, or-ed together. -/
def or16 (bs : List UInt8) (i : Nat) : UInt32 :=
    byte bs i |||
    byte bs (i + 1) |||
    byte bs (i + 2) |||
    byte bs (i + 3) |||
    byte bs (i + 4) |||
    byte bs (i + 5) |||
    byte bs (i + 6) |||
    byte bs (i + 7) |||
    byte bs (i + 8) |||
    byte bs (i + 9) |||
    byte bs (i + 10) |||
    byte bs (i + 11) |||
    byte bs (i + 12) |||
    byte bs (i + 13) |||
    byte bs (i + 14) |||
    byte bs (i + 15)

/-- The fast path applies: sixteen bytes left, all below `0x80`. -/
def fast (bs : List UInt8) (i : Nat) : Bool :=
  decide (i + 16 ≤ bs.length) && (or16 bs i &&& 0x80 == 0)

/-- One step of FNV-1a with the multiplier `p`. -/
def mixp (p h : UInt64) (c : UInt32) : UInt64 := (h ^^^ c.toUInt64) * p

/-- Eight steps, over the bytes `i` to `i + 7`. -/
def hash8 (bs : List UInt8) (i : Nat) (p h : UInt64) : UInt64 :=
  mixp p (mixp p (mixp p (mixp p (mixp p (mixp p (mixp p (mixp p h (byte bs i))
    (byte bs (i + 1))) (byte bs (i + 2))) (byte bs (i + 3))) (byte bs (i + 4))) (byte bs (i + 5)))
    (byte bs (i + 6))) (byte bs (i + 7))

theorem get_add (bs : List UInt8) (x : UInt64) (k : Nat) (h : x.toNat + k < 2 ^ 64) :
    bs[(x.toBitVec + BitVec.ofNat 64 k).toNat]? = bs[x.toNat + k]? := by
  congr 1; simp [BitVec.toNat_add]; omega


/-- The or of the sixteen bytes, as the routine computes it. -/
theorem or16_eq (bs : List UInt8) (x : UInt64) (h : x.toNat + 16 < 2 ^ 64) :
    (BitVec.setWidth 32 (bs[x.toNat]?.getD 0).toBitVec |||
      BitVec.setWidth 32 (bs[(x.toBitVec + 1#64).toNat]?.getD 0).toBitVec |||
      BitVec.setWidth 32 (bs[(x.toBitVec + 2#64).toNat]?.getD 0).toBitVec |||
      BitVec.setWidth 32 (bs[(x.toBitVec + 3#64).toNat]?.getD 0).toBitVec |||
      BitVec.setWidth 32 (bs[(x.toBitVec + 4#64).toNat]?.getD 0).toBitVec |||
      BitVec.setWidth 32 (bs[(x.toBitVec + 5#64).toNat]?.getD 0).toBitVec |||
      BitVec.setWidth 32 (bs[(x.toBitVec + 6#64).toNat]?.getD 0).toBitVec |||
      BitVec.setWidth 32 (bs[(x.toBitVec + 7#64).toNat]?.getD 0).toBitVec |||
      BitVec.setWidth 32 (bs[(x.toBitVec + 8#64).toNat]?.getD 0).toBitVec |||
      BitVec.setWidth 32 (bs[(x.toBitVec + 9#64).toNat]?.getD 0).toBitVec |||
      BitVec.setWidth 32 (bs[(x.toBitVec + 10#64).toNat]?.getD 0).toBitVec |||
      BitVec.setWidth 32 (bs[(x.toBitVec + 11#64).toNat]?.getD 0).toBitVec |||
      BitVec.setWidth 32 (bs[(x.toBitVec + 12#64).toNat]?.getD 0).toBitVec |||
      BitVec.setWidth 32 (bs[(x.toBitVec + 13#64).toNat]?.getD 0).toBitVec |||
      BitVec.setWidth 32 (bs[(x.toBitVec + 14#64).toNat]?.getD 0).toBitVec |||
      BitVec.setWidth 32 (bs[(x.toBitVec + 15#64).toNat]?.getD 0).toBitVec) = (or16 bs x.toNat).toBitVec := by
  unfold or16 byte
  have hx := x.toNat_lt
  simp (disch := omega) only [UInt32.toBitVec_or, BitVec.toNat_add, BitVec.toNat_ofNat,
    UInt64.toNat_toBitVec, Nat.mod_eq_of_lt]
  rfl

theorem add_toNat (x : UInt64) (k : Nat) (h : x.toNat + k < 2 ^ 64) :
    (x.toBitVec + BitVec.ofNat 64 k).toNat = x.toNat + k := by
  simp [BitVec.toNat_add]; omega

theorem cont_false (b : UInt32) :
    (¬ (b.toBitVec &&& 192#32) - 128#32 = 0#32) ↔ isCont b = false := by
  simp [isCont, ← UInt32.toBitVec_inj, BitVec.sub_eq_iff_eq_add]

theorem cont_true (b : UInt32) :
    ((b.toBitVec &&& 192#32) - 128#32 = 0#32) ↔ isCont b = true := by
  simp [isCont, ← UInt32.toBitVec_inj, BitVec.sub_eq_iff_eq_add]

theorem lt_lit (b : UInt32) (n : Nat) : b.toBitVec < BitVec.ofNat 32 n ↔ b < UInt32.ofNat n := by
  simp [UInt32.lt_iff_toBitVec_lt]; rfl

theorem setWidth_toUInt64 (c : UInt32) : BitVec.setWidth 32 c.toUInt64.toBitVec = c.toBitVec := by
  simp

theorem two_bv (b0 b1 : UInt32) :
    (((b0 &&& 0x1F) <<< 6) ||| (b1 &&& 0x3F)).toBitVec =
      (b0.toBitVec &&& 31#32) <<< 6 ||| (b1.toBitVec &&& 63#32) := by
  simp only [UInt32.toBitVec_or, UInt32.toBitVec_and, UInt32.toBitVec_shiftLeft]; rfl
theorem three_bv (b0 b1 b2 : UInt32) :
    (((b0 &&& 0x0F) <<< 12) ||| ((b1 &&& 0x3F) <<< 6) ||| (b2 &&& 0x3F)).toBitVec =
      (b0.toBitVec &&& 15#32) <<< 12 ||| (b1.toBitVec &&& 63#32) <<< 6 ||| (b2.toBitVec &&& 63#32) := by
  simp only [UInt32.toBitVec_or, UInt32.toBitVec_and, UInt32.toBitVec_shiftLeft]; rfl
theorem four_bv (b0 b1 b2 : UInt32) :
    (((b0 &&& 0x07) <<< 18) ||| ((b1 &&& 0x3F) <<< 12) ||| ((b2 &&& 0x3F) <<< 6)).toBitVec =
      (b0.toBitVec &&& 7#32) <<< 18 ||| (b1.toBitVec &&& 63#32) <<< 12 ||| (b2.toBitVec &&& 63#32) <<< 6 := by
  simp only [UInt32.toBitVec_or, UInt32.toBitVec_and, UInt32.toBitVec_shiftLeft]; rfl
theorem or_bv (c b3 : UInt32) : (c ||| (b3 &&& 0x3F)).toBitVec = c.toBitVec ||| (b3.toBitVec &&& 63#32) := by
  simp only [UInt32.toBitVec_or, UInt32.toBitVec_and]; rfl
theorem toUInt32_mk (c : UInt32) : (⟨BitVec.setWidth 64 c.toBitVec⟩ : UInt64).toUInt32 = c := by
  apply UInt32.toBitVec_inj.1; simp

theorem setWidth_toUInt32 (x : UInt64) : BitVec.setWidth 32 x.toBitVec = x.toUInt32.toBitVec := by
  simp

theorem toUInt64_toUInt32 (x : UInt64) (h : x.toNat < 2 ^ 32) : x.toUInt32.toUInt64 = x := by
  apply UInt64.toNat_inj.1; simp; omega

theorem mk_setWidth (c : UInt32) : (⟨BitVec.setWidth 64 c.toBitVec⟩ : UInt64) = c.toUInt64 := rfl
theorem sur_true (c : UInt32) : (c.toBitVec &&& 63488#32) - 55296#32 = 0#32 ↔ (c &&& 0xF800 == 0xD800) = true := by
  simp [← UInt32.toBitVec_inj, BitVec.sub_eq_iff_eq_add]
theorem sur_false (c : UInt32) : (¬ (c.toBitVec &&& 63488#32) - 55296#32 = 0#32) ↔ (c &&& 0xF800 == 0xD800) = false := by
  simp [← UInt32.toBitVec_inj, BitVec.sub_eq_iff_eq_add]
theorem bv_lt (c : UInt32) (n : Nat) : c.toBitVec < BitVec.ofNat 32 n ↔ c.toNat < n % 2^32 := by
  simp [BitVec.lt_def]

theorem byte_toBitVec (bs : List UInt8) (i : Nat) :
    BitVec.setWidth 32 (bs[i]?.getD 0).toBitVec = (byte bs i).toBitVec := rfl

theorem setWidth_byte (b : UInt8) : BitVec.setWidth 32 b.toBitVec = b.toUInt32.toBitVec := rfl

/-- The hash after sixteen ASCII bytes, with the multiplier `p` (FNV-1a has `0x100000001b3`). -/
def hash16' (bs : List UInt8) (i : Nat) (h p : UInt64) : UInt64 :=
  (List.range 16).foldl (fun h k => (h ^^^ (byte bs (i + k)).toUInt64) * p) h

/-- The hash after sixteen ASCII bytes. -/
def hash16 (bs : List UInt8) (i : Nat) (h : UInt64) : UInt64 :=
  (List.range 16).foldl (fun h k => mix h (byte bs (i + k))) h

/-- A two-byte sequence from the lead byte `b0` at `i`: its length and code point, or `none`. -/
def two (bs : List UInt8) (i : Nat) (b0 : UInt32) : Option UInt32 :=
  if b0 < 0xC2 then none
  else if bs.length ≤ i + 1 then none
  else
    let b1 := byte bs (i + 1)
    if !isCont b1 then none
    else some (((b0 &&& 0x1F) <<< 6) ||| (b1 &&& 0x3F))

/-- The end of a three-byte sequence: the range of the code point. -/
def three2 (c : UInt32) : Option UInt32 :=
  if c < 0x800 then none
  else if c &&& 0xF800 == 0xD800 then none
  else some c

def three (bs : List UInt8) (i : Nat) (b0 : UInt32) : Option UInt32 :=
  if bs.length ≤ i + 2 then none
  else
    let b1 := byte bs (i + 1)
    if !isCont b1 then none
    else
      let b2 := byte bs (i + 2)
      if !isCont b2 then none
      else three2 (((b0 &&& 0x0F) <<< 12) ||| ((b1 &&& 0x3F) <<< 6) ||| (b2 &&& 0x3F))

/-- The end of a four-byte sequence: the last byte, then the range of the code point. -/
def four3 (bs : List UInt8) (i : Nat) (c : UInt32) : Option UInt32 :=
  let b3 := byte bs (i + 3)
  if !isCont b3 then none
  else
    let c := c ||| (b3 &&& 0x3F)
    if c < 0x10000 then none
    else if 0x110000 ≤ c then none
    else some c

def four (bs : List UInt8) (i : Nat) (b0 : UInt32) : Option UInt32 :=
  if 0xF8 ≤ b0 then none
  else if bs.length ≤ i + 3 then none
  else
    let b1 := byte bs (i + 1)
    if !isCont b1 then none
    else
      let b2 := byte bs (i + 2)
      if !isCont b2 then none
      else four3 bs i (((b0 &&& 0x07) <<< 18) ||| ((b1 &&& 0x3F) <<< 12) ||| ((b2 &&& 0x3F) <<< 6))

/-- The character at `i` (`i` inside the bytes): its length and code point, or `none` if the bytes
there are not UTF-8. -/
def decode (bs : List UInt8) (i : Nat) : Option UInt32 :=
  let b0 := byte bs i
  if b0 < 0x80 then some b0
  else if b0 < 0xE0 then two bs i b0
  else if b0 < 0xF0 then three bs i b0
  else four bs i b0

/-- The length of the sequence that the lead byte `b0` starts. -/
def width (b0 : UInt32) : Nat :=
  if b0 < 0x80 then 1 else if b0 < 0xE0 then 2 else if b0 < 0xF0 then 3 else 4

theorem width_pos (b0 : UInt32) : 0 < width b0 := by
  unfold width; split <;> (try split) <;> (try split) <;> omega

/-- The loop, with the multiplier `p`: the hash of the code points from `i`, or `0` at the first
byte that is not UTF-8. -/
def loop (bs : List UInt8) (p : UInt64) (i : Nat) (h : UInt64) : UInt64 :=
  if bs.length ≤ i then h
  else if fast bs i then loop bs p (i + 16) (hash8 bs (i + 8) p (hash8 bs i p h))
  else match decode bs i with
    | none => 0
    | some c =>
      have := width_pos (byte bs i)
      loop bs p (i + width (byte bs i)) (mixp p h c)
termination_by bs.length - i
decreasing_by all_goals simp_wf; omega

end Utf8

/-- The goals the blocks leave: bytes and comparisons as `UInt32`s, then the model. -/
macro "utf8_close" : tactic => `(tactic| (
  simp (config := { failIfUnchanged := false }) (disch := omega) only [*, Utf8.setWidth_toUInt64, Utf8.byte_toBitVec, Utf8.add_toNat,
    BitVec.lt_def, UInt64.toNat_toBitVec, UInt32.toNat_toBitVec, BitVec.toNat_ofNat,
    Nat.reduceMod, Nat.reducePow, Utf8.cont_false, Utf8.cont_true, Utf8.get_add,
    UInt32.lt_iff_toNat_lt, UInt32.le_iff_toNat_le, UInt32.reduceToNat, ← Utf8.two_bv,
    ← Utf8.three_bv, ← Utf8.four_bv, ← Utf8.or_bv, Utf8.toUInt32_mk, Utf8.mk_setWidth,
    Utf8.setWidth_toUInt32, UInt32.toUInt32_toUInt64, Utf8.sur_true,
    Utf8.sur_false] at *
  first
    | omega
    | (simp only [Utf8.two, Utf8.three, Utf8.three2, Utf8.four, Utf8.four3]
       (repeat' split) <;>
         simp_all [UInt32.lt_iff_toNat_lt, UInt32.le_iff_toNat_le, Utf8.toUInt64_toUInt32] <;>
         omega)))

theorem utf8_admits : FloatProfile.admits utf8Prog "utf8hash" = true := by decide +kernel

theorem mix_blk [Kraken.WellFormedLayout utf8Prog] :
    Block utf8Prog ".Lmix" [".Lloop"] (fun _ => True)
      (fun _ s s' => Writes s s' { s.regs with rax := (s.regs.rax ^^^ s.regs.rsi) * s.regs.r8 }) := by
  asm_vcgen

open Utf8 in
theorem test_blk [Kraken.WellFormedLayout utf8Prog] (bs : List UInt8) (R : Mem 64 → Prop) :
    Block utf8Prog ".Lloop" [".Lhash", ".Lone"]
      (fun s => (Eq (bs.At (s.regs.rdi.toBitVec + 24)) ⋆ R) s.dmem ∧
        s.regs.rcx.toNat = bs.length ∧ s.regs.rdx.toNat ≤ bs.length ∧ bs.length + 32 ≤ 2 ^ 64)
      (fun e s s' => Keeps s s' ∧ s'.regs.rdi = s.regs.rdi ∧ s'.regs.rcx = s.regs.rcx ∧
        s'.regs.r8 = s.regs.r8 ∧ s'.regs.rdx = s.regs.rdx ∧ s'.regs.rax = s.regs.rax ∧
        (e = ".Lhash" → fast bs s.regs.rdx.toNat) ∧
        (e = ".Lone" → fast bs s.regs.rdx.toNat = false)) := by
  asm_vcgen
  · have : ¬ s.regs.rdx.toNat + 16 ≤ bs.length := by asm_omega
    simp [fast, this]
  · have hi : s.regs.rdx.toNat + 16 ≤ bs.length := by asm_omega
    rw [or16_eq bs _ (by omega)] at hb₂
    simp only [fast, hi, decide_true, Bool.true_and, beq_eq_false_iff_ne, ne_eq]
    intro h; apply hb₂; simpa using congrArg UInt32.toBitVec h
  · have hi : s.regs.rdx.toNat + 16 ≤ bs.length := by asm_omega
    rw [or16_eq bs _ (by omega)] at hb₂
    simp only [fast, hi, decide_true, Bool.true_and, beq_iff_eq]
    apply UInt32.toBitVec_inj.1; simpa using hb₂

open Utf8 in
theorem hashA_blk [Kraken.WellFormedLayout utf8Prog] (bs : List UInt8) (R : Mem 64 → Prop) :
    Block utf8Prog ".Lhash" [".Lhash8"]
      (fun s => (Eq (bs.At (s.regs.rdi.toBitVec + 24)) ⋆ R) s.dmem ∧
        s.regs.rdx.toNat + 16 ≤ bs.length ∧ bs.length + 32 ≤ 2 ^ 64)
      (fun _ s s' => Keeps s s' ∧ s'.regs.rdi = s.regs.rdi ∧ s'.regs.rcx = s.regs.rcx ∧
        s'.regs.r8 = s.regs.r8 ∧ s'.regs.rdx = s.regs.rdx ∧
        s'.regs.rax = hash8 bs s.regs.rdx.toNat s.regs.r8 s.regs.rax) := by
  asm_vcgen
  have hx := s.regs.rdx.toNat_lt
  simp (disch := omega) only [get_add]
  rfl

open Utf8 in
theorem hashB_blk [Kraken.WellFormedLayout utf8Prog] (bs : List UInt8) (R : Mem 64 → Prop) :
    Block utf8Prog ".Lhash8" [".Lloop"]
      (fun s => (Eq (bs.At (s.regs.rdi.toBitVec + 24)) ⋆ R) s.dmem ∧
        s.regs.rdx.toNat + 16 ≤ bs.length ∧ bs.length + 32 ≤ 2 ^ 64)
      (fun _ s s' => Keeps s s' ∧ s'.regs.rdi = s.regs.rdi ∧ s'.regs.rcx = s.regs.rcx ∧
        s'.regs.r8 = s.regs.r8 ∧ s'.regs.rdx = s.regs.rdx + 16 ∧
        s'.regs.rax = hash8 bs (s.regs.rdx.toNat + 8) s.regs.r8 s.regs.rax) := by
  asm_vcgen
  have hx := s.regs.rdx.toNat_lt
  simp (disch := omega) only [get_add]
  rfl

open Utf8 in
theorem one_blk [Kraken.WellFormedLayout utf8Prog] (bs : List UInt8) (R : Mem 64 → Prop) :
    Block utf8Prog ".Lone" [".Ldone", ".Lmix", ".Lmulti"]
      (fun s => (Eq (bs.At (s.regs.rdi.toBitVec + 24)) ⋆ R) s.dmem ∧
        s.regs.rcx.toNat = bs.length ∧ s.regs.rdx.toNat ≤ bs.length ∧ bs.length + 32 ≤ 2 ^ 64)
      (fun e s s' => Keeps s s' ∧ s'.regs.rdi = s.regs.rdi ∧ s'.regs.rcx = s.regs.rcx ∧
        s'.regs.r8 = s.regs.r8 ∧ s'.regs.rax = s.regs.rax ∧
        (e = ".Ldone" → bs.length ≤ s.regs.rdx.toNat) ∧
        (e = ".Lmix" → s.regs.rdx.toNat < bs.length ∧ byte bs s.regs.rdx.toNat < 0x80 ∧
          s'.regs.rsi = (byte bs s.regs.rdx.toNat).toUInt64 ∧ s'.regs.rdx = s.regs.rdx + 1) ∧
        (e = ".Lmulti" → s.regs.rdx.toNat < bs.length ∧ 0x80 ≤ byte bs s.regs.rdx.toNat ∧
          s'.regs.rsi = (byte bs s.regs.rdx.toNat).toUInt64 ∧ s'.regs.rdx = s.regs.rdx)) := by
  asm_vcgen
  · rw [byte_toBitVec] at hb₂
    exact UInt32.le_iff_toBitVec_le.2 (BitVec.not_lt.1 hb₂)
  · rw [byte_toBitVec] at hb₂
    exact UInt32.lt_iff_toBitVec_lt.2 hb₂

open Utf8 in
theorem multi_blk [Kraken.WellFormedLayout utf8Prog] (bs : List UInt8) (R : Mem 64 → Prop) :
    Block utf8Prog ".Lmulti" [".Lthree", ".Lmix", ".Lbad"]
      (fun s => (Eq (bs.At (s.regs.rdi.toBitVec + 24)) ⋆ R) s.dmem ∧
        s.regs.rcx.toNat = bs.length ∧ s.regs.rdx.toNat < bs.length ∧ bs.length + 32 ≤ 2 ^ 64 ∧
        s.regs.rsi = (byte bs s.regs.rdx.toNat).toUInt64)
      (fun e s s' => Keeps s s' ∧ s'.regs.rdi = s.regs.rdi ∧ s'.regs.rcx = s.regs.rcx ∧
        s'.regs.r8 = s.regs.r8 ∧ s'.regs.rax = s.regs.rax ∧
        (e = ".Lthree" → 0xE0 ≤ byte bs s.regs.rdx.toNat ∧ s'.regs.rsi = s.regs.rsi ∧
          s'.regs.rdx = s.regs.rdx) ∧
        (e = ".Lmix" → byte bs s.regs.rdx.toNat < 0xE0 ∧
          (two bs s.regs.rdx.toNat (byte bs s.regs.rdx.toNat)).map UInt32.toUInt64 = some s'.regs.rsi ∧
          s'.regs.rdx = s.regs.rdx + 2) ∧
        (e = ".Lbad" → byte bs s.regs.rdx.toNat < 0xE0 ∧
          two bs s.regs.rdx.toNat (byte bs s.regs.rdx.toNat) = none)) := by
  asm_vcgen
  all_goals utf8_close

open Utf8 in
theorem threeA_blk [Kraken.WellFormedLayout utf8Prog] (bs : List UInt8) (R : Mem 64 → Prop) :
    Block utf8Prog ".Lthree" [".Lfour", .idx 180, ".Lbad"]
      (fun s => (Eq (bs.At (s.regs.rdi.toBitVec + 24)) ⋆ R) s.dmem ∧
        s.regs.rcx.toNat = bs.length ∧ s.regs.rdx.toNat < bs.length ∧ bs.length + 32 ≤ 2 ^ 64 ∧
        s.regs.rsi = (byte bs s.regs.rdx.toNat).toUInt64)
      (fun e s s' => Keeps s s' ∧ s'.regs.rdi = s.regs.rdi ∧ s'.regs.rcx = s.regs.rcx ∧
        s'.regs.r8 = s.regs.r8 ∧ s'.regs.rax = s.regs.rax ∧ s'.regs.rdx = s.regs.rdx ∧
        (e = ".Lfour" → 0xF0 ≤ byte bs s.regs.rdx.toNat ∧ s'.regs.rsi = s.regs.rsi) ∧
        (e = .idx 180 → byte bs s.regs.rdx.toNat < 0xF0 ∧ s'.regs.rsi.toNat < 2 ^ 32 ∧
          three bs s.regs.rdx.toNat (byte bs s.regs.rdx.toNat) = three2 s'.regs.rsi.toUInt32) ∧
        (e = ".Lbad" → byte bs s.regs.rdx.toNat < 0xF0 ∧
          three bs s.regs.rdx.toNat (byte bs s.regs.rdx.toNat) = none)) := by
  asm_vcgen
  all_goals utf8_close

open Utf8 in
theorem threeB_blk [Kraken.WellFormedLayout utf8Prog] :
    Block utf8Prog (.idx 180) [".Lmix", ".Lbad"] (fun s => s.regs.rsi.toNat < 2 ^ 32)
      (fun e s s' => Keeps s s' ∧ s'.regs.rdi = s.regs.rdi ∧ s'.regs.rcx = s.regs.rcx ∧
        s'.regs.r8 = s.regs.r8 ∧ s'.regs.rax = s.regs.rax ∧
        (e = ".Lmix" → (three2 s.regs.rsi.toUInt32).map UInt32.toUInt64 = some s'.regs.rsi ∧
          s'.regs.rdx = s.regs.rdx + 3) ∧
        (e = ".Lbad" → three2 s.regs.rsi.toUInt32 = none)) := by
  asm_vcgen
  all_goals first | utf8_close | skip
  -- The code point in range: the register holds it.
  simp only [Utf8.setWidth_toUInt32, Utf8.sur_false] at hb₁ hb₂
  rw [three2, ite_eq_right (show ¬ s.regs.rsi.toUInt32 < 2048 from fun h => hb₁ (UInt32.lt_iff_toBitVec_lt.1 h)), ite_eq_right (by simp [hb₂]), Option.map_some,
    toUInt64_toUInt32 _ h_pre]

open Utf8 in
theorem fourA_blk [Kraken.WellFormedLayout utf8Prog] (bs : List UInt8) (R : Mem 64 → Prop) :
    Block utf8Prog ".Lfour" [.idx 214, ".Lbad"]
      (fun s => (Eq (bs.At (s.regs.rdi.toBitVec + 24)) ⋆ R) s.dmem ∧
        s.regs.rcx.toNat = bs.length ∧ s.regs.rdx.toNat < bs.length ∧ bs.length + 32 ≤ 2 ^ 64 ∧
        s.regs.rsi = (byte bs s.regs.rdx.toNat).toUInt64)
      (fun e s s' => Keeps s s' ∧ s'.regs.rdi = s.regs.rdi ∧ s'.regs.rcx = s.regs.rcx ∧
        s'.regs.r8 = s.regs.r8 ∧ s'.regs.rax = s.regs.rax ∧ s'.regs.rdx = s.regs.rdx ∧
        (e = .idx 214 → s.regs.rdx.toNat + 3 < bs.length ∧ s'.regs.rsi.toNat < 2 ^ 32 ∧
          four bs s.regs.rdx.toNat (byte bs s.regs.rdx.toNat) =
            four3 bs s.regs.rdx.toNat s'.regs.rsi.toUInt32) ∧
        (e = ".Lbad" → four bs s.regs.rdx.toNat (byte bs s.regs.rdx.toNat) = none)) := by
  asm_vcgen
  all_goals utf8_close

open Utf8 in
theorem fourB_blk [Kraken.WellFormedLayout utf8Prog] (bs : List UInt8) (R : Mem 64 → Prop) :
    Block utf8Prog (.idx 214) [".Lmix", ".Lbad"]
      (fun s => (Eq (bs.At (s.regs.rdi.toBitVec + 24)) ⋆ R) s.dmem ∧
        s.regs.rdx.toNat + 3 < bs.length ∧ bs.length + 32 ≤ 2 ^ 64 ∧ s.regs.rsi.toNat < 2 ^ 32)
      (fun e s s' => Keeps s s' ∧ s'.regs.rdi = s.regs.rdi ∧ s'.regs.rcx = s.regs.rcx ∧
        s'.regs.r8 = s.regs.r8 ∧ s'.regs.rax = s.regs.rax ∧
        (e = ".Lmix" →
          (four3 bs s.regs.rdx.toNat s.regs.rsi.toUInt32).map UInt32.toUInt64 = some s'.regs.rsi ∧
          s'.regs.rdx = s.regs.rdx + 4) ∧
        (e = ".Lbad" → four3 bs s.regs.rdx.toNat s.regs.rsi.toUInt32 = none)) := by
  asm_vcgen
  all_goals utf8_close
