/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import Utf8Hash.Loop

/-!
# The routine

The routine from the loop's spec, its binding, and test vectors.
-/

open Kraken.X64 AsmExtern

/-- The hash of the code points of `b`, 64-bit FNV-1a over each code point, or `0` if `b` is not
UTF-8. -/
def utf8hash_prototype (b : @& ByteArray) : UInt64 :=
  Utf8.loop b.data.toList 0x100000001b3 0 0xcbf29ce484222325

theorem utf8hash_spec : ImplementsFloat utf8Prog "utf8hash" utf8hash_prototype := by
  asm_vcgen using loop_blk b.data.toList R_b₂
  -- The precondition of the loop: the bytes, the index `0`, and the size bounded by the address.
  all_goals first
    | exact h_b_mem₂
    | (simp only [v, BitVec.xor_self]; simp)
    | (have : t.regs.rdi.toBitVec.toNat ≠ 0 := fun h => h_b_1 (BitVec.eq_of_toNat_eq h)
       omega)

/-- The program is in the float profile (also checked by `@[asm_extern]`). -/
theorem utf8hash_admits : FloatProfile.admits utf8Prog "utf8hash" = true := by decide +kernel

/-! ## The binding -/

/-- The hash of the code points of a UTF-8 byte array, `0` if it is not UTF-8, computed by the
verified routine. -/
@[asm_extern utf8hash_spec] def ByteArray.utf8hash := utf8hash_prototype

/-! ## Test vectors, on the prototype

On ASCII bytes the hash is 64-bit FNV-1a; a character of two, three or four bytes is hashed as its
code point; bytes that are not UTF-8 give `0`. -/

#guard utf8hash_prototype "".toUTF8 = 0xcbf29ce484222325
#guard utf8hash_prototype "a".toUTF8 = 0xaf63dc4c8601ec8c
#guard utf8hash_prototype "é".toUTF8 = (0xcbf29ce484222325 ^^^ 0xE9) * 0x100000001b3
#guard utf8hash_prototype "€".toUTF8 = (0xcbf29ce484222325 ^^^ 0x20AC) * 0x100000001b3
#guard utf8hash_prototype "😀".toUTF8 = (0xcbf29ce484222325 ^^^ 0x1F600) * 0x100000001b3
#guard utf8hash_prototype ⟨#[0xC0, 0x80]⟩ = 0
#guard utf8hash_prototype ⟨#[0xED, 0xA0, 0x80]⟩ = 0
#guard utf8hash_prototype ⟨#[0xF4, 0x90, 0x80, 0x80]⟩ = 0
#guard utf8hash_prototype ⟨#[0xE2, 0x82]⟩ = 0
#guard utf8hash_prototype "the quick brown fox jumps over the lazy dog".toUTF8 =
  "the quick brown fox jumps over the lazy dog".toUTF8.data.foldl
    (fun h b => (h ^^^ b.toUInt64) * 0x100000001b3) 0xcbf29ce484222325
#guard let s := "sixteen ASCII bytes, then: naïve café, € and 😀, then ASCII again"
  utf8hash_prototype s.toUTF8 =
    s.toList.foldl (fun h c => (h ^^^ c.val.toUInt64) * 0x100000001b3) 0xcbf29ce484222325
