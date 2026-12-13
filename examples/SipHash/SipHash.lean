/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

import Kraken.Tactics
import Kraken.X64.Sep
public import AsmExternal
import SipHash.ShiftCounts

/-!
# SipHash-1-3, from clang's output

`siphash13` below is compiled to 86 instructions that clang wrote, not to code Lean generated.
The file has four parts:

1. `siphash13_prototype`, the algorithm as the paper describes it, in plain Lean;
2. `prog`, clang's unedited output for the C reference (`siphash13.c`), read from `siphash13.s`;
3. `siphash13_spec`, a proof that `prog` computes `siphash13_prototype` under the System V calling
   convention, in Kraken's model of x86-64;
4. the one-line `@[asm_extern siphash13_spec] def siphash13 := siphash13_prototype`.

Clang does not translate the C line by line. It interleaves the rounds, merges a rotate and an xor
into a `shrd`, and drops an update in the last round whose two copies cancel in the output. The
proof does not follow any of that: it runs the program symbolically and hands the resulting
equation to `grind`, with one lemma about the `shrd`.
-/

open Kraken.X64 Kraken.X64.Stack AsmExternal

public section

namespace SipHash

/-! ## The prototype -/

/-- Rotate left by `n` bits, for `0 < n < 64`. -/
@[inline] def rotl (x n : UInt64) : UInt64 := (x <<< n) ||| (x >>> (64 - n))

/-- The internal state of SipHash: four 64-bit words. -/
structure State where
  v0 : UInt64
  v1 : UInt64
  v2 : UInt64
  v3 : UInt64

/-- One SipRound: additions, rotations and xors (an ARX permutation of the state). -/
@[inline] def sipRound (s : State) : State :=
  let v0 := s.v0 + s.v1
  let v1 := rotl s.v1 13
  let v1 := v1 ^^^ v0
  let v0 := rotl v0 32
  let v2 := s.v2 + s.v3
  let v3 := rotl s.v3 16
  let v3 := v3 ^^^ v2
  let v0 := v0 + v3
  let v3 := rotl v3 21
  let v3 := v3 ^^^ v0
  let v2 := v2 + v1
  let v1 := rotl v1 17
  let v1 := v1 ^^^ v2
  let v2 := rotl v2 32
  ⟨v0, v1, v2, v3⟩

/-- `n` SipRounds. -/
@[inline] def sipRounds : Nat → State → State
  | 0, s => s
  | n + 1, s => sipRounds n (sipRound s)

/-- SipHash-`c`-`d` of an 8-byte message `m` (read little-endian) under the 128-bit key
`(k0, k1)`.

SipHash (Aumasson and Bernstein, 2012) is a keyed hash: a pseudorandom function from short
messages to 64 bits, designed so that an attacker who does not know the key cannot produce
collisions, which makes it a hash-flooding-resistant hash for hash tables. The key initializes
four state words; each 8-byte block of the message is xored in around `c` SipRounds
(compression), and so is a final block carrying the message length in its top byte; then `d`
more rounds (finalization) mix the state, whose four words are xored into the result. -/
def sipHash (c d : Nat) (k0 k1 m : UInt64) : UInt64 :=
  let s : State := ⟨k0 ^^^ 0x736f6d6570736575, k1 ^^^ 0x646f72616e646f6d,
                    k0 ^^^ 0x6c7967656e657261, k1 ^^^ 0x7465646279746573⟩
  let compress (s : State) (b : UInt64) : State :=
    let s := sipRounds c { s with v3 := s.v3 ^^^ b }
    { s with v0 := s.v0 ^^^ b }
  let s := compress s m
  let s := compress s ((8 : UInt64) <<< 56)
  let s := sipRounds d { s with v2 := s.v2 ^^^ 0xff }
  s.v0 ^^^ s.v1 ^^^ s.v2 ^^^ s.v3

/-- SipHash-1-3, the variant Rust's standard library uses for its hash maps: one round per block,
three to finish. -/
def siphash13_prototype (k0 k1 m : UInt64) : UInt64 := sipHash 1 3 k0 k1 m

/-! ### Test vectors

The published SipHash-2-4 vector for key `00 01 … 0f` and message `00 01 … 07` checks the
algorithm. The SipHash-1-3 values are those of Rust's `std::hash::DefaultHasher` (key 0), and of
the C reference compiled natively. They are evaluated when the file is built. -/

#guard sipHash 2 4 0x0706050403020100 0x0f0e0d0c0b0a0908 0x0706050403020100 == 0x93f5f5799a932462
#guard siphash13_prototype 0 0 0 == 0xbd60acb658c79e45
#guard siphash13_prototype 0 0 0x0706050403020100 == 0xead411e67ebe2eea
#guard siphash13_prototype 0 0 0xffffffffffffffff == 0x2f205be2fec8e38d
#guard siphash13_prototype 0x0706050403020100 0x0f0e0d0c0b0a0908 0x0706050403020100 ==
  0x369095118d299a8e

/-! ## The assembly

`siphash13.s` is what `clang -O2 -fno-asynchronous-unwind-tables -fno-addrsig -fno-ident -S`
(clang 15.0.7) writes for `siphash13.c`, unedited: `include_asm` reads the directives clang emits
and rejects any it does not know. It is 86 instructions: `movabsq`, `movq`, `addq`, `xorq`, `rolq`,
one `shrdq` and the `retq`. -/

def prog : Program := include_asm "siphash13.s"

/-! ## The proof -/

/-- `rotl` is a rotation (the spec of Kraken's `rolq` is `BitVec.rotateLeft`). -/
theorem toBitVec_rotl (x n : UInt64) (h0 : 0 < n) (h : n < 64) :
    (rotl x n).toBitVec = x.toBitVec.rotateLeft n.toNat := by
  have h' : n.toNat < 64 := h
  have : 0 < n.toNat := h0
  rw [BitVec.rotateLeft_def]
  simp only [rotl, UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt64.toBitVec_shiftRight,
    UInt64.toBitVec_sub, BitVec.shiftLeft_eq', BitVec.ushiftRight_eq']
  congr 2
  simp [BitVec.toNat_umod, BitVec.toNat_sub, Nat.mod_eq_of_lt h']
  omega

/-- Clang computes `rotl (x ^^^ 2^59) 16` as `shrdq $48, x, (x ^^^ 2^59)`: the bits that
come from the left operand are those the xor does not touch. -/
theorem shrd_rotl16 (x : BitVec 64) :
    BitVec.setWidth 64 ((x.append (x ^^^ 576460752303423488#64)) >>> 48) =
      (x ^^^ 576460752303423488#64).rotateLeft 16 := by
  have hc : 576460752303423488#64 = BitVec.twoPow 64 59 := by decide
  rw [hc]
  change BitVec.setWidth 64 ((x ++ (x ^^^ BitVec.twoPow 64 59)) >>> 48) = _
  ext i hi
  simp only [BitVec.getElem_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append,
    BitVec.getElem_rotateLeft, BitVec.getElem_xor, BitVec.getLsbD_xor, BitVec.getLsbD_twoPow,
    BitVec.getElem_twoPow]
  by_cases h : i < 16
  · simp [h, show 48 + i < 64 by omega, eq_comm]
  · simp [h, show ¬ 48 + i < 64 by omega, show i - 16 ≠ 59 by omega,
      show 48 + i - 64 = i - 16 by omega, BitVec.getLsbD_eq_getElem, show i - 16 < 64 by omega]

-- The unfolded prototype is one deep term: `simp` needs more recursion depth than the default.
set_option maxRecDepth 2000 in
-- `kstep` logs every step it takes; the log is dropped.
#guard_msgs (drop info) in
/-- `prog`, entered at `siphash13`, computes `siphash13_prototype` (with no stack use). -/
theorem siphash13_spec : Implements prog "siphash13" siphash13_prototype := by
  refine Implements.intro (stack := 0) (spec := fun R ra => ?_)
  rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? rfl]
  rintro t ⟨-, hdf, hmem⟩
  -- Run all 86 instructions.
  ksteps =>
  -- The calling convention: return address, stack, direction flag, callee-saved registers.
  refine Eventually.done _ ⟨?_, ⟨?_, hdf, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩, ?_⟩
  · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
  · simp (config := { zetaDelta := true })
  · exact Owned.intro hmem (Int.toBytes_length _ _)
  -- The result: unfold the prototype, and let `grind` match clang's expression against it.
  · simp only [argRegs, spec_arg, holds_uint64, spec_ret]
    rintro _ rfl _ rfl _ rfl
    rw [← UInt64.toBitVec_inj]
    simp (disch := decide) only [siphash13_prototype, sipHash, sipRounds, sipRound,
      toBitVec_rotl, UInt64.reduceToNat, UInt64.toBitVec_xor, UInt64.toBitVec_add,
      UInt64.toBitVec_shiftLeft, UInt64.toBitVec_ofNat]
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, shrd_rotl16]
    grind -lia -linarith

/-- The program is in the integer profile (also checked by `@[asm_extern]`). -/
theorem siphash13_admits : IntProfile.admits prog "siphash13" = true := by decide +kernel

/-! ## The binding -/

/-- SipHash-1-3, running clang's assembly. The kernel and every proof see
`siphash13 = siphash13_prototype`. -/
@[asm_extern siphash13_spec] def siphash13 := siphash13_prototype

end SipHash
