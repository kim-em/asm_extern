/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import AsmExtern

/-! `asm_close` resolves an `if` by rewriting with the proof of its condition (`asm_ite`), so the
kernel checks a rewrite, not an evaluation of the condition or of the branches. `run.sh` checks
that this file elaborates within a small memory budget. -/

/-- A value that is expensive to evaluate. -/
def big : Nat := (List.range 200000).foldl (· + ·) 0

example (x : UInt64) (h : x.toNat < 18446744073709551000) :
    (if x.toNat < 18446744073709551000 then big else 0) = big := by
  asm_close

example (x : UInt64) (h : ¬ x.toNat < 18446744073709551000) :
    (if x.toNat < 18446744073709551000 then 0 else big + 1) = big + 1 := by
  asm_close

example (x y : BitVec 64) (h : x < y) :
    (if x < y then BitVec.ofNat 64 big else 0#64) = BitVec.ofNat 64 big := by
  asm_close
