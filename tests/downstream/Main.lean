/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import MyLib.Xor

def main : IO Unit :=
  IO.println s!"{MyLib.myXor 0xF0 0xFF}"   -- prints 15
