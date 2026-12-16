/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import Override.Csimp
import AsmExternDifftest.Generate

/-! Fixture 4f: the difftest over `Override.inc2`, whose prototype a later `@[csimp]` lemma replaces
by the routine itself. The probe must stop it before it compares the routine with itself. -/

asm_extern_difftest_main
