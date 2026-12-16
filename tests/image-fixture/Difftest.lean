/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import Override.Inc
import AsmExternDifftest.Generate

/-! Fixture 4e: the difftest over `Override.inc`, whose compiled prototype `Override.incImpl` runs
other code than its definition, and `AsmExternTests.Inc.inc`. It must report the mismatch of the
first and pass the second. -/

asm_extern_difftest_main
