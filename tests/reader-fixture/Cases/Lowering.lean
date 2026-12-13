/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import AsmExternalTests.Inc

/-! # Fixture 8b: the final signature differs from the manifest's

With the attribute's early lowering check skipped, `compiler.ignoreBorrowAnnotation` makes the
compiler pass a parameter declared `@&` as owned. The manifest records the declared bit, and the
reader's final-signature check rejects the routine. -/

namespace Cases.Lowering

set_option compiler.ignoreBorrowAnnotation true in
set_option asm_extern.testing.skipLoweringCheck true in
@[asm_extern AsmExternalTests.Inc.inc_spec] def f : (x : @& UInt64) → UInt64 :=
  AsmExternalTests.Inc.inc_prototype

end Cases.Lowering
