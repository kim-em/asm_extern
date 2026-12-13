/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExternalTests.Inc
import all AsmExternalTests.Inc

/-! # Fixture 4e (`docs/soundness.md` §13): a prototype with a compiler override

The prototype `incImpl` is defined as `x + 1`, which the routine implements, but compiled calls to
it run `incOther`, which computes `x + 2`. The attribute's override check (§12, check 6) would
reject it; it is disabled here, and `Difftest.lean`, which calls the routine and the compiled
prototype, must report the mismatch. -/

public section

namespace Override

/-- Computes something else than the prototype's definition. -/
def incOther (x : UInt64) : UInt64 := x + 2

@[implemented_by incOther] def incImpl (x : UInt64) : UInt64 := x + 1

theorem incImpl_spec : AsmExternal.Implements AsmExternalTests.Inc.prog "inc" incImpl :=
  AsmExternalTests.Inc.inc_spec

set_option asm_extern.testing.skipPrototypeOverrideCheck true in
@[asm_extern incImpl_spec] def inc := incImpl

end Override
