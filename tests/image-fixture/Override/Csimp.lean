/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import AsmExternTests.Inc

/-! # Fixture 4f: a compiler substitution added after the attribute

The prototype `incTwin` is defined as `x + 1`, which the routine `inc2` implements. The
`@[csimp]` lemma after the attribute, which the attribute's override check cannot see, replaces
compiled calls of `incTwin` by calls of `inc2`, so the compiled prototype is the assembly itself.
`DifftestCsimp.lean` must stop instead of comparing the routine with itself. (Not a `module`, so
that the lemma can unfold `inc2`.) -/

namespace Override

def incTwin (x : UInt64) : UInt64 := x + 1

theorem inc2.spec : AsmExtern.Implements AsmExternTests.Inc.prog "inc" incTwin :=
  AsmExternTests.Inc.inc.spec

@[asm_extern inc2.spec] def inc2 := incTwin

@[csimp] theorem incTwin_eq_inc2 : @incTwin = @inc2 := rfl

end Override
