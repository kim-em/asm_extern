/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import ReplayFixtures.Unchecked

/-! # A clean `@[asm_extern]` on the unchecked spec

The attribute accepts this declaration: it cannot tell that `plusTwo.spec` was never checked. Its
certificate's closure contains `plusTwo.spec`, which logical replay rejects. -/

namespace ReplayFixtures

def plusTwo.prototype (x : UInt64) : UInt64 := x + 2

@[asm_extern plusTwo.spec] def plusTwo := plusTwo.prototype

end ReplayFixtures
