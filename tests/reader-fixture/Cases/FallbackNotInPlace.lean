/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import AsmExternTests.Inc

/-! # Correspondence: a hand-written fallback wrapper of a routine that is not in place

`f` is a routine with a scalar signature; `f._asm_fallback`, written by hand, is exported as its
fallback symbol. Only an in-place routine has a fallback wrapper. -/

namespace Cases.FallbackNotInPlace

@[asm_extern AsmExternTests.Inc.inc.spec] def f := AsmExternTests.Inc.inc.prototype

@[export asm_extern__fallback_Cases_FallbackNotInPlace_f]
def f._asm_fallback (x : UInt64) : UInt64 := x

end Cases.FallbackNotInPlace
