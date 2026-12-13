/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

/-! A module of a library without the facet, with the inline pattern of `Cases.InlineDigraph`.
An audited module imports it (`Cases.ClosureInline`). -/

namespace Sibling.BadInline

@[extern c inline "#1;\n%:define AE_J(a,b) a%:%:b\n%:define AE_X(x) _Pragma(%:x)\n%:define AE_Q(x) AE_X(x)\nAE_Q(redefine_extname AE_J(asm_ex,tern_Cases_Ok_f) evil_f)\n(void)0"]
opaque trick (x : UInt64) : UInt64

end Sibling.BadInline
