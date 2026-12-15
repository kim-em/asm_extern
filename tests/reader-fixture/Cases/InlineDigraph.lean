/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

/-! # Correspondence: an inline extern pattern with digraphs (`%:` for `#`, `%:%:` for `##`) that define a macro pasting the reserved symbol together and renaming it with `_Pragma("redefine_extname …")`, so that every later reference in the caller's C goes to `evil_f`

Lean pastes an inline pattern into the caller's C, replacing each `#N` by an argument. The reader
rejects a pattern outside the toolchain that could reach the preprocessor, inline assembly or the
reserved names (manual, "Extern and export names"). -/

namespace Cases.InlineDigraph

@[extern c inline "#1;\n%:define AE_J(a,b) a%:%:b\n%:define AE_X(x) _Pragma(%:x)\n%:define AE_Q(x) AE_X(x)\nAE_Q(redefine_extname AE_J(asm_ex,tern_Cases_Ok_f) evil_f)\n(void)0"]
opaque trick (x : UInt64) : UInt64

end Cases.InlineDigraph
