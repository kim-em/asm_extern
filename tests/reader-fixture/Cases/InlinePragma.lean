/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

/-! # Correspondence: an inline extern pattern with `_Pragma`

Lean pastes an inline pattern into the caller's C, replacing each `#N` by an argument. The reader
rejects a pattern outside the toolchain that could reach the preprocessor, inline assembly or the
reserved names (manual, "Extern and export names"). -/

namespace Cases.InlinePragma

@[extern c inline "_Pragma(\"GCC visibility push(hidden)\") #1"]
opaque trick (x : UInt64) : UInt64

end Cases.InlinePragma
