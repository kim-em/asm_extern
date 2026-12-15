/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

/-! # Correspondence: an inline extern pattern with a string literal

Lean pastes an inline pattern into the caller's C, replacing each `#N` by an argument. The reader
requires a pattern outside the toolchain to stay a single C expression
(manual, "Extern and export names"). -/

namespace Cases.InlineString

@[extern c inline "#1 + sizeof(\"as\" \"m_extern_Cases_Ok_f\")"]
opaque trick (x : UInt64) : UInt64

end Cases.InlineString
