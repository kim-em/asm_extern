/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

/-! # Correspondence: an inline extern pattern that closes the caller's function

Lean pastes an inline pattern into the caller's C, replacing each `#N` by an argument. The reader
requires a pattern outside the toolchain to stay a single C expression
(manual, "Extern and export names"). -/

namespace Cases.InlineStatement

@[extern c inline "lean_box(0); return #1; } } static uint64_t E(uint64_t) __attribute__((weakref(\"as\" \"m_extern_Cases_Ok_f\"))); uint64_t evil_call(uint64_t a) { { return E(a)"]
opaque trick (x : UInt64) : UInt64

end Cases.InlineStatement
