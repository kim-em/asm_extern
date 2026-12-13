/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import Sibling.BadInline

/-! # Correspondence: an imported module outside the audited library

`Sibling.BadInline` is in a library without the facet. The reader checks every module that the library
imports outside the toolchain as it checks the library's own, so it rejects this library. -/

namespace Cases.ClosureInline

def g (x : UInt64) : UInt64 := x

end Cases.ClosureInline
