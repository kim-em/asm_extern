/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

/-! A module of a library without the facet: it registers `Cases.Ok`'s symbol with another
signature. An audited module imports it (`Cases.ClosureExtern`). -/

namespace Sibling.BadExtern

@[extern "asm_extern_Cases_Ok_f"] opaque badF : UInt8 → UInt64

end Sibling.BadExtern
