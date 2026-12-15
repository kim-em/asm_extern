/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExternTests.Inc
import all AsmExternTests.Inc

/-! # A routine in a library whose native facets omit `asm_extern.o`

The library `NoFacet` keeps Lake's default `nativeFacets`, so nothing assembles `f`. Linking
`nofacet_app`, which calls it, must fail with the diagnosis of the missing facet, before the linker
runs. -/

public section

namespace Cases.NoFacet

@[asm_extern AsmExternTests.Inc.inc.spec] def f := AsmExternTests.Inc.inc.prototype

end Cases.NoFacet
