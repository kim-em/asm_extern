/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import AsmExternalTests.Inc

/-! # Fixture 8c: the manifest records a wrong C prototype

The facet's check of the module's C file rejects it.
-/

namespace Cases.PerturbPrototype

set_option asm_extern.testing.perturbPrototype true in
@[asm_extern AsmExternalTests.Inc.inc_spec] def f := AsmExternalTests.Inc.inc_prototype

end Cases.PerturbPrototype
