/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import AsmExternalTests.Inc

/-! # Fixture 8b: the manifest records wrong borrow bits

The reader's final-signature check rejects it.
-/

namespace Cases.PerturbSignature

set_option asm_extern.testing.perturbSignature true in
@[asm_extern AsmExternalTests.Inc.inc_spec] def f := AsmExternalTests.Inc.inc_prototype

end Cases.PerturbSignature
