/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import AsmExternTests.Inc

/-! # Correspondence: the manifest records a capability the program does not need -/

namespace Cases.ManifestCapabilities

set_option asm_extern.testing.manifestFault "capabilities" in
@[asm_extern AsmExternTests.Inc.inc.spec] def f := AsmExternTests.Inc.inc.prototype

end Cases.ManifestCapabilities
