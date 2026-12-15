/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import AsmExternTests.Inc

/-! # Correspondence: a certificate and a registration without a manifest -/

namespace Cases.DropManifest

set_option asm_extern.testing.manifestFault "dropManifest" in
@[asm_extern AsmExternTests.Inc.inc_spec] def f := AsmExternTests.Inc.inc_prototype

end Cases.DropManifest
