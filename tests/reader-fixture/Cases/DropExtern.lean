/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import AsmExternTests.Inc

/-! # Correspondence: a certificate and a manifest without a registration -/

namespace Cases.DropExtern

set_option asm_extern.testing.manifestFault "dropExtern" in
@[asm_extern AsmExternTests.Inc.inc_spec] def f := AsmExternTests.Inc.inc_prototype

end Cases.DropExtern
