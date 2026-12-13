/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import AsmExternalTests.Inc

/-! # Correspondence: one operand changed in both the manifest's program and the emitted source

The reader rejects it: the certificate's type does not match the manifest.
-/

namespace Cases.JointFault

set_option asm_extern.testing.jointFault true in
@[asm_extern AsmExternalTests.Inc.inc_spec] def f := AsmExternalTests.Inc.inc_prototype

end Cases.JointFault
