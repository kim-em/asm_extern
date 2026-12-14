/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

import AsmExternalTests.Objects

/-! # `#eval` of an `@[asm_extern]` declaration without a `meta import`

In a `module`, `#eval` runs code at compile time, so the prototype's module must be imported with
`meta import`. Without one, `#eval` says so. -/

namespace AsmExternalTests.EvalNoMeta

-- The package builds with `warningAsError`; the warning is the behaviour under test.
set_option warningAsError false

/--
warning: `Objects.byteSize` is implemented by verified assembly, which `#eval` does not run: it uses the Lean prototype. Only compiled executables run the assembly.
---
error: cannot evaluate: the prototype `Objects.byteSize_prototype` is not available at compile time here; add `public meta import AsmExternalTests.Objects`
-/
#guard_msgs in
#eval AsmExternalTests.Objects.byteSize "a"

end AsmExternalTests.EvalNoMeta
