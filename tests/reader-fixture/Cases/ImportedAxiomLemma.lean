/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExternTests.Inc

/-! # The imported proof of `Cases.ImportedAxiom`: a spec proved from a user axiom

A `module` of a library of its own (`ImportedAxiomLemma`, with no facets), so that
`Cases.ImportedAxiom` imports it. Its theorem's statement is exported, but its proof is not: a
module that imports this one without `import all` does not load it, so elaboration there cannot
see the axiom behind it. -/

open AsmExtern

public section

namespace Cases.ImportedAxiomLemma

axiom cheat : Implements AsmExternTests.Inc.prog "inc" AsmExternTests.Inc.inc.prototype

theorem spec : Implements AsmExternTests.Inc.prog "inc" AsmExternTests.Inc.inc.prototype := cheat

end Cases.ImportedAxiomLemma
