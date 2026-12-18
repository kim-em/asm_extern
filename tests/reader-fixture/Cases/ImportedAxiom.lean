/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Cases.ImportedAxiomLemma
public import AsmExternTests.Inc
-- The program's body, which the attribute evaluates (as in `Cases.Ok`); not the lemma's module.
import all AsmExternTests.Inc

/-! # Proof policy: a non-standard axiom behind a theorem imported from a `module`

The spec is `Cases.ImportedAxiomLemma.spec`, proved from a user axiom in another `module`, imported
without `import all`. Its proof is not loaded here, so the attribute's own axiom audit cannot
resolve it (`collectAxioms … (onUnresolved := .ignore)`) and accepts: the module elaborates
(`run.sh` builds it first, on its own). The reader loads every part of every imported module, sees
the axiom in the certificate's closure, and rejects the build. -/

public section

namespace Cases.ImportedAxiom

@[asm_extern Cases.ImportedAxiomLemma.spec] def f := AsmExternTests.Inc.inc.prototype

end Cases.ImportedAxiom
