/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExternal.Access.Defs
public import AsmExternal.Access.Rows
public import AsmExternal.Access.Ret
public import AsmExternal.Access.Dispatch
public import AsmExternal.Access.FirstReturn

/-!
# The access rule and the first-return theorem (integer profile)

`docs/soundness.md` §7 and §2.2. Every admitted routine *that satisfies `Implements`*, run from
a state meeting `SysV.Call` with a return address outside the routine (`[S, S + size)`, addresses
modulo 2^64), issues no data request before its first `ret`, reads exactly the return slot there,
and ends in the postcondition of `Implements` (`AsmExternal.IntProfile.firstReturn`). Termination
comes from `Implements`: an admitted `f: jmp f; ret` loops forever, and satisfies no
`Implements`. These are theorems about Kraken's model; nothing here is
about the emitted bytes.
-/
