/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExtern.Access.Defs
public import AsmExtern.Access.Rows
public import AsmExtern.Access.Ret
public import AsmExtern.Access.Dispatch
public import AsmExtern.Access.Steps

/-!
# The access rule for the integer rows

The definitions of the access rule (`Access.Defs`), the integer rows that issue no data request
(`Access.Rows`), the `ret` step (`Access.Ret`), the dispatcher from `Profile.intInstr` to those
rows (`Access.Dispatch`) and the step helpers (`Access.Steps`). The first-return theorem built on
them, for every routine the profile admits, is `AsmExtern.Profile.firstReturn` in
`Access.FirstReturn`. These are theorems about Kraken's model; nothing here is about the emitted
bytes.
-/
