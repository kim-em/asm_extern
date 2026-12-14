/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExternal
public import Kraken.Tactics
public import Kraken.X64.Parser
public import Kraken.X64.Sep
public import Kraken.SeparationTactics

/-! The parts of `asm_external` and Kraken that the manual's Lean examples use. Kraken is built for
the module system, so the (non-module) chapters import it through this module. -/
