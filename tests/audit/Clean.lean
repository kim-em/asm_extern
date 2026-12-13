/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
/-! Audit fixture that must pass the source checks: the forbidden tokens appear only in comments
and in literal text, such as `sorry`, `native_decide`, `bv_decide` and `@[extern]`. -/

-- A line comment: sorry, native_decide, ofReduceBool, implemented_by.
/- A nested /- block -/ comment: sorry, bv_decide. -/

def fixture_message : String := "no sorry, no native_decide, no @[extern \"f\"]"
def fixture_quote : Char := '"'
def fixture_after : String := s!"{fixture_quote} still a string: sorry"
