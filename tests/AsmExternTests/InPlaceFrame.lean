/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExtern

/-! # Locality of in-place routines

`CertifiedInPlace.firstExit_frame`, the run under writes to the count, and the stack-frame
theorem `CertifiedInPlace.firstReturn` use only the standard axioms. -/

open AsmExtern

/-- info: 'AsmExtern.CertifiedInPlace.firstExit_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CertifiedInPlace.firstExit_frame

/-- info: 'AsmExtern.subOK_of_admitsInPlace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms subOK_of_admitsInPlace

/-- info: 'AsmExtern.FirstExit.rely' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms FirstExit.rely

/-- info: 'AsmExtern.CertifiedInPlace.firstReturn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CertifiedInPlace.firstReturn

/-- info: 'AsmExtern.firstReturnS_of_eventually' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms firstReturnS_of_eventually
