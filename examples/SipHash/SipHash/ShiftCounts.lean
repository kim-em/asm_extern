/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Lean
public import Kraken.Tactics

/-!
# A workaround for rotates and shifts by an immediate count

Kraken's `kstep` binds the count of `rolq $13, %rax` as a local `let` (`count := 13`) and then
stops at `if (count == 0) = true then … else …`, because its simp set never substitutes the `let`.
`ksteps` inlines every such literal, decides the test, and steps on, until the program has run to
its end. The fix belongs in Kraken (PLAN.md, example 2); this file goes away when it lands.
-/

open Lean Meta Elab Tactic

public section

namespace SipHash

/-- Inline every local `let` whose value is a natural-number literal, such as the count of a
rotate. Fails if there is none, which is how `ksteps` knows it is done. -/
elab "zeta_counts" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let fvs := (← getLCtx).foldl (init := #[]) fun acc d =>
      if d.isLet && (d.value.nat?.isSome || d.value.rawNatLit?.isSome) then acc.push d.fvarId
      else acc
    if fvs.isEmpty then throwError "zeta_counts: no literal counts left"
    let t ← instantiateMVars (← g.getType)
    replaceMainGoal [← g.replaceTargetDefEq (← zetaDeltaFVars t fvs)]

/-- `ksteps => tacs`: symbolically execute the whole program with `kstep`, resolving each literal
shift or rotate count on the way, then run `tacs` on the final goal. -/
syntax "ksteps" " => " tacticSeq : tactic

/-- The loop of `ksteps`, after the first `kstep`. -/
syntax "ksteps_resume" " => " tacticSeq : tactic

macro_rules
  | `(tactic| ksteps => $k) => `(tactic| sym => kstep; tactic => ksteps_resume => $k)

macro_rules
  | `(tactic| ksteps_resume => $k) =>
    `(tactic| first
        | (zeta_counts
           simp (config := { zeta := false }) only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
           sym => kstep; tactic => ksteps_resume => $k)
        | ($k))

end SipHash
