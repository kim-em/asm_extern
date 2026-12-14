/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExternal.Spec
public import Kraken.Tactics
public import Kraken.X64.Sep
public meta import Lean.Elab.Tactic.Grind.Main

/-!
# `asm_vcgen`: the calling convention, discharged once

`asm_vcgen` proves the System V part of a goal `Implements prog entry f`, for a leaf routine that
makes no memory access other than its `ret`, and leaves only the functional goal or goals.

The steps are those of a proof by hand (`tests/AsmExternalTests/Double.lean` keeps one):

1. `Implements.intro` with the budget of the goal, then `CallSpec` and the entry state `t`;
2. Kraken's `kstep` from the entry to the `ret`. At a conditional jump `kstep` stops at an `if`;
   `asm_vcgen` splits it, records the condition as a hypothesis `hb₁`, `hb₂`, …, and steps each
   side;
3. on every path, the return address, `rsp`, the direction flag, the callee-saved registers and the
   caller's memory;
4. the functional goal `SysVFn.Spec f (argRegs t) rax`: each argument is introduced under the name
   of the prototype's binder, its register is replaced by it, and the goal becomes an equation in
   `BitVec`. The machine state is cleared where the goal no longer mentions it.

`asm_vcgen` then tries to close each functional goal with `simp` (unfolding the prototype),
`simp_all` with the comparison lemmas of the fixed-width types, and `decide`, each within a small
heartbeat budget, and leaves the goals they do not close.
-/

open Lean Meta Elab Tactic
open Kraken.X64 Kraken.X64.Stack

public section

namespace AsmExternal

/-- `Holds`, unfolded: the low `width` bits of the register are the encoding. -/
theorem holds_iff_setWidth {α : Type} [SysVScalar α] (r : UInt64) (v : α) :
    Holds r v ↔ r.toBitVec.setWidth (SysVScalar.width α) = SysVScalar.encode v := .rfl

/-- A register holds a `USize` exactly when it is its zero extension. -/
theorem holds_usize (r : UInt64) (x : USize) : Holds r x ↔ r = x.toUInt64 := by
  show r.toBitVec.setWidth 64 = x.toUInt64.toBitVec ↔ _
  rw [BitVec.setWidth_eq, UInt64.toBitVec_inj]

namespace VCGen

/-- A branch of the routine: both sides of an `if` in Kraken's effects. -/
theorem all_ite {Data : Type} {P : Kraken.MachineState Data → Prop} {c : Prop} [Decidable c]
    {a b : Kraken.Effects Data} (ha : c → a.All P) (hb : ¬c → b.All P) :
    (if c then a else b).All P := by
  split
  · exact ha ‹_›
  · exact hb ‹_›

theorem all_ite_true {Data : Type} {P : Kraken.MachineState Data → Prop}
    {a b : Kraken.Effects Data} (ha : a.All P) : (if True then a else b).All P := ha

theorem all_ite_false {Data : Type} {P : Kraken.MachineState Data → Prop}
    {a b : Kraken.Effects Data} (hb : b.All P) : (if False then a else b).All P := hb

/-- Writing the low bits of a register (`sete %al`, `movl`) and reading them back. -/
theorem setWidth_replaceLow {w n : Nat} (r : BitVec w) (b : BitVec n) (h : n ≤ w) :
    (r.replaceLow b).setWidth n = b := by
  ext i hi
  simp only [BitVec.replaceLow, BitVec.getElem_setWidth, BitVec.getLsbD_setWidth]
  rw [show (r.drop n).append b = r.drop n ++ b from rfl, BitVec.getLsbD_append]
  simp [hi]
  omega

theorem setWidth_replaceLow_8 (r : BitVec 64) (b : BitVec 8) : (r.replaceLow b).setWidth 8 = b :=
  setWidth_replaceLow r b (by decide)

theorem setWidth_replaceLow_16 (r : BitVec 64) (b : BitVec 16) :
    (r.replaceLow b).setWidth 16 = b :=
  setWidth_replaceLow r b (by decide)

theorem setWidth_replaceLow_32 (r : BitVec 64) (b : BitVec 32) :
    (r.replaceLow b).setWidth 32 = b :=
  setWidth_replaceLow r b (by decide)

/-- A register read at width `n`, as Kraken writes it. -/
theorem ofNat_toNat_uint64 (n : Nat) (r : UInt64) :
    BitVec.ofNat n r.toNat = r.toBitVec.setWidth n := by
  rw [← UInt64.toNat_toBitVec, BitVec.ofNat_toNat]

/-- The byte that `setcc` writes. -/
theorem ofNat_toNat_bool (b : Bool) : BitVec.ofNat 8 b.toNat = b.toUInt8.toBitVec := by
  cases b <;> rfl

theorem toUInt8_toBitVec_inj (a b : Bool) : a.toUInt8.toBitVec = b.toUInt8.toBitVec ↔ a = b := by
  cases a <;> cases b <;> decide

/-- The carry flag of `sub` and `cmp`, as Kraken computes it, is the unsigned comparison. -/
theorem borrow_eq {w : Nat} (x y : BitVec w) :
    (((x - y).toNat : Int) != (x.toNat : Int) - (y.toNat : Int)) = decide (x < y) := by
  have := x.isLt; have := y.isLt
  simp only [BitVec.lt_def, BitVec.toNat_sub]
  by_cases h : x.toNat < y.toNat
  · rw [Nat.mod_eq_of_lt (by omega)]
    simp only [h, decide_true, bne_iff_ne, ne_eq]; omega
  · rw [show 2 ^ w - y.toNat + x.toNat = (x.toNat - y.toNat) + 2 ^ w by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    simp only [h, decide_false, bne_eq_false_iff_eq]; omega

theorem beq_uint8 (x y : UInt8) : (x == y) = (x.toBitVec == y.toBitVec) := rfl
theorem beq_uint16 (x y : UInt16) : (x == y) = (x.toBitVec == y.toBitVec) := rfl
theorem beq_uint32 (x y : UInt32) : (x == y) = (x.toBitVec == y.toBitVec) := rfl
theorem beq_uint64 (x y : UInt64) : (x == y) = (x.toBitVec == y.toBitVec) := rfl

end VCGen

end AsmExternal

namespace AsmExternal.VCGen

/-- Run `x`; if it fails, or logs an error, report `msg` above the underlying error. -/
meta def withMsg {β : Type} (msg : MessageData) (x : TacticM β) : TacticM β := do
  try Term.withoutErrToSorry x
  catch e => throwError "asm_vcgen: {msg}\n\n{e.toMessageData}"

/-- The names and types of the prototype's arguments, from the binders of its type. Unnamed
binders become `x1`, `x2`, …. -/
meta def argBinders (f : Expr) : MetaM (Array (Name × Expr)) := do
  forallTelescopeReducing (← inferType f) fun xs _ => do
    let mut out := #[]
    for x in xs, i in [0:xs.size] do
      let n ← x.fvarId!.getUserName
      let n := if n.hasMacroScopes || n.isAnonymous then Name.mkSimple s!"x{i+1}" else n
      out := out.push (n, ← instantiateMVars (← inferType x))
    return out

/-- Run Kraken's `kstep` on `g` in `sym` mode, and return the goals it leaves.

This is `sym => kstep` without the requirement that `sym` close the goal. -/
meta def runKStep (g : MVarId) : TacticM (List MVarId) := g.withContext do
  let params ← mkGrindParams {} false #[] g (identity := `sym)
  let (gs, _) ← Grind.GrindTacticM.runAtGoal g params (sym := true) do
    -- `grind` closes a goal with contradictory hypotheses (an infeasible branch) on entry.
    if (← get).goals.isEmpty then return []
    Grind.evalGrindTactic (← `(grind| kstep))
    Grind.pruneSolvedGoals
    return (← get).goals.map (·.mvarId)
  return gs

/-- The name of the `n`th branch hypothesis, `hbₙ`. -/
meta def branchHypName (n : Nat) : Name := Name.mkSimple s!"hb{n.toSubscriptString}"

/-- The largest number of `if`s `asm_vcgen` splits; a routine with more is most likely a loop. -/
meta def maxBranches : Nat := 64

/-- The instruction index that a side of a branch continues at, if it is a literal. -/
meta def branchTarget? (side : Expr) : Option Nat := do
  let e ← side.find? (·.isAppOfArity ``Kraken.Executable.addrOf 4)
  let n := e.appArg!
  n.nat? <|> n.rawNatLit?

/-- Symbolically execute from `g` to every `ret`. `branches` numbers the branch hypotheses;
`visited` holds the branch targets taken on the way to `g`, to detect loops. -/
meta partial def stepAll (g : MVarId) (branches : IO.Ref Nat) (visited : List Nat := []) :
    TacticM (List MVarId) := do
  let gs ← runKStep g
  let mut out := #[]
  for g in gs do
    let ty ← instantiateMVars (← g.getType)
    if ty.isAppOfArity ``Kraken.Effects.All 3 && (ty.getArg! 2).isAppOfArity ``ite 5 then
      let c := (ty.getArg! 2).getArg! 1
      setGoals [g]
      -- A condition that `kstep` has already decided leaves one side only.
      if c.isConstOf ``False then
        evalTactic (← `(tactic| refine AsmExternal.VCGen.all_ite_false ?_))
        out := out ++ (← stepAll (← getMainGoal) branches visited)
        continue
      if c.isConstOf ``True then
        evalTactic (← `(tactic| refine AsmExternal.VCGen.all_ite_true ?_))
        out := out ++ (← stepAll (← getMainGoal) branches visited)
        continue
      let n := (← branches.get) + 1
      if n > maxBranches then
        throwError "asm_vcgen: more than {maxBranches} branches; asm_vcgen does not handle loops"
      branches.set n
      let h := mkIdent (branchHypName n)
      evalTactic (← `(tactic| refine AsmExternal.VCGen.all_ite (fun $h:ident => ?_)
        (fun $h:ident => ?_)))
      let ite := ty.getArg! 2
      for g' in ← getGoals, side in [ite.getArg! 3, ite.getArg! 4] do
        let visited ← match branchTarget? side with
          | some i =>
            if visited.contains i then
              throwError "asm_vcgen: the routine has a loop (a path reaches instruction {i} \
                twice). asm_vcgen handles routines without loops"
            pure (i :: visited)
          | none => pure visited
        out := out ++ (← stepAll g' branches visited)
    else
      out := out.push g
  return out.toList

/-- The register that the argument hypothesis `h` is about. -/
meta def argReg? (h : FVarId) : MetaM (Option Expr) := do
  let ty ← instantiateMVars (← h.getType)
  let some (_, lhs, _) := ty.eq? | return none
  return lhs.find? fun e => e.isAppOfArity ``Reg64s.rdi 1 ||
    e.isAppOfArity ``Reg64s.rsi 1 || e.isAppOfArity ``Reg64s.rdx 1 ||
    e.isAppOfArity ``Reg64s.rcx 1 || e.isAppOfArity ``Reg64s.r8 1 ||
    e.isAppOfArity ``Reg64s.r9 1

/-- The frame of one path: `Eventually.done`, then the return address, `rsp`, the direction flag,
the callee-saved registers and memory. Leaves the functional goal. -/
meta def frame (g : MVarId) : TacticM MVarId := do
  setGoals [g]
  let ty ← instantiateMVars (← g.getType)
  unless ty.isAppOf ``Eventually do
    throwError "asm_vcgen: symbolic execution left a side condition it could not prove, most \
      likely from a memory access. asm_vcgen handles routines whose only memory access is the \
      `ret`. The side condition:{indentExpr ty}"
  let (hdf, hmem) := (mkIdent `h_df, mkIdent `h_mem)
  withMsg m!"symbolic execution stopped before the `ret`. asm_vcgen handles leaf routines that \
      Kraken's `kstep` runs to completion: no loops, calls, or memory accesses. The goal where \
      it stopped:{indentExpr (← g.getType)}" do
    evalTactic (← `(tactic| refine Eventually.done _ ?_))
    evalTactic (← `(tactic| refine ⟨?_, ⟨?_, ?_, ?_, ?_⟩, ?_⟩))
  let [ret, rsp, df, saved, mem, fn] ← getGoals
    | throwError "asm_vcgen: internal error: unexpected shape of `SysV.Ret`"
  let run (g : MVarId) (msg : MessageData) (tac : TSyntax `tactic) : TacticM Unit := do
    setGoals [g]
    withMsg msg do
      evalTactic tac
      unless (← getGoals).isEmpty do throwError "goals remain"
  run ret m!"could not show that the routine returns to its return address"
    (← `(tactic| rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]))
  run rsp m!"could not show that `rsp` is restored"
    (← `(tactic| simp (config := { zetaDelta := true })))
  run df m!"could not show that the direction flag is clear"
    (← `(tactic| first | exact $hdf:ident | simp (config := { zetaDelta := true }) [$hdf:ident]))
  run saved m!"could not show that the callee-saved registers (rbx, rbp, r12-r15) are preserved"
    (← `(tactic| first
        | exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        | simp (config := { zetaDelta := true })))
  run mem m!"could not show that the caller's memory is unchanged. asm_vcgen handles routines \
      that do not write memory"
    (← `(tactic| exact Owned.intro $hmem:ident (Int.toBytes_length _ _)))
  return fn

end AsmExternal.VCGen

/-- Rewrites that inline Kraken's address arithmetic and put register reads in the form
`r.toBitVec` or `r.toBitVec.setWidth n`. -/
syntax "asm_vcgen_norm" (Lean.Parser.Tactic.location)? : tactic

macro_rules
  | `(tactic| asm_vcgen_norm $[$loc]?) =>
    `(tactic| simp (config := { zetaDelta := true, failIfUnchanged := false }) only
        [Nat.shiftRight_zero, AsmExternal.VCGen.ofNat_toNat_uint64, BitVec.ofNat_toNat,
         BitVec.setWidth_eq, BitVec.ofInt_toInt, Int.mul_one, Int64.toInt_zero, BitVec.ofInt_ofNat,
         BitVec.ofNat_eq_ofNat, BitVec.add_zero, BitVec.unsigned, BitVec.zero_eq,
         Int.natCast_one, BitVec.and_self, BitVec.or_self, AsmExternal.VCGen.ofNat_toNat_bool,
         AsmExternal.VCGen.borrow_eq, decide_eq_true_eq, Bool.not_eq_true', Bool.not_eq_true,
         Bool.not_eq_false, beq_iff_eq, bne_iff_ne, beq_eq_false_iff_ne, ne_eq, Bool.not_not]
        $[$loc]?)

namespace AsmExternal.VCGen

/-- The functional goal of one path, with its argument names and types. -/
meta def functional (g : MVarId) (args : Array (Name × Expr)) : TacticM (List MVarId) := do
  setGoals [g]
  let branchHyps ← g.withContext do
    return (← getLCtx).foldl (init := #[]) fun acc d =>
      if (List.range (maxBranches + 1)).any (branchHypName · == d.userName) then acc.push d.userName
      else acc
  evalTactic (← `(tactic|
    simp (config := { zetaDelta := true }) only [argRegs, spec_arg, spec_ret]))
  evalTactic (← `(tactic| asm_vcgen_norm))
  let mut keep : Array Name := #[]
  for (n, α) in args do
    let x := mkIdent n
    let hn := n.appendBefore "h"
    let hx := mkIdent hn
    evalTactic (← `(tactic| intro $x:ident $hx:ident))
    if α.isConstOf ``UInt64 then
      evalTactic (← `(tactic| rw [holds_uint64] at $hx:ident))
    else if α.isConstOf ``USize then
      evalTactic (← `(tactic| rw [holds_usize] at $hx:ident))
    else
      evalTactic (← `(tactic|
        simp only [holds_iff_setWidth, SysVScalar.width, SysVScalar.encode] at $hx:ident))
    evalTactic (← `(tactic| try simp only [$hx:ident]))
    keep := keep.push n
    let g ← getMainGoal
    let used ← g.withContext do
      let some reg ← argReg? (← getLocalDeclFromUserName hn).fvarId | return true
      return ((← instantiateMVars (← g.getType)).find? (· == reg)).isSome
    if used then keep := keep.push hn
  -- The branch conditions, in terms of the arguments. `simp` closes the goal if a condition
  -- becomes `False` (an infeasible path).
  for h in branchHyps do
    let hid := mkIdent h
    evalTactic (← `(tactic| asm_vcgen_norm at $hid:ident))
    if (← getGoals).isEmpty then return []
    for (n, _) in args do
      let hx := mkIdent (n.appendBefore "h")
      evalTactic (← `(tactic| try simp only [$hx:ident] at $hid:ident))
      if (← getGoals).isEmpty then return []
    keep := keep.push h
  evalTactic (← `(tactic|
    simp only [holds_iff_setWidth, SysVScalar.width, SysVScalar.encode, BitVec.setWidth_eq,
      AsmExternal.VCGen.toUInt8_toBitVec_inj,
      AsmExternal.VCGen.setWidth_replaceLow_8, AsmExternal.VCGen.setWidth_replaceLow_16,
      AsmExternal.VCGen.setWidth_replaceLow_32]))
  -- Clear the machine state where the goal no longer needs it.
  let g ← getMainGoal
  g.setTag .anonymous
  g.withContext do
    let mut g := g
    for d in (← getLCtx).decls.toArray.reverse do
      if let some d := d then
        unless d.isImplementationDetail || keep.contains d.userName do
          g ← g.tryClear d.fvarId
    return [g]

/-- The heartbeat budget (in thousands, as for `maxHeartbeats`) of each closing attempt. A goal
that `simp` cannot close quickly is left to the user. -/
meta def closeBudget : Nat := 5000

/-- Run `tac` on `g` within `closeBudget`. Returns whether it closed `g`; if not, the state is
unchanged. -/
meta def closesWithin (g : MVarId) (tac : TSyntax `tactic) : TacticM Bool := do
  let s ← saveState
  setGoals [g]
  let ok ← try
      withCurrHeartbeats <|
        withTheReader Core.Context (fun c => { c with maxHeartbeats := closeBudget * 1000 }) <|
          tryCatchRuntimeEx
            (do Term.withoutErrToSorry (evalTactic tac); return (← getGoals).isEmpty)
            (fun _ => return false)
    catch _ => pure false
  unless ok do s.restore
  return ok

/-- Try to close the functional goal `g` with `simp` (unfolding the prototype `f`, if it is a
constant), with `simp_all` and the comparison lemmas of the fixed-width types, or with `decide`. -/
meta def tryClose (g : MVarId) (f : Expr) : TacticM (List MVarId) := do
  let unfold : Array Ident := match f.getAppFn.constName? with
    | some n => #[mkIdent n]
    | none => #[]
  let tacs := #[
    ← `(tactic| (simp [$[$unfold:ident],*, BitVec.add_comm, BitVec.mul_comm, BitVec.and_comm,
        BitVec.or_comm, BitVec.xor_comm]; done)),
    ← `(tactic| (simp_all [$[$unfold:ident],*, ← UInt64.toBitVec_inj, ← UInt32.toBitVec_inj,
        ← UInt16.toBitVec_inj, ← UInt8.toBitVec_inj, apply_ite UInt64.toBitVec,
        apply_ite UInt32.toBitVec, apply_ite UInt16.toBitVec, apply_ite UInt8.toBitVec,
        UInt64.lt_iff_toBitVec_lt, UInt64.le_iff_toBitVec_le, UInt32.lt_iff_toBitVec_lt,
        UInt32.le_iff_toBitVec_le, UInt16.lt_iff_toBitVec_lt, UInt16.le_iff_toBitVec_le,
        UInt8.lt_iff_toBitVec_lt, UInt8.le_iff_toBitVec_le, AsmExternal.VCGen.beq_uint8,
        AsmExternal.VCGen.beq_uint16, AsmExternal.VCGen.beq_uint32,
        AsmExternal.VCGen.beq_uint64]; done)),
    ← `(tactic| decide)]
  for tac in tacs do
    if ← closesWithin g tac then return []
  return [g]

end AsmExternal.VCGen

/-- `asm_vcgen` proves a goal `Implements prog entry f` up to its functional content.

It applies `Implements.intro`, runs Kraken's `kstep` from the entry to the `ret`, splitting at
each branch, and discharges the calling convention on every path: the return address, `rsp`, the
direction flag, the callee-saved registers (`rbx`, `rbp`, `r12`–`r15`) and the caller's memory.
It then introduces the prototype's arguments under the names of its binders, replaces each
argument register by its argument, and states what remains as an equation in `BitVec`: the
computed `rax` on the left, `f` applied to the arguments on the right. For a `UInt64` result the
goal is `e = (f x).toBitVec`. A branch condition is a hypothesis `hb₁`, `hb₂`, ….

If `simp` (unfolding `f`), `simp_all` or `decide` closes an equation quickly, `asm_vcgen` closes
it. Otherwise the equation is left for `grind`, `bv_omega` or a short `simp` proof.

`asm_vcgen` handles leaf routines that make no memory access other than the `ret`, with the stack
budget of the goal (`Implements prog entry f` has budget `0`; `Implements (stack := n) …` is
accepted for a routine that does not use its reservation). -/
syntax (name := asmVcgen) "asm_vcgen" : tactic

open AsmExternal AsmExternal.VCGen in
elab_rules : tactic
  | `(tactic| asm_vcgen) => do
    let g ← getMainGoal
    let ty ← g.withContext do whnfR (← instantiateMVars (← g.getType))
    unless ty.isAppOfArity ``Implements 6 do
      throwError "asm_vcgen: the goal must be `Implements prog entry f`, but it is{indentExpr ty}"
    let f := ty.getArg! 4
    let args ← g.withContext <| argBinders f
    let (t, hdf, hmem) := (mkIdent `t, mkIdent `h_df, mkIdent `h_mem)
    -- 1. The entry state.
    withMsg m!"the entry label is not a label of the program, or the stack budget is above \
        `maxStack`" do
      evalTactic (← `(tactic| refine Implements.intro (spec := fun R ra => ?_)))
    evalTactic (← `(tactic|
      (rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? rfl]
       rintro $t:ident ⟨-, $hdf:ident, $hmem:ident⟩)))
    -- 2. Symbolic execution, to every `ret`.
    let paths ← tryCatchRuntimeEx (stepAll (← getMainGoal) (← IO.mkRef 0)) fun e => do
      if e.isRuntime then
        throwError "asm_vcgen: symbolic execution ran out of resources ({e.toMessageData}). \
          asm_vcgen does not handle loops; a long straight-line routine may need a larger \
          `maxHeartbeats`."
      throw e
    -- 3. The frame, on every path.
    let fns ← paths.mapM frame
    -- 4. The functional goals.
    let mut out := #[]
    for g in fns do
      for g' in ← functional g args do
        out := out ++ (← tryClose g' f)
    setGoals out.toList
