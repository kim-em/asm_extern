/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExternal.Spec
public import Kraken.Tactics
public import Kraken.X64.Sep
public import AsmExternal.ABI.FloatStep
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

For a goal `ImplementsFloat prog entry f` (`docs/floats.md`), the steps are the same, with the
routine's constants in the frame (`h_consts`), and with loads from memory. At an SSE load
(`movss`/`movsd`/`movd` from memory), where `kstep` stops, `asm_vcgen` rewrites it with
`FloatStep.load_consts`, which reads the bytes at the load's offset from the start of the
constants. At an integer `mov` from memory, `kstep` applies its own load lemma and stops at its
premise, the bytes at the address, which `asm_vcgen` proves with `FloatStep.consts_slice`. In
both cases the side condition, that the access lies inside the constants, is the bounds goal of
the load: `asm_vcgen` normalizes it to arithmetic on the registers that form the
address, tries `omega` and `bv_omega`, and leaves it, tagged `bound`, if they do not close it. The
functional goal of a `Float32` result is an equation on the low 32 bits of `xmm0`.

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

/-- A register holds an `Int64` exactly when it is its bits. -/
theorem holds_int64_eq (r : UInt64) (x : Int64) : Holds r x ↔ r = x.toUInt64 := by
  show r.toBitVec.setWidth 64 = x.toBitVec ↔ _
  rw [BitVec.setWidth_eq, ← Int64.toBitVec_toUInt64, UInt64.toBitVec_inj]

/-- A register holds an `ISize` exactly when it is its sign extension. -/
theorem holds_isize (r : UInt64) (x : ISize) : Holds r x ↔ r = x.toInt64.toUInt64 := by
  show r.toBitVec.setWidth 64 = x.toInt64.toBitVec ↔ _
  rw [BitVec.setWidth_eq, ← Int64.toBitVec_toUInt64, UInt64.toBitVec_inj]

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

/-- Run `x`; if it fails, or logs an error, report `msg` above the underlying error. -/
meta def withMsg {β : Type} (msg : MessageData) (x : TacticM β) : TacticM β := do
  try Term.withoutErrToSorry x
  catch e => throwError "asm_vcgen: {msg}\n\n{e.toMessageData}"

/-- The names of the prototype's arguments, from the binders of its type, their types, whether
each is a proof (an erased `Prop` argument), and whether it is an enumeration (an inductive type,
other than `Bool`, whose constructors have no relevant fields), on which `tryClose` may case
split. Unnamed binders become `x1`, `x2`, …. -/
meta def argBinders (f : Expr) : MetaM (Array (Name × Expr × Bool × Bool)) := do
  forallTelescopeReducing (← inferType f) fun xs _ => do
    let mut out := #[]
    for x in xs, i in [0:xs.size] do
      let n ← x.fvarId!.getUserName
      let n := if n.hasMacroScopes || n.isAnonymous then Name.mkSimple s!"x{i+1}" else n
      let α ← instantiateMVars (← inferType x)
      let ty ← whnfR α
      let enum ← match ty with
        | .const c [] =>
          if c == ``Bool then pure false
          else match (← getEnv).find? c with
            | some (.inductInfo info) =>
              pure (info.numParams == 0 && info.numIndices == 0 && info.ctors.length ≥ 2 &&
                (← info.ctors.allM fun c => do
                  forallTelescopeReducing (← getConstInfoCtor c).type fun ys _ =>
                    ys.allM fun y => do isProp (← inferType y)))
            | _ => pure false
        | _ => pure false
      out := out.push (n, α, ← isProp ty, enum)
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

/-- The subterms `x &&& m` of `e` in a `BitVec` type. -/
meta partial def andTerms (e : Expr) : Array Expr :=
  go e #[]
where
  go (e : Expr) (acc : Array Expr) : Array Expr :=
    let acc := if e.isAppOfArity ``HAnd.hAnd 6 && (e.getArg! 0).isAppOf ``BitVec then
      acc.push e else acc
    match e with
    | .app f a => go a (go f acc)
    | .lam _ t b _ | .forallE _ t b _ => go b (go t acc)
    | .letE _ t v b _ => go b (go v (go t acc))
    | .mdata _ b | .proj _ _ b => go b acc
    | _ => acc

/-- Replace the bit widths that `kstep` leaves as matcher applications on the address size (in
the instances of `BitVec` arithmetic, which `simp` does not rewrite) by their literals, so that
the `BitVec` lemmas apply. -/
meta def normWidths (g : MVarId) : MetaM MVarId := g.withContext do
  let ty ← instantiateMVars (← g.getType)
  let ty' ← Meta.transform ty (pre := fun e => do
    if let some n := e.getAppFn.constName? then
      if (← Meta.isMatcher n) then
        if (← whnfR (← inferType e)).isConstOf ``Nat then
          let e' ← whnfD e
          if let some n := e'.nat? <|> e'.rawNatLit? then return .done (mkNatLit n)
    return .continue)
  if ty == ty' then return g
  g.replaceTargetDefEq ty'

/-- Rewrite each `label! L` of the main goal to the address of its index, as `kstep` does. -/
meta partial def resolveLabels : TacticM Unit := do
  let g ← getMainGoal
  let ty ← g.withContext do instantiateMVars (← g.getType)
  let some app := ty.find? (fun e =>
      e.isAppOfArity ``Kraken.Labels.label! 2 &&
      (e.getArg! 0).isAppOfArity ``Kraken.Executable.labels 3 &&
      ((e.getArg! 0).getArg! 2).isAppOfArity ``Kraken.Layout.apply 4 &&
      !(e.getArg! 1).hasLooseBVars)
    | return
  let lbl := app.getArg! 1
  let_expr Kraken.Layout.apply instrType constType p l := (app.getArg! 0).getArg! 2 | return
  g.withContext do
    let isLabelPred ← mkAppOptM ``Kraken.Directive.isLabel #[instrType, constType, lbl]
    let findIdx ← mkAppM ``List.findIdx? #[isLabelPred, p]
    let r ← whnfD findIdx
    unless r.isAppOfArity ``Option.some 2 do return
    let k ← reduce (r.getArg! 1)
    let some k := k.nat? <|> k.rawNatLit? | return
    let someK ← mkAppM ``Option.some #[mkNatLit k]
    let hk ← mkExpectedTypeHint (← mkEqRefl someK) (← mkEq findIdx someK)
    let heq ← mkAppOptM ``Kraken.label?_eq_some_addrOf
      #[instrType, constType, p, l, lbl, mkNatLit k, hk]
    let heq ← mkAppM ``Kraken.Labels.label!_of_label? #[heq]
    let r ← g.rewrite ty heq false
    replaceMainGoal ((← g.replaceTargetEq r.eNew r.eqProof) :: r.mvarIds)
  resolveLabels

/-- Normalize the address arithmetic of a load in the main goal: the form `asm_vcgen_norm` gives,
`L(%rip)` as `L`, and the offset from the start of the constants. -/
meta def normAddr : TacticM Unit := do
  evalTactic (← `(tactic| simp (config := { failIfUnchanged := false }) only
    [AddrExpr.interp, ConstExpr.interp!, BitVec.toAddressSize, BitVec.signed, Width.bits,
     BitVec.ofInt_add, Int.add_zero]))
  resolveLabels
  setGoals [← normWidths (← getMainGoal)]
  evalTactic (← `(tactic| asm_vcgen_norm))
  evalTactic (← `(tactic| simp (config := { failIfUnchanged := false }) only
    [AsmExternal.FloatStep.ofInt_int64, Int64.toBitVec_ofNat, AsmExternal.FloatStep.ofInt_toInt_mul,
     Int64.toBitVec_zero, BitVec.add_zero]))
  evalTactic (← `(tactic| simp (config := { failIfUnchanged := false }) only
    [AsmExternal.FloatStep.rip_base, AsmExternal.FloatStep.add_sub_base',
     AsmExternal.FloatStep.add_sub_base, BitVec.sub_self]))

/-- The bounds goal of a load, normalized: the offset of the address from the start of the
constants, plus the access width, at most the number of data bytes. Tries `omega` and
`bv_omega`; returns the goal if they do not close it. -/
meta def boundGoal (g : MVarId) : TacticM (List MVarId) := do
  setGoals [g]
  normAddr
  evalTactic (← `(tactic| simp (config := { failIfUnchanged := false }) only
    [Width.bytes, List.length_cons, List.length_nil, Nat.zero_add]))
  evalTactic (← `(tactic| asm_vcgen_norm))
  evalTactic (← `(tactic| simp (config := { failIfUnchanged := false }) only [Nat.reduceAdd]))
  let gs ← getGoals
  let mut out := []
  for g in gs do
    -- A masked index: `(x &&& m).toNat ≤ m.toNat`, for `omega`.
    let g ← g.withContext do
      let ty ← instantiateMVars (← g.getType)
      let mut g := g
      let mut seen : Array Expr := #[]
      for e in andTerms ty do
        if seen.contains e then continue
        seen := seen.push e
        let pf ← mkAppM ``AsmExternal.FloatStep.toNat_and_le_right #[e.getArg! 4, e.getArg! 5]
        let (_, g') ← (← g.assert `h_and (← inferType pf) pf).intro1P
        g := g'
      return g
    unless (← closesWithin' g (← `(tactic| omega))) do
      unless (← closesWithin' g (← `(tactic| bv_omega))) do
        g.setTag `bound
        out := out ++ [g]
  return out
where
  closesWithin' (g : MVarId) (tac : TSyntax `tactic) : TacticM Bool := do
    let s ← saveState
    setGoals [g]
    let ok ← try
        withCurrHeartbeats <|
          withTheReader Core.Context (fun c => { c with maxHeartbeats := 2000 * 1000 }) <|
            tryCatchRuntimeEx
              (do Term.withoutErrToSorry (evalTactic tac); return (← getGoals).isEmpty)
              (fun _ => return false)
      catch _ => pure false
    unless ok do s.restore
    return ok

/-- At a load that `kstep` stops at, rewrite it with `load_consts` against `h_consts`. Returns
the goal to continue from and the bounds goals left, or `none` if `g` is not at a load. -/
meta def loadStep (g : MVarId) : TacticM (Option (MVarId × List MVarId)) := do
  let ty ← instantiateMVars (← g.getType)
  unless ty.isAppOfArity ``Kraken.Effects.All 3 do return none
  let e := ty.getArg! 2
  let isMov := e.isAppOf ``MachineData.movScalar
  unless isMov || e.isAppOf ``MachineData.load do return none
  unless (← g.withContext do return ((← getLCtx).findFromUserName? `h_consts).isSome) do
    return none
  setGoals [g]
  withMsg m!"could not rewrite a load from memory with the routine's constants. asm_vcgen \
      handles loads from the constants, at `L(%rip)` or at `disp(%base,%index,scale)`. The goal:\
      {indentExpr ty}" do
    if isMov then evalTactic (← `(tactic| rw [AsmExternal.FloatStep.movScalar_mem]))
    evalTactic (← `(tactic| first
      | rw [AsmExternal.FloatStep.addr_base_index]
      | rw [AsmExternal.FloatStep.addr_base]
      | skip))
    evalTactic (← `(tactic| simp (config := { failIfUnchanged := false }) only
      [Reg64s.get64, AsmExternal.FloatStep.lea_rip, Int64.toBitVec_zero, BitVec.add_zero]))
    let hc := mkIdent `h_consts
    evalTactic (← `(tactic| rw [AsmExternal.FloatStep.load_consts (h_mem := $hc:ident) (hm := ?_)
      (h_len := ?_) (h_in := ?_)]))
  let main :: hm :: hlen :: bound :: rest ← getGoals
    | throwError "asm_vcgen: internal error: unexpected goals after `load_consts`"
  setGoals [hm]
  evalTactic (← `(tactic| rfl))
  setGoals [hlen]
  evalTactic (← `(tactic| simp only [List.length_cons, List.length_nil]; omega))
  setGoals [main]
  normAddr
  let main ← getMainGoal
  let bounds ← boundGoal bound
  return some (main, bounds ++ rest)

/-- At an integer load from the constants, `kstep` applies its load lemma and stops at its
premises: the bytes at the address (a goal `(Eq (?bs.At addr) ⋆ ?R) m`) and their number. This
discharges them from `h_consts` with `consts_slice`. Returns the goal to continue from and the
bounds goals left, or `none` if `gs` is not of this form. -/
meta def intLoad (gs : List MVarId) : TacticM (Option (MVarId × List MVarId)) := do
  let gs ← gs.filterM fun g => return !(← g.isAssigned)
  let mut sep? := none
  let mut len? := none
  let mut main? := none
  for g in gs do
    let ty ← instantiateMVars (← g.getType)
    if ty.getAppFn.isConstOf ``Std.ExtHashMap.sep && ty.hasExprMVar then sep? := some g
    else if let some (_, l, _) := ty.eq? then
      if l.isAppOf ``List.length && l.hasExprMVar then len? := some g
    else if ty.isAppOfArity ``Kraken.Effects.All 3 then main? := some g
  let (some sep, some len, some main) := (sep?, len?, main?) | return none
  unless (← main.withContext do return ((← getLCtx).findFromUserName? `h_consts).isSome) do
    return none
  let some hc ← main.withContext do return (← getLCtx).findFromUserName? `h_consts
    | return none
  let (lem, xs, ok) ← sep.withContext do
    let lem ← mkConstWithFreshMVarLevels ``AsmExternal.FloatStep.consts_slice
    let (xs, _, concl) ← forallMetaTelescopeReducing (← inferType lem)
    let ok ← isDefEq xs[4]! hc.toExpr
    return (lem, xs, ok && (← isDefEq concl (← sep.getType)))
  unless ok do
    throwError "asm_vcgen: could not frame an integer load from memory with the routine's \
      constants. The goal:{indentExpr (← instantiateMVars (← sep.getType))}"
  sep.assign (mkAppN lem xs)
  let hlen := xs[5]!.mvarId!
  setGoals [hlen]
  evalTactic (← `(tactic| (simp only [List.length_cons, List.length_nil]; omega)))
  let hin := xs[8]!.mvarId!
  let ok ← len.withContext do
    let pf ← mkAppM ``AsmExternal.FloatStep.slice_length #[.mvar hin]
    if ← isDefEq (← inferType pf) (← len.getType) then len.assign pf; return true
    return false
  unless ok do throwError "asm_vcgen: internal error: the length of a load"
  setGoals [main]
  normAddr
  let main ← getMainGoal
  let bounds ← boundGoal hin
  return some (main, bounds)

/-- Symbolically execute from `g` to every `ret`. `branches` numbers the branch hypotheses;
`visited` holds the branch targets taken on the way to `g`, to detect loops. Bounds goals of
loads are added to `bounds`. -/
meta partial def stepAll (g : MVarId) (branches : IO.Ref Nat) (bounds : IO.Ref (Array MVarId))
    (visited : List Nat := []) : TacticM (List MVarId) := do
  let gs ← runKStep g
  if let some (g', bs) ← intLoad gs then
    bounds.modify (· ++ bs.toArray)
    return ← stepAll g' branches bounds visited
  let mut out := #[]
  for g in gs do
    let ty ← instantiateMVars (← g.getType)
    if let some (g', bs) ← loadStep g then
      bounds.modify (· ++ bs.toArray)
      out := out ++ (← stepAll g' branches bounds visited)
      continue
    if ty.isAppOfArity ``Kraken.Effects.All 3 && (ty.getArg! 2).isAppOfArity ``ite 5 then
      let c := (ty.getArg! 2).getArg! 1
      setGoals [g]
      -- A condition that `kstep` has already decided leaves one side only.
      if c.isConstOf ``False then
        evalTactic (← `(tactic| refine AsmExternal.VCGen.all_ite_false ?_))
        out := out ++ (← stepAll (← getMainGoal) branches bounds visited)
        continue
      if c.isConstOf ``True then
        evalTactic (← `(tactic| refine AsmExternal.VCGen.all_ite_true ?_))
        out := out ++ (← stepAll (← getMainGoal) branches bounds visited)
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
        out := out ++ (← stepAll g' branches bounds visited)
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
      likely from a memory access. asm_vcgen handles routines whose only memory accesses are the \
      `ret` and, in the float profile, loads from the routine's constants. The side condition:{indentExpr ty}"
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


/-- The functional goal of one path, with its argument names and types. -/
meta def functional (g : MVarId) (args : Array (Name × Expr × Bool × Bool)) :
    TacticM (List MVarId) := do
  setGoals [g]
  let branchHyps ← g.withContext do
    return (← getLCtx).foldl (init := #[]) fun acc d =>
      if (List.range (maxBranches + 1)).any (branchHypName · == d.userName) then acc.push d.userName
      else acc
  evalTactic (← `(tactic|
    simp (config := { zetaDelta := true }) only [argRegs, spec_arg, spec_pi, spec_prop,
      spec_ret]))
  evalTactic (← `(tactic| asm_vcgen_norm))
  -- A narrow read of a narrow write: `(r.setWidth 32).setWidth 16` is `r.setWidth 16`.
  evalTactic (← `(tactic|
    simp (config := { failIfUnchanged := false }) (disch := decide) only
      [BitVec.setWidth_setWidth_of_le]))
  let mut keep : Array Name := #[]
  for (n, _, erased, _) in args do
    let x := mkIdent n
    if erased then
      -- A `Prop` argument: no register, only the hypothesis.
      evalTactic (← `(tactic| intro $x:ident))
      keep := keep.push n
      continue
    let hn := n.appendBefore "h"
    let hx := mkIdent hn
    evalTactic (← `(tactic| intro $x:ident $hx:ident))
    -- A structure is held as its field; a 64-bit type gives an equation for the register, and a
    -- narrower one an equation for its low bits.
    evalTactic (← `(tactic| try simp only [holds_subtype, holds_ofField] at $hx:ident))
    evalTactic (← `(tactic| first
      | rw [holds_uint64] at $hx:ident
      | rw [holds_usize] at $hx:ident
      | rw [holds_int64_eq] at $hx:ident
      | rw [holds_isize] at $hx:ident
      | simp only [holds_iff_setWidth, SysVScalar.width, SysVScalar.encode] at $hx:ident))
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
    for (n, _, _, _) in args do
      let hx := mkIdent (n.appendBefore "h")
      evalTactic (← `(tactic| try simp only [$hx:ident] at $hid:ident))
      if (← getGoals).isEmpty then return []
    keep := keep.push h
  evalTactic (← `(tactic|
    simp only [spec_ret, holds_subtype, holds_ofField, holds_iff_setWidth, SysVScalar.width,
      SysVScalar.encode, BitVec.setWidth_eq, AsmExternal.VCGen.toUInt8_toBitVec_inj,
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

/-- The functional goal of one path of a float-profile routine (`ImplementsFloat`): the
arguments introduced under their names, register reads put in the form `asm_vcgen_norm` gives,
and the result's low bits of `xmm0` (or `rax`) on the left. -/
meta def functionalF (g : MVarId) (args : Array (Name × Expr × Bool × Bool)) :
    TacticM (List MVarId) := do
  setGoals [g]
  evalTactic (← `(tactic|
    simp (config := { zetaDelta := true }) only [SysVFnF.Spec, entryArgs, xmmOf, HoldsOut,
      SysVSSE.encode, SysVSSE.width, List.map, argRegs, holds_iff_setWidth, SysVScalar.width,
      SysVScalar.encode]))
  let mut hyps : Array Ident := #[]
  for (n, α, erased, _) in args do
    let x := mkIdent n
    if erased then
      evalTactic (← `(tactic| intro $x:ident))
      continue
    let hx := mkIdent (n.appendBefore "h")
    evalTactic (← `(tactic| intro $x:ident $hx:ident))
    if α.isConstOf ``UInt64 then
      evalTactic (← `(tactic| rw [holds_uint64] at $hx:ident))
    else
      evalTactic (← `(tactic| simp (config := { failIfUnchanged := false }) only [Holds, HoldsIn,
        SysVScalar.width, SysVScalar.encode, SysVSSE.width, SysVSSE.decode] at $hx:ident))
    hyps := hyps.push hx
  evalTactic (← `(tactic| simp (config := { zetaDelta := true, failIfUnchanged := false }) only
    [AsmExternal.FloatStep.get512_set512_self, AsmExternal.FloatStep.low_replaceLow,
     AsmExternal.FloatStep.low_replaceLow64]))
  evalTactic (← `(tactic| simp (config := { failIfUnchanged := false }) (disch := decide) only
    [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_setWidth_of_le,
     BitVec.setWidth_eq]))
  for hx in hyps do
    evalTactic (← `(tactic| try simp only [$hx:ident]))
  evalTactic (← `(tactic| asm_vcgen_norm))
  let g ← getMainGoal
  g.setTag .anonymous
  return [g]

/-- The bytes of the constants of `prog` and the index of its first data byte, as literals. -/
meta def constLiterals (prog : Expr) : MetaM (Expr × Expr) := do
  let len ← reduce (← mkAppM ``List.length #[← mkAppM ``FloatProfile.code #[prog]])
  let some _ := len.nat? <|> len.rawNatLit? |
    throwError "asm_vcgen: could not evaluate the length of the code of{indentExpr prog}"
  let eq ← inferType (mkApp (mkConst ``AsmExternal.FloatStep.dataBytes_eq_data) prog)
  let some (_, _, rhs) := eq.eq? | throwError "asm_vcgen: internal error: `dataBytes_eq_data`"
  let rec go (e : Expr) (fuel : Nat) : MetaM (List Expr) := do
    match fuel with
    | 0 => throwError "asm_vcgen: the constants of the program are too long"
    | fuel + 1 =>
      let e ← whnfD e
      if e.isAppOfArity ``List.nil 1 then return []
      unless e.isAppOfArity ``List.cons 3 do
        throwError "asm_vcgen: could not evaluate the constants of the program{indentExpr e}"
      let b ← reduce (← mkAppM ``UInt8.toNat #[e.getArg! 1])
      let some n := b.nat? <|> b.rawNatLit? |
        throwError "asm_vcgen: could not evaluate a byte of the constants{indentExpr b}"
      return (← mkAppOptM ``OfNat.ofNat #[mkConst ``UInt8, mkRawNatLit n, none]) ::
        (← go (e.getArg! 2) fuel)
  let bytes ← go rhs 65536
  return (len, ← mkListLit (mkConst ``UInt8) bytes)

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
meta def tryClose (g : MVarId) (f : Expr) (enums : Array Name) : TacticM (List MVarId) := do
  let unfold : Array Ident := match f.getAppFn.constName? with
    | some n => #[mkIdent n]
    | none => #[]
  let enumIds := enums.map mkIdent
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
  -- With enumeration arguments: one case per constructor.
  let mut tacs := tacs
  unless enums.isEmpty do
    tacs := tacs.push (← `(tactic|
      ($[all_goals cases $enumIds:ident];*
       all_goals first
         | decide
         | (simp [$[$unfold:ident],*]; done)
         | (simp [$[$unfold:ident],*]; decide))))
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

For `ImplementsFloat prog entry f`, the routine's constants are a hypothesis `h_consts` (their
bytes at the address after the code), and each load from memory reads its bytes from there. Its
bounds goal (the offset of the address from the constants, plus the width, at most their length)
is closed by `omega` when it can be, and otherwise left first, tagged `bound`. For a `Float32`
result the functional goal is about the low 32 bits of `xmm0`.

If `simp` (unfolding `f`), `simp_all` or `decide` closes an equation quickly, `asm_vcgen` closes
it. Otherwise the equation is left for `grind`, `bv_omega` or a short `simp` proof.

`asm_vcgen` handles leaf routines that make no memory access other than the `ret` and, for
`ImplementsFloat`, loads from the routine's constants, with the stack budget of the goal
(`Implements prog entry f` has budget `0`; `Implements (stack := n) …` is accepted for a routine
that does not use its reservation). -/
syntax (name := asmVcgen) "asm_vcgen" : tactic

open AsmExternal AsmExternal.VCGen in
elab_rules : tactic
  | `(tactic| asm_vcgen) => do
    let g ← getMainGoal
    let ty ← g.withContext do whnfR (← instantiateMVars (← g.getType))
    let float := ty.isAppOfArity ``ImplementsFloat 6
    unless ty.isAppOfArity ``Implements 6 || float do
      throwError "asm_vcgen: the goal must be `Implements prog entry f` or \
        `ImplementsFloat prog entry f`, but it is{indentExpr ty}"
    let f := ty.getArg! 4
    let args ← g.withContext <| argBinders f
    let (t, hdf, hmem) := (mkIdent `t, mkIdent `h_df, mkIdent `h_mem)
    -- 1. The entry state.
    withMsg m!"the entry label is not a label of the program, or the stack budget is above \
        `maxStack`" do
      if float then
        evalTactic (← `(tactic| refine ImplementsFloat.intro (spec := @fun _ R ra => ?_)))
      else
        evalTactic (← `(tactic| refine Implements.intro (spec := fun R ra => ?_)))
    evalTactic (← `(tactic|
      (rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? rfl]
       rintro $t:ident ⟨-, $hdf:ident, $hmem:ident⟩)))
    if float then
      -- The constants, at a literal address, as the first conjunct of the memory.
      let g ← getMainGoal
      let (len, bytes) ← g.withContext <| constLiterals (ty.getArg! 2)
      let prog ← g.withContext <| Term.exprToSyntax (ty.getArg! 2)
      let entry ← g.withContext <| Term.exprToSyntax (ty.getArg! 3)
      let len ← g.withContext <| Term.exprToSyntax len
      let bytes ← g.withContext <| Term.exprToSyntax bytes
      let hc := mkIdent `h_consts
      withMsg m!"the program is not admitted by the float profile" do
        evalTactic (← `(tactic|
          have $hc:ident := AsmExternal.FloatStep.consts_frame
            (p := $prog) (entry := $entry) (by decide +kernel) $hmem:ident))
      evalTactic (← `(tactic|
        rw [show (FloatProfile.code $prog).length = $len from rfl,
          show dataBytes $prog = $bytes by
            rw [AsmExternal.FloatStep.dataBytes_eq_data]; rfl] at $hc:ident))
    -- 2. Symbolic execution, to every `ret`.
    let bounds ← IO.mkRef #[]
    let paths ← tryCatchRuntimeEx (stepAll (← getMainGoal) (← IO.mkRef 0) bounds) fun e => do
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
      for g' in ← (if float then functionalF g args else functional g args) do
        out := out ++
          (← tryClose g' f (args.filterMap fun (n, _, _, e) => if e then some n else none))
    setGoals ((← bounds.get) ++ out).toList
