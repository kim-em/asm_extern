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
public import AsmExternal.ABI.StackStep
public import AsmExternal.ABI.Object
public import Kraken.SeparationTactics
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

With borrowed object arguments (`docs/objects.md`), the statement is started with
`ImplementsFloat.introObj`, and each object's value is introduced under the binder's name with
the facts that the call's precondition gives about the entry memory. A load from an object is
read from the fact whose bytes hold its address, in the same way, and its bounds goal is tried
with the branch conditions put in terms of the objects' fields.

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

/-! ### Loads from objects -/

theorem obj_slice_ex {bs : List UInt8} {base : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h_mem : m =⋆ Eq (bs.At base) ⋆ R) (h_len : bs.length ≤ 2 ^ 64) {addr o : BitVec 64}
    (ho : addr - base = o) {n : Nat} (h_in : o.toNat + n ≤ bs.length) :
    ∃ R' : Mem 64 → Prop, m =⋆ Eq (((bs.drop o.toNat).take n).At addr) ⋆ R' := by
  subst ho
  exact FloatStep.consts_slice_ex h_mem h_len h_in

/-- The bytes at `addr`, at offset `o` into bytes `bs` that memory holds at `base`: the premise
of `kstep`'s load lemma at an integer load from an object. -/
theorem obj_slice {bs : List UInt8} {base : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h_mem : m =⋆ Eq (bs.At base) ⋆ R) (h_len : bs.length ≤ 2 ^ 64) {addr o : BitVec 64}
    (ho : addr - base = o) {n : Nat} (h_in : o.toNat + n ≤ bs.length) :
    m =⋆ Eq (((bs.drop o.toNat).take n).At addr) ⋆
      Classical.choose (obj_slice_ex h_mem h_len ho h_in) :=
  Classical.choose_spec (obj_slice_ex h_mem h_len ho h_in)

/-- `FloatStep.load_consts` at offset `o` into bytes `bs` that memory holds at `base`: an SSE
load from an object. -/
theorem load_obj (s : MachineData) (addr base : BitVec 64) (w : Width)
    (ret : w.type → MachineData → Effects) (bs : List UInt8) (R : Mem 64 → Prop)
    (m : Mem 64) (h_mem : m =⋆ Eq (bs.At base) ⋆ R) (hm : s.dmem = m)
    (h_len : bs.length ≤ 2 ^ 64) {o : BitVec 64} (ho : addr - base = o)
    (h_in : o.toNat + w.bytes ≤ bs.length) :
    MachineData.load s addr w ret =
      Kraken.require_access require_read_access addr (UInt64.ofNat w.bytes) (fun _ =>
        ret (.ofInt w.bits (Int.ofBytes ((bs.drop o.toNat).take w.bytes))) s) := by
  subst ho
  exact FloatStep.load_consts s addr base w ret bs R m h_mem hm h_len h_in

theorem toBytes_take (n : Nat) (x : Int) : (Int.toBytes n x).take n = Int.toBytes n x :=
  List.take_of_length_le (by rw [Int.toBytes_length]; exact Nat.le_refl _)

/-- A byte read: the byte at the offset, or `0` past the end. -/
theorem ofInt_ofBytes_take_one (bs : List UInt8) :
    BitVec.ofInt 8 (Int.ofBytes (bs.take 1)) = (bs[0]?.getD 0).toBitVec := by
  cases bs with
  | nil => rfl
  | cons b bs =>
    simp only [List.take_succ_cons, List.take_zero, Int.ofBytes_cons, List.getElem?_cons_zero,
      Option.getD_some]
    apply BitVec.eq_of_toNat_eq
    have := b.toNat_lt
    simp only [Int.ofBytes, List.foldr_nil, Int.zero_mul, Int.zero_add, BitVec.toNat_ofInt,
      UInt8.toNat_toBitVec]
    omega

/-- A word field, read back: its value modulo `2 ^ 64`. -/
theorem ofInt_ofBytes_toBytes (x : Int) :
    BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 x)) = BitVec.ofInt 64 x := by
  rw [ofBytes_toBytes, Int.take]
  simp [BitVec.ofInt]

/-- A word of an array of words: the word at the index, or `0` past the end. -/
theorem ofInt_ofBytes_wordBytes (ws : List UInt64) (i : Nat) :
    BitVec.ofInt 64 (Int.ofBytes (((wordBytes ws).drop (8 * i)).take 8)) =
      (ws[i]?.getD 0).toBitVec := by
  by_cases hi : i < ws.length
  · rw [wordBytes_slice ws i hi, ofInt_ofBytes_toBytes, List.getElem?_eq_getElem hi,
      Option.getD_some, BitVec.ofInt_natCast]
    simp
  · rw [List.drop_eq_nil_of_le (by rw [wordBytes_length]; omega),
      List.getElem?_eq_none (by omega)]
    rfl

theorem ofInt_ofBytes_wordBytes_zero (ws : List UInt64) :
    BitVec.ofInt 64 (Int.ofBytes ((wordBytes ws).take 8)) = (ws[0]?.getD 0).toBitVec := by
  simpa using ofInt_ofBytes_wordBytes ws 0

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
      -- A `Prop` or a type argument is erased: no register.
      out := out.push (n, α, (← isProp ty) || ty.isSort, enum)
    return out

/-- Run Kraken's `kstep` on `g` in `sym` mode, and return the goals it leaves.

This is `sym => kstep` without the requirement that `sym` close the goal. -/
meta def runKStep (g : MVarId) : TacticM (List MVarId) := g.withContext do
  -- `kstep` logs the spec lemmas it applies and the separation goals it finds; drop them.
  let msgs := (← getThe Core.State).messages
  try runKStep' g finally modifyThe Core.State fun s => { s with messages := msgs }
where
  runKStep' (g : MVarId) : TacticM (List MVarId) := do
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

/-- The values read from objects, in terms of the objects: a word field as its value, a byte as
the byte at its index. -/
meta def objNorm (loc : Option (TSyntax `Lean.Parser.Tactic.location) := none) : TacticM Unit := do
  evalTactic (← `(tactic| simp (config := { failIfUnchanged := false }) only
    [List.drop_zero, AsmExternal.VCGen.toBytes_take, AsmExternal.VCGen.ofInt_ofBytes_toBytes,
     AsmExternal.VCGen.ofInt_ofBytes_take_one, List.getElem?_drop, Nat.add_zero,
     AsmExternal.VCGen.ofInt_ofBytes_wordBytes, AsmExternal.VCGen.ofInt_ofBytes_wordBytes_zero,
     BitVec.ofInt_add, BitVec.ofInt_natCast, BitVec.ofInt_ofNat, BitVec.add_sub_cancel,
     Array.length_toList, ByteArray.size_data, BitVec.xor_self, BitVec.setWidth_zero,
     decide_eq_false_iff_not] $[$loc]?))

/-- The names of the branch hypotheses `hb₁`, `hb₂`, … in the context of `g`. -/
meta def branchHyps (g : MVarId) : MetaM (Array Name) := g.withContext do
  return (← getLCtx).foldl (init := #[]) fun acc d =>
    if (List.range (maxBranches + 1)).any (branchHypName · == d.userName) then acc.push d.userName
    else acc

/-- The branch hypotheses `hb₁`, `hb₂`, … of the main goal, normalized as the functional goal is:
register reads, and the values read from objects. -/
meta def normBranchHyps : TacticM Unit := do
  for h in ← branchHyps (← getMainGoal) do
    if (← getGoals).isEmpty then return
    let hid := mkIdent h
    evalTactic (← `(tactic| asm_vcgen_norm at $hid:ident))
    if (← getGoals).isEmpty then return
    objNorm (← `(Lean.Parser.Tactic.location| at $hid:ident))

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
meta def boundGoal (g : MVarId) (objs : Bool := false) : TacticM (List MVarId) := do
  setGoals [g]
  if objs then
    normBranchHyps
    if (← getGoals).isEmpty then return []
  normAddr
  evalTactic (← `(tactic| simp (config := { failIfUnchanged := false }) only
    [Width.bytes, List.length_cons, List.length_nil, Nat.zero_add, Int.toBytes_length,
     AsmExternal.wordBytes_length, Array.length_toList, ByteArray.size_data, List.length_map]))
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

/-- The address `a` of a conjunct `Eq (bs.At a)`. -/
meta def eqAtAddr? (atom : Expr) : Option Expr :=
  if atom.isAppOfArity ``Eq 2 && atom.appArg!.isAppOfArity ``List.At 3 then
    some atom.appArg!.appArg!
  else none

/-- A sum in `BitVec 64` as its summands other than literals, and the sum of its literals. -/
meta partial def linTerms (e : Expr) : MetaM (Array Expr × Nat) := do
  let e ← instantiateMVars e
  if e.isAppOfArity ``HAdd.hAdd 6 then
    let (a, c) ← linTerms (e.getArg! 4)
    let (b, d) ← linTerms (e.getArg! 5)
    return (a ++ b, c + d)
  if let some ⟨_, v⟩ ← getBitVecValue? e then return (#[], v.toNat)
  return (#[e], 0)

/-- `xs` with one occurrence of each of `ys` removed, if each occurs. -/
meta def removeEach (xs ys : Array Expr) : Option (Array Expr) :=
  ys.foldlM (init := xs) fun xs y => do
    let i ← xs.findIdx? (· == y)
    return xs.eraseIdxIfInBounds i

/-- Among the object facts `objs`, hypotheses `(Eq (bs.At base) ⋆ R) m`, the one to read a load
at `addr` from: one whose base is part of the sum `addr`, with the most summands and then the
largest literal part not above that of `addr`. Returns the fact, its base, and the offset
`addr - base` as a sum. -/
meta def pickObj (objs : Array Name) (addr m : Expr) : MetaM (Option (Expr × Expr × Expr)) := do
  let (as, c) ← linTerms addr
  let mut best : Option (Expr × Expr × Nat × Nat × Array Expr) := none
  for n in objs do
    let some d := (← getLCtx).findFromUserName? n | continue
    let ty ← instantiateMVars d.type
    unless ty.getAppFn.isConstOf ``Std.ExtHashMap.sep do continue
    let some base := eqAtAddr? (ty.getArg! (ty.getAppNumArgs - 3)) | continue
    unless ← isDefEq ty.appArg! m do continue
    let (bs, cb) ← linTerms base
    let some rest := removeEach as bs | continue
    unless cb ≤ c do continue
    let better := match best with
      | none => true
      | some (_, _, k, cb', _) => bs.size > k || (bs.size == k && cb > cb')
    if better then best := some (d.toExpr, base, bs.size, cb, rest)
  let some (h, base, _, cb, rest) := best | return none
  let lit ← mkNumeral (mkApp (mkConst ``BitVec) (mkNatLit 64)) ((c - cb) % 2 ^ 64)
  let o ← if h : 0 < rest.size then do
      let sum ← rest[1:].foldlM (init := rest[0]) fun acc x => mkAdd acc x
      if c == cb then pure sum else mkAdd sum lit
    else pure lit
  return some (h, base, o)

/-- A proof of `addr - base = o`, for sums `addr`, `base` and `o` of the same summands and
literals, by `bv_omega`. -/
meta def offsetEq (addr base o : Expr) : TacticM Expr := do
  let ty ← mkEq (← mkSub addr base) o
  -- The widths of a load's address (`Width.type .W64`, …) as literals, for `bv_omega`.
  let tyN ← Meta.transform ty (pre := fun e => do
    if e.isAppOfArity ``Width.type 1 && e.appArg!.isConstOf ``Width.W64 then
      return .done (mkApp (mkConst ``BitVec) (mkNatLit 64))
    if e.isAppOfArity ``Width.bits 1 && e.appArg!.isConstOf ``Width.W64 then
      return .done (mkNatLit 64)
    if e.isAppOfArity ``Width.bytes 1 then
      if let some n := (← whnfD e).rawNatLit? <|> (← whnfD e).nat? then return .done (mkNatLit n)
    return .continue)
  let g ← mkFreshExprMVar tyN
  -- Without the machine state of the path, which `bv_omega` need not see.
  let m ← g.mvarId!.tryClearMany ((← getLCtx).getFVarIds)
  let gs ← getGoals
  setGoals [m]
  withMsg m!"could not compute the offset of a load from an object:{indentExpr ty}" do
    evalTactic (← `(tactic| bv_omega))
  setGoals gs
  mkExpectedTypeHint (← instantiateMVars g) ty

/-- The main goal `bs.length ≤ 2 ^ 64`, for the bytes `bs` of an object, from the bounds of its
address. -/
meta def objLen : TacticM Unit :=
  withMsg m!"could not show that the bytes of an object fit in memory" do
    evalTactic (← `(tactic| (
      try simp only [Int.toBytes_length, AsmExternal.wordBytes_length, Array.length_toList,
        ByteArray.size_data, List.length_map] at *
      omega)))

/-- At an integer load from an object, discharge the premises of `kstep`'s load lemma (the goals
`sep` and `len`) from the object fact `h`, whose bytes start at `base`, with the offset `o` of the
load's address `addr` from it. Returns the goal to continue from and the bounds goals left. -/
meta def objLoad (sep len main : MVarId) (h base addr o : Expr) :
    TacticM (MVarId × List MVarId) := do
  let ho ← sep.withContext <| offsetEq addr base o
  let (lem, xs, ok) ← sep.withContext do
    let lem ← mkConstWithFreshMVarLevels ``AsmExternal.VCGen.obj_slice
    let (xs, _, concl) ← forallMetaTelescopeReducing (← inferType lem)
    let ok ← isDefEq xs[4]! h
    let ok := ok && (← isDefEq xs[8]! ho)
    return (lem, xs, ok && (← isDefEq concl (← sep.getType)))
  unless ok do
    throwError "asm_vcgen: could not frame an integer load from an object. The goal:\
      {indentExpr (← instantiateMVars (← sep.getType))}"
  sep.assign (mkAppN lem xs)
  setGoals [xs[5]!.mvarId!]
  objLen
  let hin := xs[10]!.mvarId!
  let ok ← len.withContext do
    let pf ← mkAppM ``AsmExternal.FloatStep.slice_length #[.mvar hin]
    if ← isDefEq (← inferType pf) (← len.getType) then len.assign pf; return true
    return false
  unless ok do throwError "asm_vcgen: internal error: the length of a load"
  setGoals [main]
  normAddr
  let main ← getMainGoal
  let bounds ← boundGoal hin (objs := true)
  return (main, bounds)

/-- At a load that `kstep` stops at, rewrite it with `load_consts` against `h_consts`, or against
the object fact that holds the address (`pickObj`). Returns the goal to continue from and the
bounds goals left, or `none` if `g` is not at a load. -/
meta def loadStep (g : MVarId) (objs : Array Name := #[]) :
    TacticM (Option (MVarId × List MVarId)) := do
  let ty ← instantiateMVars (← g.getType)
  unless ty.isAppOfArity ``Kraken.Effects.All 3 do return none
  let e := ty.getArg! 2
  let isMov := e.isAppOf ``MachineData.movScalar
  unless isMov || e.isAppOf ``MachineData.load do return none
  unless (← g.withContext do return ((← getLCtx).findFromUserName? `h_consts).isSome) do
    return none
  setGoals [g]
  withMsg m!"could not rewrite a load from memory with the routine's constants. asm_vcgen \
      handles loads from the constants, at `L(%rip)` or at `disp(%base,%index,scale)`, and from \
      object arguments. The goal:{indentExpr ty}" do
    if isMov then evalTactic (← `(tactic| rw [AsmExternal.FloatStep.movScalar_mem]))
    evalTactic (← `(tactic| first
      | rw [AsmExternal.FloatStep.addr_base_index]
      | rw [AsmExternal.FloatStep.addr_base]
      | skip))
    evalTactic (← `(tactic| simp (config := { failIfUnchanged := false }) only
      [Reg64s.get64, AsmExternal.FloatStep.lea_rip, Int64.toBitVec_zero, BitVec.add_zero]))
  -- A load from an object argument: the object fact whose bytes hold the address.
  let mut obj : Option (Expr × Expr) := none
  unless objs.isEmpty do
    normAddr
    let g ← getMainGoal
    let e ← instantiateMVars ((← g.getType).getArg! 2)
    if e.isAppOf ``MachineData.load && e.getAppNumArgs ≥ 4 then
      let args := e.getAppArgs
      let (st, addr) := (args[args.size - 4]!, args[args.size - 3]!)
      if let some (h, base, o) ← g.withContext do
          pickObj objs addr (← mkAppM ``MachineData.dmem #[st]) then
        let ho ← g.withContext <| offsetEq addr base o
        obj := some (h, ho)
  let main0 :: hm :: hlen :: bound :: rest ← (do
      match obj with
      | some (h, ho) =>
        -- The object fact and the offset into its bytes, as hypotheses for `load_obj`.
        let g ← getMainGoal
        let hn ← g.withContext <| h.fvarId!.getUserName
        let (_, g) ← g.withContext do (← g.assert `h_off (← inferType ho) ho).intro1P
        setGoals [g]
        let (hi, ho) := (mkIdent hn, mkIdent `h_off)
        withMsg m!"could not rewrite a load from an object. The goal:{indentExpr ty}" do
          evalTactic (← `(tactic| rw [AsmExternal.VCGen.load_obj (h_mem := $hi:ident) (hm := ?_)
            (h_len := ?_) (ho := $ho:ident) (h_in := ?_)]))
      | none =>
        let hc := mkIdent `h_consts
        withMsg m!"could not rewrite a load from memory with the routine's constants. asm_vcgen \
            handles loads from the constants, at `L(%rip)` or at `disp(%base,%index,scale)`, and \
            from object arguments. The goal:{indentExpr ty}" do
          evalTactic (← `(tactic| rw [AsmExternal.FloatStep.load_consts (h_mem := $hc:ident)
            (hm := ?_) (h_len := ?_) (h_in := ?_)]))
      getGoals)
    | throwError "asm_vcgen: internal error: unexpected goals after `load_consts`"
  setGoals [hm]
  evalTactic (← `(tactic| rfl))
  setGoals [hlen]
  if obj.isSome then objLen else
    evalTactic (← `(tactic| simp only [List.length_cons, List.length_nil]; omega))
  let main ← if obj.isSome then main0.tryClear (← main0.withContext do
      return (← getLCtx).findFromUserName? `h_off |>.get!.fvarId) else pure main0
  setGoals [main]
  normAddr
  let main' ← getMainGoal
  let bounds ← boundGoal bound (objs := obj.isSome)
  return some (main', bounds ++ rest)

/-- At an integer load from the constants, `kstep` applies its load lemma and stops at its
premises: the bytes at the address (a goal `(Eq (?bs.At addr) ⋆ ?R) m`) and their number. This
discharges them from `h_consts` with `consts_slice`. Returns the goal to continue from and the
bounds goals left, or `none` if `gs` is not of this form. -/
meta def intLoad (gs : List MVarId) (objs : Array Name := #[]) :
    TacticM (Option (MVarId × List MVarId)) := do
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
  -- A load from an object argument.
  let mut sep := sep
  unless objs.isEmpty do
    setGoals [sep]
    normAddr
    sep ← getMainGoal
    let sty ← instantiateMVars (← sep.getType)
    if let some addr := eqAtAddr? (sty.getArg! (sty.getAppNumArgs - 3)) then
      if let some (h, base, o) ← sep.withContext (pickObj objs addr sty.appArg!) then
        return some (← objLoad sep len main h base addr o)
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

/-! ### Stack accesses (`docs/stack.md`)

With a stack budget or stack arguments, memory is one hypothesis `h_consts`, whose first conjunct
is the constants. The reservation starts as one owned piece at `slotAddr rsp (-d)`; at the first
access to a slot `[o, o + n)` the piece containing it is split in three (`owned_split3`) and the
slot opened (`Owned.elim`), with its bytes `bsᵢ` and their number `hlᵢ`. A store replaces the
slot's bytes (`store_slot`) and the memory after it becomes a fresh variable, so that later
rewriting of the goal does not reach it. The stack arguments are one `Eq` conjunct per word. -/

/-- A piece of the reservation: its offset from `rsp`, its length, and, for a slot that has been
opened, the name of its length hypothesis (`none` for a piece that is still owned). -/
meta structure Piece where
  off : Int
  len : Nat
  slot : Option Name
  deriving Inhabited

/-- The stack layout of one path. -/
meta structure StackState where
  /-- The stack budget and the number of stack argument words. -/
  d : Nat
  k : Nat
  pieces : Array Piece
  /-- The splits made, in order, as the arguments `(o, a, n, b, m)` of `owned_split3`: replayed
  on the postcondition. -/
  splits : Array (Int × Nat × Nat × Nat × Nat)
  /-- The constants' conjunct, kept first in `h_consts`. -/
  consts : Expr
  /-- The number of the next slot and the next memory variable. -/
  fresh : Nat
  deriving Inhabited

/-- An integer literal as a term. -/
meta def intStx (o : Int) : MetaM Term :=
  if o < 0 then `(term| (-$(Syntax.mkNumLit (toString o.natAbs)) : Int))
  else `(term| ($(Syntax.mkNumLit (toString o.toNat)) : Int))

/-- `t.regs.rsp.toBitVec`. -/
meta def rspStx : MetaM Term := pure (mkIdent `t.regs.rsp.toBitVec)

/-- The memory of the goal `sep P Q m`. -/
meta def sepMem (ty : Expr) : Expr := ty.appArg!

/-- The first conjunct `P` of `sep P Q m`. -/
meta def sepLeft (ty : Expr) : Expr := ty.getArg! (ty.getAppNumArgs - 3)

/-- The conjuncts of a separating conjunction. -/
meta partial def sepAtoms (e : Expr) : Array Expr :=
  if e.getAppFn.isConstOf ``Std.ExtHashMap.sep && e.getAppNumArgs ≥ 2 then
    sepAtoms (e.getArg! (e.getAppNumArgs - 2)) ++ sepAtoms (e.getArg! (e.getAppNumArgs - 1))
  else #[e]

/-- The bytes of a conjunct `Eq (bs.At a)` (or `RetCell ra a`). -/
meta def atomBytes? (atom : Expr) : MetaM (Option Expr) := do
  let atom ← if atom.isAppOf ``Kraken.X64.Stack.RetCell then whnfR atom else pure atom
  if atom.isAppOfArity ``Eq 2 then
    let l := atom.appArg!
    if l.isAppOfArity ``List.At 3 then return some (l.getArg! 1)
  return none

/-- From `h : (P ⋆ Q) m` (a hypothesis, or a proof), a proof of `(atom ⋆ rest) m`, with `atom` the
first conjunct of `P ⋆ Q` for which `pick` holds and `rest` the others, in order: by
associativity and commutativity of `⋆`, with no unification. -/
meta def pickAtom (h : Expr) (pick : Expr → MetaM Bool) : MetaM (Option Expr) := do
  let ty ← instantiateMVars (← inferType h)
  let n := ty.getAppNumArgs
  unless ty.getAppFn.isConstOf ``Std.ExtHashMap.sep && n ≥ 3 do return none
  let fn := mkAppN ty.getAppFn (ty.getAppArgs.extract 0 (n - 3))
  let m := ty.appArg!
  let pred := ty.appFn!
  let atoms := sepAtoms pred
  let some i ← atoms.findIdxM? pick | return none
  let rest := atoms.eraseIdx! i
  let some last := rest.back? | return none
  let restPred := rest.pop.foldr (fun a acc => mkApp2 fn a acc) last
  let newPred := mkApp2 fn atoms[i]! restPred
  if newPred == pred then return some h
  let heq ← mkFreshExprMVar (← mkEq pred newPred)
  Lean.Meta.AC.rewriteUnnormalizedRefl heq.mvarId!
  return some (← mkEqMP (← mkCongrFun (← instantiateMVars heq) m) h)

/-- The address of a conjunct `Eq (bs.At a)` (or `RetCell ra a`, or `Owned n a`). -/
meta def atomAddr? (atom : Expr) : MetaM (Option Expr) := do
  let atom ← if atom.isAppOf ``Kraken.X64.Stack.RetCell then whnfR atom else pure atom
  if atom.isAppOfArity ``Eq 2 then
    let l := atom.appArg!
    if l.isAppOfArity ``List.At 3 then return some l.appArg!
  if atom.isAppOfArity ``Kraken.X64.Stack.Owned 2 then return some atom.appArg!
  return none

/-- `pickAtom`, for the conjunct at address `a` of the hypothesis `h_consts`. -/
meta def pickAt (a : Expr) (owned : Bool := false) : MetaM Expr := do
  let some hc := (← getLCtx).findFromUserName? `h_consts
    | throwError "asm_vcgen: internal error: no `h_consts`"
  let some pf ← pickAtom hc.toExpr fun atom => do
      unless atom.isAppOf ``Kraken.X64.Stack.Owned == owned do return false
      return (← atomAddr? atom) == some a
    | throwError "asm_vcgen: internal error: no conjunct at{indentExpr a}"
  return pf

/-- `slotAddr t.regs.rsp.toBitVec o` (`rsp` itself for `o = 0`), in the current context. -/
meta def slotExpr (o : Int) : TacticM Expr := do
  let rspE ← Term.TermElabM.run' (Term.elabTerm (← rspStx) none)
  if o == 0 then return rspE
  mkAppM ``AsmExternal.StackStep.slotAddr #[rspE, toExpr o]

/-- The constants' conjunct: the first of `h_consts`. -/
meta def constsAtom : MetaM Expr := do
  let some hc := (← getLCtx).findFromUserName? `h_consts
    | throwError "asm_vcgen: internal error: no `h_consts`"
  return sepLeft (← instantiateMVars hc.type)

/-- Re-establish `h_consts`, with the constants first, from the hypothesis `h` (an fvar), in goal
`g`. -/
meta def reconsts (g : MVarId) (h : Expr) (consts : Expr) : TacticM MVarId := g.withContext do
  let some pf ← pickAtom h fun atom => pure (atom == consts)
    | throwError "asm_vcgen: internal error: the constants are not a conjunct"
  let (_, g) ← (← g.assert `h_consts (← inferType pf) pf).intro1P
  return g

/-- The offset from `rsp` of an address, if it is `rsp` or `rsp + c` with `c` a closed term. -/
meta def stackOffset? (addr : Expr) : MetaM (Option Int) := do
  let isRsp (e : Expr) : Bool :=
    e.isAppOfArity ``UInt64.toBitVec 1 && (e.getArg! 0).isAppOfArity ``Reg64s.rsp 1
  if isRsp addr then return some 0
  unless addr.isAppOfArity ``HAdd.hAdd 6 && isRsp (addr.getArg! 4) do return none
  let c := addr.getArg! 5
  if c.hasFVar || c.hasMVar then return none
  let v ← reduce (← mkAppM ``BitVec.toInt #[c])
  match v with
  | .app (.const ``Int.ofNat _) n => return (n.rawNatLit? <|> n.nat?).map Int.ofNat
  | .app (.const ``Int.negSucc _) n => return (n.rawNatLit? <|> n.nat?).map fun n => -((n : Int) + 1)
  | _ => return none

/-- Open the slot `[o, o + n)` of the reservation in goal `g` (`h_consts` about memory `m`),
splitting the owned piece that contains it. Returns the goal, the state, and the name of the
slot's length hypothesis. -/
meta def openSlot (g : MVarId) (st : StackState) (o : Int) (n : Nat) :
    TacticM (MVarId × StackState × Name) := do
  let some i := st.pieces.findIdx? fun p => p.off ≤ o && o + n ≤ p.off + p.len
    | throwError "asm_vcgen: the {n}-byte stack access at {o}(%rsp) overlaps two slots. asm_vcgen \
        handles stack accesses that reuse a slot only at the same offset and width"
  let p := st.pieces[i]!
  if let some hl := p.slot then
    unless p.off == o && p.len == n do
      throwError "asm_vcgen: the {n}-byte stack access at {o}(%rsp) reuses part of the slot \
        [{p.off}, {p.off + p.len}). asm_vcgen handles stack accesses that reuse a slot only at \
        the same offset and width"
    return (g, st, hl)
  let a := (o - p.off).toNat
  let b := (p.off + p.len - (o + n)).toNat
  let hl := Name.mkSimple s!"hl{st.fresh.toSubscriptString}"
  let bs := Name.mkSimple s!"bs{st.fresh.toSubscriptString}"
  setGoals [g]
  let rsp ← rspStx
  let num (k : Nat) : Term := Syntax.mkNumLit (toString k)
  if a > 0 || b > 0 then
    evalTactic (← `(tactic|
      rw [AsmExternal.StackStep.owned_split3 $rsp $(← intStx p.off) $(num a) $(num n) $(num b)
        $(num p.len) rfl (by decide) $(← intStx o) $(← intStx (o + n)) (by decide) (by decide)]
        at $(mkIdent `h_consts):ident))
    evalTactic (← `(tactic| simp (config := { failIfUnchanged := false }) only
      [Kraken.X64.Stack.Owned.zero, Std.ExtHashMap.sep_emp, Std.ExtHashMap.emp_sep]
      at $(mkIdent `h_consts):ident))
  let g ← getMainGoal
  let (pf, consts) ← g.withContext do
    let slot ← mkAppM ``AsmExternal.StackStep.slotAddr
      #[← Term.TermElabM.run' (Term.elabTerm (← rspStx) none), toExpr o]
    return (← pickAt slot (owned := true), ← constsAtom)
  let (g, hslot) ← g.withContext do
    let elim ← mkAppM ``Kraken.X64.Stack.Owned.elim #[pf]
    let ty ← instantiateMVars (← inferType elim)
    let some (α, p) := ty.app2? ``Exists | throwError "asm_vcgen: internal error (Owned.elim)"
    let goalTy ← g.getType
    withLocalDeclD bs α fun x => do
      let body := p.beta #[x]
      let some (A, B) := body.app2? ``And | throwError "asm_vcgen: internal error (Owned.elim)"
      withLocalDeclD hl A fun hx => withLocalDeclD `h_slot B fun hs => do
        let ng ← mkFreshExprSyntheticOpaqueMVar goalTy (← g.getTag)
        let inner ← mkLambdaFVars #[hx, hs] ng
        let outer ← withLocalDeclD `h_and body fun hb => do
          mkLambdaFVars #[x, hb] (mkApp4 (mkConst ``And.elim [Level.zero]) A B goalTy inner |>.app hb)
        g.assign (mkApp5 (mkConst ``Exists.elim [← getLevel α]) α p goalTy elim outer)
        return (ng.mvarId!, hs)
  let g ← reconsts g hslot consts
  let parts := (if a > 0 then #[{ off := p.off, len := a, slot := none : Piece }] else #[]) ++
    #[{ off := o, len := n, slot := some hl : Piece }] ++
    (if b > 0 then #[{ off := o + n, len := b, slot := none : Piece }] else #[])
  let pieces := st.pieces.extract 0 i ++ parts ++ st.pieces.extract (i + 1) st.pieces.size
  let splits := if a > 0 || b > 0 then st.splits.push (p.off, a, n, b, p.len) else st.splits
  let st' : StackState := { st with pieces := pieces, splits := splits, fresh := st.fresh + 1 }
  return (g, st', hl)

/-- The outcome of `stackAccess`. -/
meta inductive StackStep where
  /-- Not an access to the stack. -/
  | none
  /-- The slot `[o, o + n)` must be opened first, in the goal before the step. -/
  | openFirst (o : Int) (n : Nat)
  /-- The access is framed: continue from the goal, in the state. -/
  | done (g : MVarId) (st : StackState)

/-- At a load from or a store to the stack, where `kstep` stops at the premises of its load or
store lemma (`gs`: a goal `(Eq (?bs.At addr) ⋆ ?R) m`, the number of bytes, and the main goal):
frame the access with its slot. -/
meta def stackAccess (gs : List MVarId) (st : StackState) : TacticM StackStep := do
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
  let (some sep, some len, some main) := (sep?, len?, main?) | return .none
  -- The address, normalized.
  let s ← saveState
  setGoals [sep]
  normAddr
  let sep ← getMainGoal
  let sepTy ← instantiateMVars (← sep.getType)
  let atom := sepLeft sepTy
  let addr := atom.appArg!.appArg!
  let some o ← stackOffset? addr | s.restore; return .none
  let lenTy ← instantiateMVars (← len.getType)
  let some (_, _, nE) := lenTy.eq? | throwError "asm_vcgen: internal error: the length of a stack access"
  let nE ← whnfD nE
  let some n := nE.rawNatLit? <|> nE.nat? |
    throwError "asm_vcgen: internal error: the width of a stack access{indentExpr nE}"
  let mainTy ← instantiateMVars (← main.getType)
  let store? := mainTy.find? fun e => e.isAppOfArity ``Mem.storeInt 5
  let isStore := store?.isSome
  -- The slot.
  let hl? ← if o == 0 then
      -- The return cell (the `ret`).
      pure none
    else if o ≥ 8 then do
      unless (o - 8) % 8 == 0 && (o - 8) / 8 < st.k && n == 8 && !isStore do
        throwError "asm_vcgen: the {n}-byte stack {if isStore then "store" else "load"} at \
          {o}(%rsp) is not a load of a whole stack argument word. asm_vcgen handles loads of \
          whole stack argument words only"
      pure none
    else
      match st.pieces.find? fun p => p.off ≤ o && o + n ≤ p.off + p.len with
      | some { slot := some hl, off, len } =>
        unless off == o && len == n do
          throwError "asm_vcgen: the {n}-byte stack access at {o}(%rsp) reuses part of the slot \
            [{off}, {off + len}). asm_vcgen handles stack accesses that reuse a slot only at \
            the same offset and width"
        pure (some hl)
      | _ => s.restore; return .openFirst o n
  -- The premise, from `h_consts`, at the slot's address.
  let pickG ← sep.withContext do
    if o == 0 then return sep
    let rspE ← Term.TermElabM.run' (Term.elabTerm (← rspStx) none)
    let slot ← mkAppM ``AsmExternal.StackStep.slotAddr #[rspE, toExpr o]
    let hm ← mkFreshExprMVar (← mkEq addr slot)
    setGoals [hm.mvarId!]
    withMsg m!"could not normalize the address of a stack access{indentExpr addr}" do
      evalTactic (← `(tactic|
        first | rfl | (simp only [AsmExternal.StackStep.slotAddr]; bv_omega)))
    let pickTy := sepTy.replace fun e => if e == addr then some slot else none
    let pick ← mkFreshExprMVar pickTy
    let pf ← mkAppM ``AsmExternal.StackStep.sep_addr_congr #[← instantiateMVars hm, pick]
    unless ← isDefEq (← sep.getType) (← inferType pf) do
      throwError "asm_vcgen: internal error: the address of a stack access"
    sep.assign pf
    return pick.mvarId!
  -- The slot's conjunct, first, from `h_consts`.
  let slotAddrE := (sepLeft (← instantiateMVars (← pickG.getType))).appArg!.appArg!
  let pf ← pickG.withContext (pickAt slotAddrE)
  unless ← pickG.withContext (do isDefEq (← pickG.getType) (← inferType pf)) do
    throwError "asm_vcgen: internal error: the premise of a stack access"
  pickG.assign pf
  -- The number of bytes.
  setGoals [len]
  let hlTac ← match hl? with
    | some hl => `(tactic| exact $(mkIdent hl):ident)
    | none => `(tactic| exact Int.toBytes_length _ _)
  unless ← len.isAssigned do
    withMsg m!"the {n}-byte stack access at {o}(%rsp) does not have the width of its slot" do
      evalTactic (← `(tactic| first
        | $hlTac:tactic
        | assumption
        | (simp only [Int.toBytes_length]; done)
        | (simp only [Int.toBytes_length]; rfl)))
  let mut main := main
  let mut st := st
  if isStore then
    let some e := store? | unreachable!
    unless o < 0 do
      throwError "asm_vcgen: internal error: a stack store outside the reservation"
    -- The new memory: `store_slot`, then a fresh variable.
    let (addr', v) := (e.getArg! 2, e.getArg! 4)
    let ha ← main.withContext do
      let rspE ← Term.TermElabM.run' (Term.elabTerm (← rspStx) none)
      let goalTy ← mkEq addr' (← mkAppM ``AsmExternal.StackStep.slotAddr #[rspE, toExpr o])
      let hm ← mkFreshExprMVar goalTy
      setGoals [hm.mvarId!]
      withMsg m!"could not normalize the address of a stack store{indentExpr addr'}" do
        normAddr
        evalTactic (← `(tactic|
          first | rfl | (simp only [AsmExternal.StackStep.slotAddr]; bv_omega)))
      instantiateMVars hm
    -- The slot, framed, and its length, in the main goal's context.
    let hnew ← main.withContext do
      let pickPf ← pickAt (← slotExpr o)
      let some bs ← atomBytes? (sepLeft (← instantiateMVars (← inferType pickPf)))
        | throwError "asm_vcgen: internal error: the bytes of a stack slot"
      let hlPf ← if bs.isAppOf ``Int.toBytes then
          mkAppM ``Int.toBytes_length #[bs.getArg! 0, bs.getArg! 1]
        else match hl? with
          | some hl => do
            let some d := (← getLCtx).findFromUserName? hl
              | throwError "asm_vcgen: internal error: no length hypothesis `{hl}`"
            pure d.toExpr
          | none => throwError "asm_vcgen: internal error: a store outside the reservation"
      let hlPf ← mkExpectedTypeHint hlPf (← mkEq (← mkAppM ``List.length #[bs]) (e.getArg! 3))
      mkAppM ``AsmExternal.StackStep.store_slot #[pickPf, hlPf, ha, v]
    let hnewTy ← main.withContext do instantiateMVars (← inferType hnew)
    let name := Name.mkSimple s!"m{st.fresh.toSubscriptString}"
    let g ← main.assert `h_store hnewTy hnew
    let (_, g) ← g.generalize #[{ expr := e, xName? := name }]
    let (_, g) ← g.intro1P
    main := g
    let (hstore, consts) ← main.withContext do
      let some d := (← getLCtx).findFromUserName? `h_store | throwError "asm_vcgen: internal error"
      return (d.toExpr, ← constsAtom)
    main ← reconsts main hstore consts
    st := { st with fresh := st.fresh + 1 }
  else
    -- A load: `Int.ofBytes` of the bytes of a store, back to the stored value.
    setGoals [← normWidths main]
    evalTactic (← `(tactic| simp (config := { failIfUnchanged := false }) (disch := decide) only
      [BitVec.ofInt_ofBytes_toBytes, BitVec.ofInt_toInt]))
    main ← getMainGoal
  return .done main st

/-- A stack load or store of an SSE row (`movss`/`movsd` to or from `disp(%rsp)`, or a scalar
operation with a stack source), where `kstep` stops: rewrite it as the load or store it performs
and frame it. Returns `none` if `g` is not at one. -/
meta partial def sseStack (g : MVarId) (st : StackState) :
    TacticM (Option (List MVarId × StackState)) := do
  let ty ← instantiateMVars (← g.getType)
  unless ty.isAppOfArity ``Kraken.Effects.All 3 do return none
  let e := ty.getArg! 2
  let isMov := e.isAppOf ``MachineData.movScalar
  unless isMov || e.isAppOf ``MachineData.load do return none
  unless (e.find? (·.isConstOf ``Reg64.rsp)).isSome do return none
  let s ← saveState
  setGoals [g]
  let isStore := isMov && e.getAppNumArgs ≥ 5 && (e.getArg! 4).isAppOf ``AvxRegOrMem.mem
  let gs ← if isStore then do
      evalTactic (← `(tactic| rw [AsmExternal.StackStep.movScalar_store]))
      runKStep (← getMainGoal)
    else do
      if isMov then evalTactic (← `(tactic| rw [AsmExternal.FloatStep.movScalar_mem]))
      runKStep (← getMainGoal)
  match ← stackAccess gs st with
  | .openFirst o n =>
    s.restore
    let (g, st, _) ← openSlot g st o n
    sseStack g st
  | .done g st => return some ([g], st)
  | .none =>
    s.restore
    return none

/-- The memory part of the postcondition of one path with stack accesses: the reservation split
as on the path, the stack arguments one word per conjunct, the constants as in `h_consts`
(`constsRw`), and each opened slot and the return cell owned again. -/
meta def frameMem (g : MVarId) (st : StackState) (constsRw : TSyntax `tactic) : TacticM Unit := do
  setGoals [g]
  let rsp ← rspStx
  let num (k : Nat) : Term := Syntax.mkNumLit (toString k)
  if st.d > 0 then
    evalTactic (← `(tactic| first
      | rw [AsmExternal.StackStep.reserve_eq $(num st.d) $rsp $(← intStx (-(st.d : Int))) (by decide)]
      | rw [AsmExternal.StackStep.reserve_eq' $(num st.d) $rsp $(← intStx (-(st.d : Int))) (by decide)]))
    for (o, a, n, b, m) in st.splits do
      evalTactic (← `(tactic|
        rw [AsmExternal.StackStep.owned_split3 $rsp $(← intStx o) $(num a) $(num n) $(num b)
          $(num m) rfl (by decide) $(← intStx (o + a)) $(← intStx (o + a + n)) (by decide)
          (by decide)]))
      evalTactic (← `(tactic| simp (config := { failIfUnchanged := false }) only
        [Kraken.X64.Stack.Owned.zero, Std.ExtHashMap.sep_emp, Std.ExtHashMap.emp_sep]))
  if st.k > 0 then
    evalTactic (← `(tactic| rw [AsmExternal.StackStep.stackArgs_words _ _ (by simp [AsmExternal.maxStackArgs])]))
    evalTactic (← `(tactic| simp only [AsmExternal.StackStep.Words, Std.ExtHashMap.sep_emp,
      Int.reduceAdd]))
  evalTactic constsRw
  let mut g ← getMainGoal
  let m := sepMem (← instantiateMVars (← g.getType))
  let rspE ← g.withContext do Term.TermElabM.run' (Term.elabTerm rsp none)
  let mut cells : Array (Expr × Nat × Option Name) := #[(rspE, 8, none)]
  for p in st.pieces do
    if let some hl := p.slot then
      cells := cells.push (← mkAppM ``AsmExternal.StackStep.slotAddr #[rspE, toExpr p.off],
        p.len, some hl)
  for (a, n, hl?) in cells do
    let g' ← g.withContext do
      let pf ← pickAt a
      let some bs := (← atomBytes? (sepLeft (← instantiateMVars (← inferType pf))))
        | throwError "asm_vcgen: internal error: no bytes at{indentExpr a}"
      let hlPf ← if bs.isAppOf ``Int.toBytes then
          mkAppM ``Int.toBytes_length #[bs.getArg! 0, bs.getArg! 1]
        else match hl? with
          | some hl => do
            let some d := (← getLCtx).findFromUserName? hl
              | throwError "asm_vcgen: internal error: no length hypothesis `{hl}`"
            pure d.toExpr
          | none => throwError "asm_vcgen: internal error: the return cell"
      let owned ← mkAppOptM ``Kraken.X64.Stack.Owned.intro
        #[mkNatLit n, a, bs, none, m, pf, hlPf]
      let (_, g') ← (← g.assert `h_consts (← inferType owned) owned).intro1P
      return g'
    g := g'
  setGoals [g]
  evalTactic (← `(tactic| ecancel))

/-- Symbolically execute from `g` to every `ret`. `branches` numbers the branch hypotheses;
`visited` holds the branch targets taken on the way to `g`, to detect loops. Bounds goals of
loads are added to `bounds`. `stk` is the stack layout of the path, for a routine with a stack
budget or stack arguments; each path ends with its own. -/
meta partial def stepAll (g : MVarId) (branches : IO.Ref Nat) (bounds : IO.Ref (Array MVarId))
    (objs : Array Name)
    (stk : Option StackState := none) (visited : List Nat := []) :
    TacticM (List (MVarId × Option StackState)) := do
  let s ← saveState
  let gs ← runKStep g
  if let some st := stk then
    match ← stackAccess gs st with
    | .openFirst o n =>
      s.restore
      let (g', st', _) ← openSlot g st o n
      return ← stepAll g' branches bounds objs (some st') visited
    | .done g' st' => return ← stepAll g' branches bounds objs (some st') visited
    | .none => pure ()
  if let some (g', bs) ← intLoad gs objs then
    bounds.modify (· ++ bs.toArray)
    return ← stepAll g' branches bounds objs stk visited
  let mut out := #[]
  for g in gs do
    let ty ← instantiateMVars (← g.getType)
    if let some st := stk then
      if let some (gs', st') ← sseStack g st then
        for g' in gs' do
          out := out ++ (← stepAll g' branches bounds objs (some st') visited)
        continue
    if let some (g', bs) ← loadStep g objs then
      bounds.modify (· ++ bs.toArray)
      out := out ++ (← stepAll g' branches bounds objs stk visited)
      continue
    if ty.isAppOfArity ``Kraken.Effects.All 3 && (ty.getArg! 2).isAppOfArity ``ite 5 then
      let c := (ty.getArg! 2).getArg! 1
      setGoals [g]
      -- A condition that `kstep` has already decided leaves one side only.
      if c.isConstOf ``False then
        evalTactic (← `(tactic| refine AsmExternal.VCGen.all_ite_false ?_))
        out := out ++ (← stepAll (← getMainGoal) branches bounds objs stk visited)
        continue
      if c.isConstOf ``True then
        evalTactic (← `(tactic| refine AsmExternal.VCGen.all_ite_true ?_))
        out := out ++ (← stepAll (← getMainGoal) branches bounds objs stk visited)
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
        out := out ++ (← stepAll g' branches bounds objs stk visited)
    else
      out := out.push (g, stk)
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
meta def frame (g : MVarId) (stk : Option StackState := none)
    (constsRw : Option (TSyntax `tactic) := none) : TacticM MVarId := do
  setGoals [g]
  let ty ← instantiateMVars (← g.getType)
  unless ty.isAppOf ``Eventually do
    throwError "asm_vcgen: symbolic execution left a side condition it could not prove, most \
      likely from a memory access. asm_vcgen handles routines whose only memory accesses are the \
      `ret` and, in the float profile, loads from the routine's constants and its object \
      arguments. The side condition:{indentExpr ty}"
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
    (← `(tactic| first | rfl | rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]))
  run rsp m!"could not show that `rsp` is restored"
    (← `(tactic| simp (config := { zetaDelta := true })))
  run df m!"could not show that the direction flag is clear"
    (← `(tactic| first | exact $hdf:ident | simp (config := { zetaDelta := true }) [$hdf:ident]))
  run saved m!"could not show that the callee-saved registers (rbx, rbp, r12-r15) are preserved"
    (← `(tactic| first
        | exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        | simp (config := { zetaDelta := true })))
  match stk, constsRw with
  | some st, some rw =>
    setGoals [mem]
    withMsg m!"could not show that the caller's memory is unchanged outside the reservation" do
      frameMem mem st rw
  | _, _ =>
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
    simp (config := { zetaDelta := true }) only [argRegs, spec_arg, spec_pi, spec_prop, spec_type,
      spec_ret]))
  evalTactic (← `(tactic| asm_vcgen_norm))
  -- A narrow read of a narrow write: `(r.setWidth 32).setWidth 16` is `r.setWidth 16`.
  evalTactic (← `(tactic|
    simp (config := { failIfUnchanged := false }) (disch := decide) only
      [BitVec.setWidth_setWidth_of_le]))
  -- The premise of a `USize` spec, if any, is kept.
  let mut keep : Array Name := #[`h_bits]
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
meta def functionalF (g : MVarId) (args : Array (Name × Expr × Bool × Bool))
    (objs : Array Name := #[]) : TacticM (List MVarId) := do
  setGoals [g]
  evalTactic (← `(tactic|
    simp (config := { zetaDelta := true }) only [SysVFnF.Spec, entryArgs, xmmOf, HoldsOut,
      SysVSSE.encode, SysVSSE.width, List.map, argRegs, holds_iff_setWidth, SysVScalar.width,
      SysVScalar.encode]))
  let mut hyps : Array Ident := #[]
  for (n, α, erased, _) in args do
    let x := mkIdent n
    if objs.contains n then
      -- An object: the value that the entry memory holds, the one introduced at the entry.
      let g ← getMainGoal
      let g ← g.withContext do
        let some hold := (← getLCtx).findFromUserName? (Name.mkSimple s!"h_{n}")
          | throwError "asm_vcgen: internal error: no fact for `{n}`"
        let (_, g) ← g.intro n
        let (hx, g) ← g.intro1
        g.withContext do
          let e ← mkAppM ``SysVObj.Lawful.unique #[.fvar hx, hold.toExpr]
          let (he, g) ← (← g.assert `h_eq (← inferType e) e).intro1P
          subst (← g.clear hx) he
      replaceMainGoal [g]
      continue
    if erased then
      evalTactic (← `(tactic| intro $x:ident))
      continue
    let hx := mkIdent (n.appendBefore "h")
    evalTactic (← `(tactic| intro $x:ident $hx:ident))
    if α.isConstOf ``UInt64 then
      evalTactic (← `(tactic| first
        | rw [holds_uint64] at $hx:ident
        | simp only [BitVec.setWidth_eq, UInt64.toBitVec_inj] at $hx:ident))
    else
      evalTactic (← `(tactic| simp (config := { failIfUnchanged := false }) only [Holds, HoldsIn,
        SysVScalar.width, SysVScalar.encode, SysVSSE.width, SysVSSE.decode] at $hx:ident))
    hyps := hyps.push hx
  evalTactic (← `(tactic| simp (config := { zetaDelta := true, failIfUnchanged := false })
    (disch := decide) only
    [AvxReg.base, AsmExternal.FloatStep.get512_set512_self, AsmExternal.FloatStep.get512_set512_ne,
     AsmExternal.FloatStep.low_replaceLow, AsmExternal.FloatStep.setWidth_replaceLow_le,
     AsmExternal.FloatStep.low_replaceLow64]))
  evalTactic (← `(tactic| simp (config := { failIfUnchanged := false }) (disch := decide) only
    [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_setWidth_of_le,
     BitVec.setWidth_eq, AsmExternal.FloatStep.setWidth_replaceLow_le]))
  for hx in hyps do
    evalTactic (← `(tactic| try simp only [$hx:ident]))
  evalTactic (← `(tactic| asm_vcgen_norm))
  -- The values read from objects, in the goal and in the branch conditions.
  unless objs.isEmpty do
    objNorm
    normBranchHyps
    if (← getGoals).isEmpty then return []
    for hb in (← branchHyps (← getMainGoal)).map mkIdent do
      for hx in hyps do
        evalTactic (← `(tactic| try simp only [$hx:ident] at $hb:ident))
        if (← getGoals).isEmpty then return []
  let g ← getMainGoal
  g.setTag .anonymous
  return [g]

/-- The bytes of the constants of `prog` and the index of its first data byte, as literals. -/
meta def constLiterals (prog : Expr) : MetaM (Expr × Expr) := do
  let len ← reduce (← mkAppM ``List.length #[← mkAppM ``FloatProfile.code #[prog]])
  let some lenN := len.nat? <|> len.rawNatLit? |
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
  return (mkNatLit lenN, ← mkListLit (mkConst ``UInt8) bytes)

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
        BitVec.or_comm, BitVec.xor_comm, UInt64.toBitVec_ofNat', UInt32.toBitVec_ofNat',
        UInt16.toBitVec_ofNat', UInt8.toBitVec_ofNat', ByteArray.size_data]; done)),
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

/-! ### Object arguments (`docs/objects.md`)

`ImplementsFloat.introObj` gives a part of the entry memory that holds what the arguments require
(`SysVFnF.Pre`): for each object argument, a value that the memory holds at its pointer. Each
value is introduced under the name of the prototype's binder `x`, with `h_x`, that the entry
memory holds it, and the facts that this unfolds to: `h_x_mem₁`, `h_x_mem₂`, … for the bytes
(`(Eq (bs.At a) ⋆ R_x₁) t.dmem`, …), from which loads are read, and `h_x_1`, `h_x_2`, … for the others
(the bounds of the object's address, and, for an array, its words). In the functional goal, the
argument is the same value, by `SysVObj.Lawful.unique`. -/

/-- Split `h : SysVFnF.Pre α (entryArgs t) m`, unfolded to conjunctions of `∃ x, SysVObj.At p x m`,
into the values, named in order by `names`, and their facts. -/
meta partial def destructPre (g : MVarId) (h : FVarId) (names : List Name)
    (out : Array (Name × FVarId)) : MetaM (MVarId × List Name × Array (Name × FVarId)) :=
  g.withContext do
    let ty ← whnfR (← instantiateMVars (← h.getType))
    if ty.isConstOf ``True then return (← g.clear h, names, out)
    -- A type argument: what the rest requires holds for every type, and an object's fact does
    -- not mention the type, so take `Unit`.
    if let .forallE _ (.sort (.succ .zero)) _ _ := ty then
      let pf := mkApp (.fvar h) (mkConst ``Unit)
      let (fv, g') ← (← g.assert `h_pre (← inferType pf) pf).intro1P
      return ← destructPre (← g'.clear h) fv names out
    if ty.isAppOfArity ``And 2 then
      let #[sg] ← g.cases h | throwError "asm_vcgen: internal error: the arguments' requirement"
      let b := sg.fields[1]!.fvarId!
      let (g, names, out) ← destructPre sg.mvarId sg.fields[0]!.fvarId! names out
      -- The rest of a dependent signature: `∀ x, SysVObj.At p x m → …`, for the last value.
      let (g, b) ← g.withContext do
        let bty ← whnfR (← instantiateMVars (← b.getType))
        let typeArg := match bty with
          | .forallE _ (.sort (.succ .zero)) _ _ => true
          | _ => false
        if let (true, false, some (n, hw)) := (bty.isForall, typeArg, out.back?) then
          let some w := (← getLCtx).findFromUserName? n
            | throwError "asm_vcgen: internal error: no value `{n}`"
          let pf := mkApp2 (.fvar b) w.toExpr (.fvar hw)
          let (fv, g') ← (← g.assert `h_pre (← inferType pf) pf).intro1P
          return (← g'.clear b, fv)
        return (g, b)
      return ← destructPre g b names out
    if ty.isAppOfArity ``Exists 2 then
      let n :: names := names
        | throwError "asm_vcgen: internal error: more objects than object arguments"
      let #[sg] ← g.cases h #[{ varNames := [n, n.appendBefore "h_pre_"] }]
        | throwError "asm_vcgen: internal error: the arguments' requirement"
      return (sg.mvarId, names, out.push (n, sg.fields[1]!.fvarId!))
    return (g, names, out)

/-- One step of unfolding an object fact: `SysVObj.At` to the representation of the type, and the
representations to their conjuncts. -/
meta def unfoldObj (ty : Expr) : MetaM (Option Expr) := do
  let some c := ty.getAppFn.constName? | return none
  if c == ``SysVObj.At then
    let ty' ← withTransparency .instances <| whnf ty
    return if ty' == ty then none else some ty'
  if #[``leanByteArray, ``leanFloatArray, ``leanString, ``leanArray, ``Readable,
      ``ObjAddr].contains c then
    return (← unfoldDefinition? ty).map (·.headBeta)
  return none

/-- Split an object fact `h` about the value `x` into `h_x_mem₁`, … (the bytes, returned) and
`h_x_1`, … (the rest). `k` counts the latter. -/
meta partial def destructObj (g : MVarId) (h : FVarId) (x : Name) (mems : Array Name) (k : Nat) :
    MetaM (MVarId × Array Name × Nat) := g.withContext do
  let ty ← instantiateMVars (← h.getType)
  if ty.getAppFn.isConstOf ``Std.ExtHashMap.sep then
    let n := Name.mkSimple s!"h_{x}_mem{(mems.size + 1).toSubscriptString}"
    return (← g.rename h n, mems.push n, k)
  if let some ty' ← unfoldObj ty then
    return ← destructObj (← g.replaceLocalDeclDefEq h ty') h x mems k
  let ty ← whnfR ty
  if ty.isAppOfArity ``And 2 then
    let #[sg] ← g.cases h | throwError "asm_vcgen: internal error: an object fact"
    let b := sg.fields[1]!.fvarId!
    let (g, mems, k) ← destructObj sg.mvarId sg.fields[0]!.fvarId! x mems k
    return ← destructObj g b x mems k
  if ty.isAppOfArity ``Exists 2 then
    let lam := ty.appArg!
    -- The frame of the bytes `h_x_memᵢ` is `R_xᵢ`.
    let w := if lam.isLambda && lam.bindingBody!.getAppFn.isConstOf ``Std.ExtHashMap.sep then
        Name.mkSimple s!"R_{x}{(mems.size + 1).toSubscriptString}"
      else lam.bindingName!
    let #[sg] ← g.cases h #[{ varNames := [w, `h] }]
      | throwError "asm_vcgen: internal error: an object fact"
    let g ← sg.mvarId.rename sg.fields[0]!.fvarId! w
    return ← destructObj g sg.fields[1]!.fvarId! x mems k
  let n := Name.mkSimple s!"h_{x}_{k + 1}"
  return (← g.rename h n, mems, k + 1)

/-- After `ImplementsFloat.introObj`: from the requirement `hpre` on a part `m'` of the entry
memory (`hpart : Part m' t.dmem`), the values of the object arguments `objs` and their facts.
Returns the names of the facts about bytes, from which `intLoad` reads. -/
meta def introObjects (objs : Array Name) (hpre hpart : Name) : TacticM (Array Name) := do
  let hpreId := mkIdent hpre
  evalTactic (← `(tactic| simp only [SysVFnF.Pre, entryArgs, argRegs] at $hpreId:ident))
  let g ← getMainGoal
  let (g, vals) ← g.withContext do
    let some h := (← getLCtx).findFromUserName? hpre
      | throwError "asm_vcgen: internal error: no requirement"
    let (g, _, vals) ← destructPre g h.fvarId objs.toList #[]
    return (g, vals)
  let mut g := g
  let mut mems := #[]
  for (x, hw) in vals do
    let hx := Name.mkSimple s!"h_{x}"
    let (g', mems', k) ← g.withContext do
      let some hp := (← getLCtx).findFromUserName? hpart
        | throwError "asm_vcgen: internal error: no part"
      let pf ← mkAppM ``SysVObj.Lawful.part #[.fvar hw, hp.toExpr]
      let ty ← inferType pf
      let (_, g) ← (← g.assert hx ty pf).intro1P
      let g ← g.clear hw
      let (h, g) ← (← g.assert `h_unf ty (← g.withContext do
        return (← getLCtx).findFromUserName? hx |>.get!.toExpr)).intro1P
      let (g, ms, k) ← destructObj g h x #[] 0
      return (g, ms, k)
    g := g'
    mems := mems ++ mems'
    -- An equation of lists (the words of a `FloatArray`) also as one of lengths, `h_x_len`.
    let mut k := k
    let lens ← g.withContext do
      let mut out := #[]
      for i in [1:k+1] do
        let some d := (← getLCtx).findFromUserName? (Name.mkSimple s!"h_{x}_{i}") | continue
        if let some (ty, _, _) := (← instantiateMVars d.type).eq? then
          let ty ← whnfR ty
          if ty.isAppOfArity ``List 1 then
            out := out.push (← mkAppM ``congrArg
              #[mkApp (mkConst ``List.length [0]) ty.appArg!, d.toExpr])
      return out
    for pf in lens do
      let (_, g') ← g.withContext do
        (← g.assert (Name.mkSimple s!"h_{x}_{k + 1}") (← inferType pf) pf).intro1P
      g := g'
      k := k + 1
    -- The sizes in the other facts, as `ByteArray.size` and `Array.size`.
    setGoals [g]
    for i in [1:k+1] do
      let hi := mkIdent (Name.mkSimple s!"h_{x}_{i}")
      evalTactic (← `(tactic| simp (config := { failIfUnchanged := false }) only
        [Array.length_toList, ByteArray.size_data, List.length_map] at $hi:ident))
    g ← getMainGoal
  g ← g.withContext do
    let some hp := (← getLCtx).findFromUserName? hpart
      | throwError "asm_vcgen: internal error: no part"
    let mp ← instantiateMVars (← inferType hp.toExpr)
    let g ← g.clear hp.fvarId
    -- The part itself, if nothing else mentions it.
    match mp.getArg! 0 with
    | .fvar m => return (← g.tryClear m)
    | _ => return g
  replaceMainGoal [g]
  return mems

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

With borrowed object arguments (`@& ByteArray`, `@& FloatArray`, `@& String`, `@& Array T`; no
stack budget or stack arguments), each object is introduced under its binder's name `x`, with
`h_x`, that the entry memory holds it, `h_x_mem₁`, `h_x_mem₂`, … for its bytes and `h_x_1`,
`h_x_2`, … for the other facts. Integer and SSE loads from an object read from these, and leave
their bounds goals as for the constants. A field reads back as its value, a byte as
`bs[i]?.getD 0`.

If `simp` (unfolding `f`), `simp_all` or `decide` closes an equation quickly, `asm_vcgen` closes
it. Otherwise the equation is left for `grind`, `bv_omega` or a short `simp` proof.

`asm_vcgen` handles leaf routines that make no memory access other than the `ret` and, for
`ImplementsFloat`, loads from the routine's constants and its object arguments, with the stack
budget of the goal (`Implements prog entry f` has budget `0`; `Implements (stack := n) …` is
accepted for a routine that does not use its reservation). A goal `System.Platform.numBits = 64 → Implements …` (a
`USize` or `ISize` spec, `docs/soundness.md` §2.4) has its premise introduced as `h_bits`. -/
syntax (name := asmVcgen) "asm_vcgen" : tactic

open AsmExternal AsmExternal.VCGen in
elab_rules : tactic
  | `(tactic| asm_vcgen) => do
    -- The premise `System.Platform.numBits = 64` of a `USize` or `ISize` spec, as `h_bits`.
    let g ← getMainGoal
    let premise := mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) (mkConst ``System.Platform.numBits)
      (mkNatLit 64)
    if let .forallE _ a b _ ← g.withContext do whnfR (← instantiateMVars (← g.getType)) then
      if !b.hasLooseBVars && (← g.withContext <| isDefEq a premise) then
        evalTactic (← `(tactic| intro $(mkIdent `h_bits):ident))
    let g ← getMainGoal
    let ty ← g.withContext do whnfR (← instantiateMVars (← g.getType))
    let float := ty.isAppOfArity ``ImplementsFloat 7
    unless ty.isAppOfArity ``Implements 6 || float do
      throwError "asm_vcgen: the goal must be `Implements prog entry f` or \
        `ImplementsFloat prog entry f`, but it is{indentExpr ty}"
    let f := ty.getArg! 4
    let args ← g.withContext <| argBinders f
    let (t, hdf, hmem) := (mkIdent `t, mkIdent `h_df, mkIdent `h_mem)
    -- The stack budget and the number of stack argument words, of a float goal.
    let natArg (i : Nat) : TacticM Nat := do
      let e ← instantiateMVars (ty.getArg! i)
      let e ← if e.nat?.isSome || e.rawNatLit?.isSome then pure e else whnf e
      let some n := e.nat? <|> e.rawNatLit?
        | throwError "asm_vcgen: the stack budget and the number of stack arguments must be \
            numerals, but one is{indentExpr e}"
      return n
    let (d, k) ← if float then pure (← natArg 5, ← natArg 6) else pure (0, 0)
    let stackMode := float && (d > 0 || k > 0)
    -- The object arguments (`docs/objects.md`).
    let objArgs ← if float then g.withContext <| args.filterMapM fun (n, α, _, _) => do
        unless ← isDefEq (← inferType α) (mkSort Level.one) do return none
        return if (← synthInstance? (mkApp (mkConst ``SysVObj) α)).isSome then some n else none
      else pure #[]
    if !objArgs.isEmpty && stackMode then
      throwError "asm_vcgen: a routine with object arguments must have no stack budget and no \
        stack arguments"
    -- 1. The entry state.
    withMsg (if float then m!"the entry label is not a label of the program, the stack budget \
        is above `maxStack`, or the number of stack arguments is above `maxStackArgs`" else
        m!"the entry label is not a label of the program, or the stack budget is above \
        `maxStack`") do
      if float && k > 0 then
        evalTactic (← `(tactic| refine ImplementsFloat.introArgs
          (spec := @fun _ R ra $(mkIdent `sa):ident $(mkIdent `hsa):ident => ?_)))
      else if float && !objArgs.isEmpty then
        evalTactic (← `(tactic| refine ImplementsFloat.introObj (spec := @fun _ R ra => ?_)))
      else if float then
        evalTactic (← `(tactic| refine ImplementsFloat.intro (spec := @fun _ R ra => ?_)))
      else
        evalTactic (← `(tactic| refine Implements.intro (spec := fun R ra => ?_)))
    -- The stack argument words, as variables `stk₁`, `stk₂`, ….
    if k > 0 then
      let (sa, hsa) := (mkIdent `sa, mkIdent `hsa)
      for i in [1:k+1] do
        let w := mkIdent (Name.mkSimple s!"stk{i.toSubscriptString}")
        evalTactic (← `(tactic|
          (rcases $sa:ident with _ | ⟨$w:ident, $sa:ident⟩
           · exact absurd $hsa:ident (by simp))))
      evalTactic (← `(tactic|
        (rcases $sa:ident with _ | ⟨_, _⟩
         rotate_left
         · exact absurd $hsa:ident (by simp)
         clear $hsa:ident)))
    let mut objFacts := #[]
    if objArgs.isEmpty then
      evalTactic (← `(tactic|
        (rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? rfl]
         rintro $t:ident ⟨-, $hdf:ident, $hmem:ident⟩)))
    else
      let (mp, hp, hpart) := (mkIdent `m_pre, mkIdent `h_pre, mkIdent `h_part)
      evalTactic (← `(tactic|
        (rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? rfl]
         rintro $t:ident ⟨⟨-, $hdf:ident, $hmem:ident⟩, $mp:ident, $hp:ident, $hpart:ident⟩)))
      objFacts ← introObjects objArgs `h_pre `h_part
    let mut stk : Option StackState := none
    let mut constsRw : Option (TSyntax `tactic) := none
    if float then
      -- The constants, at a literal address, as the first conjunct of the memory.
      let g ← getMainGoal
      let (len, bytes) ← g.withContext <| constLiterals (ty.getArg! 2)
      let prog ← g.withContext <| Term.exprToSyntax (ty.getArg! 2)
      let entry ← g.withContext <| Term.exprToSyntax (ty.getArg! 3)
      let len ← g.withContext <| Term.exprToSyntax len
      let bytes ← g.withContext <| Term.exprToSyntax bytes
      let hc := mkIdent `h_consts
      let dS : Term := Syntax.mkNumLit (toString d)
      let kS : Term := Syntax.mkNumLit (toString k)
      withMsg m!"the program is not admitted by the float profile with stack budget {d} and \
          {k} stack argument words" do
        evalTactic (← `(tactic|
          have $hc:ident := AsmExternal.FloatStep.consts_frame
            (p := $prog) (entry := $entry) (S := $dS) (K := $kS) (by decide +kernel) $hmem:ident))
      let litRw ← `(tactic|
        rw [show (FloatProfile.code $prog).length = $len from rfl,
          show dataBytes $prog = $bytes by
            rw [AsmExternal.FloatStep.dataBytes_eq_data]; rfl])
      evalTactic (← `(tactic|
        rw [show (FloatProfile.code $prog).length = $len from rfl,
          show dataBytes $prog = $bytes by
            rw [AsmExternal.FloatStep.dataBytes_eq_data]; rfl] at $hc:ident))
      if stackMode then
        -- The stack arguments one word per conjunct, and the reservation one owned piece.
        if k > 0 then
          evalTactic (← `(tactic|
            rw [AsmExternal.StackStep.stackArgs_words _ _ (by simp [AsmExternal.maxStackArgs])] at $hc:ident))
          evalTactic (← `(tactic| simp only [AsmExternal.StackStep.Words,
            Std.ExtHashMap.sep_emp, Int.reduceAdd] at $hc:ident))
        if d > 0 then
          evalTactic (← `(tactic| rw [AsmExternal.StackStep.reserve_eq $dS $(← rspStx)
            $(← intStx (-(d : Int))) (by decide)] at $hc:ident))
        let g ← getMainGoal
        let cAtom ← g.withContext do
          let some hd := (← getLCtx).findFromUserName? `h_consts
            | throwError "asm_vcgen: internal error: no `h_consts`"
          return sepLeft (← instantiateMVars hd.type)
        let pieces : Array Piece :=
          if d > 0 then #[{ off := -(d : Int), len := d, slot := none }] else #[]
        let st0 : StackState := { d := d, k := k, consts := cAtom, fresh := 1, splits := #[], pieces := pieces }
        stk := some st0
        constsRw := some (← `(tactic|
          (rw [AsmExternal.FloatStep.consts_at_code (p := $prog) (entry := $entry) (S := $dS)
            (K := $kS) (by decide +kernel)]
           $litRw:tactic)))
    -- 2. Symbolic execution, to every `ret`.
    let bounds ← IO.mkRef #[]
    let paths ← tryCatchRuntimeEx (stepAll (← getMainGoal) (← IO.mkRef 0) bounds objFacts stk) fun e => do
      if e.isRuntime then
        throwError "asm_vcgen: symbolic execution ran out of resources ({e.toMessageData}). \
          asm_vcgen does not handle loops; a long straight-line routine may need a larger \
          `maxHeartbeats`."
      throw e
    -- 3. The frame, on every path.
    let fns ← paths.mapM fun (g, st) => frame g st constsRw
    -- 4. The functional goals.
    let mut out := #[]
    for g in fns do
      for g' in ← (if float then functionalF g args objArgs else functional g args) do
        out := out ++
          (← tryClose g' f (args.filterMap fun (n, _, _, e) => if e then some n else none))
    setGoals ((← bounds.get) ++ out).toList
