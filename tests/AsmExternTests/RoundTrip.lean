/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExtern
public import Kraken.Fuzzer
import Lean.Elab.Command
meta import AsmExtern
meta import Kraken.Fuzzer
meta import Lean.Elab.Command

/-! # `unreifyProgram ∘ reifyProgram = id`

Random programs, drawn with the generators of Kraken's differential fuzzer (`Kraken.Fuzzer`, with
instances adapted from Kraken's `KrakenRunnerX64.lean`), extended to every directive and every
`ConstExpr`, are reified and decoded again. The test also checks that every constructor of
`Operation` and `AvxOperation` was drawn, and has the kernel check, for every directive drawn, that
the reified literal is equal to Kraken's own `ToExpr` term for the same program. Every program of the
other test modules is round-tripped by the attribute itself, which compares the decoded literal
with the evaluated program. -/

open Lean Meta Elab Command Kraken.Fuzzer AsmExtern

public section

namespace AsmExternTests.RoundTrip

instance : Gen Width := ⟨gen_ctors% Width⟩
instance : Gen AvxWidth := ⟨gen_ctors% AvxWidth⟩
instance : Gen FloatWidth := ⟨gen_ctors% FloatWidth⟩
instance : Gen RegMm := ⟨gen_ctors% RegMm⟩
instance : Gen Reg64 := ⟨gen_ctors% Reg64⟩
instance : Gen CondCode := ⟨gen_ctors% CondCode⟩
instance : Gen AddrIndex := ⟨gen_ctors% AddrIndex⟩
instance : Gen PrefetchLevel := ⟨gen_ctors% PrefetchLevel⟩
instance : Gen Nat := ⟨nextNat 70⟩
instance : Gen Bool := ⟨pick #[true, false]⟩
instance : Gen Int64 := ⟨genInt64 #[3, 8, 16, 32, 64]⟩
instance : Gen String := ⟨pick #["f", ".L1", "x", "memcpy", ""]⟩
/-- Every `ConstExpr` constructor, with bounded depth. -/
def genConst : Nat → GenM ConstExpr
  | 0 => oneOf #[.int64 <$> gen, .label <$> gen]
  | n + 1 => oneOf #[.int64 <$> gen, .label <$> gen, pure .before_current_instruction,
      pure .after_current_instruction, .add <$> genConst n <*> genConst n,
      .sub <$> genConst n <*> genConst n]
instance : Gen ConstExpr := ⟨genConst 2⟩
instance : Gen RegOrRip := ⟨gen_ctors% RegOrRip⟩
instance {w} : Gen (Reg w) where gen := match w with
  | .W8 => oneOf #[(.low · .W8) <$> gen, pick #[.ah, .bh, .ch, .dh]] | w => (.low · w) <$> gen
instance {w} : Gen (AvxReg w) where gen := match w with
  | .W128 => .xmm <$> gen | .W256 => .ymm <$> gen | .W512 => .zmm <$> gen
instance : Gen AddrExpr := ⟨gen_ctors% AddrExpr⟩
instance : Gen ShiftCountExpr := ⟨gen_ctors% ShiftCountExpr⟩
instance : Gen RelRegOrMem := ⟨gen_ctors% RelRegOrMem⟩
instance {w} : Gen (RegOrMem w) := ⟨gen_ctors% RegOrMem⟩
instance {w} : Gen (Operand w) := ⟨gen_ctors% Operand⟩
instance {w} : Gen (AvxRegOrMem w) := ⟨gen_ctors% AvxRegOrMem⟩
instance : Gen AvxShiftCount := ⟨gen_ctors% AvxShiftCount⟩
instance {w} : Gen (Operation w) := ⟨gen_ctors% Operation⟩
instance {w} : Gen (AvxOperation w) := ⟨gen_ctors% AvxOperation⟩
instance : Gen Instr := ⟨gen_ctors% Instr⟩
instance : Gen ByteArray := ⟨do
  let n ← nextNat 4
  return ⟨(List.range n).toArray.map fun i => (i * 97).toUInt8⟩⟩
instance : Gen Directive := ⟨oneOf #[.instr <$> gen, .instr <$> gen, .instr <$> gen, .instr <$> gen,
  .label <$> gen, .byteArray <$> gen, .word <$> gen <*> gen]⟩

instance : Inhabited Directive := ⟨.label ""⟩

/-- Draw a value, retrying (a bounded number of times) when a generator fails. -/
def draw {α : Type} [Gen α] [Inhabited α] : Nat → StateM StdGen α
  | 0 => pure default
  | fuel + 1 => do
    match ← (gen : GenM α).run with
    | some a => return a
    | none => draw fuel

def randomPrograms (seed count length : Nat) : List Program :=
  (List.range count).foldl (init := ([], mkStdGen seed)) (fun (ps, g) _ =>
    let (p, g) := ((List.range length).mapM fun _ => draw (α := Directive) 100).run g
    (p :: ps, g)) |>.1

/-- The head constant of `e`. -/
def head (e : Expr) : Name := e.getAppFn.constName

run_meta do
  let ps := randomPrograms 2026 400 25
  let mut ops : NameSet := {}
  for p in ps do
    match unreifyProgram (reifyProgram p) with
    | .ok q => unless decide (q = p) do throwError "round trip changed{indentD (toString (repr p))}"
    | .error e => throwError "round trip failed: {e}{indentD (toString (repr p))}"
    for d in p do
      if let .instr i := d then
        match i with
        | .regular _ _ o => ops := ops.insert (head (Freeze.rOperation o))
        | .avx _ _ o => ops := ops.insert (head (Freeze.rAvxOperation o))
  for ind in [``Operation, ``AvxOperation] do
    for c in (← getConstInfoInduct ind).ctors do
      unless ops.contains c do throwError "constructor `{c}` was not drawn"

-- The decoder rejects terms outside the grammar.
run_meta do
  let bad : List Expr := [
    -- an `OfNat` numeral instead of the canonical `Int64`
    toExpr ([.instr (.regular .W64 .W64 (.add (.reg (.low .rax .W64)) (.imm (.int64 5))))] : Program),
    -- a constant instead of a literal
    mkConst ``List.nil [Level.zero],
    -- the wrong universe level
    mkApp (mkConst ``List.nil [(Level.succ .zero)]) Freeze.directiveType]
  for e in bad do
    if let .ok _ := unreifyProgram e then throwError "accepted a term outside the grammar:{indentExpr e}"

/-- Each directive of the random programs above as a one-directive program, so that the kernel
comparison below covers every constructor (checked by the test above) in every operand position
that the generators fill, with independently drawn operands. -/
def singletons : List Program := (randomPrograms 2026 400 25).flatMap (·.map ([·]))

-- The kernel agrees that the reified literal denotes the same program as Kraken's derived
-- `ToExpr` term, for every directive drawn. This check is independent of `unreifyProgram`: a field
-- swapped consistently in `reifyProgram` and `unreifyProgram` passes the round trip, but not this,
-- unless the two fields happen to be equal in every draw of that constructor (which the count
-- below makes unlikely).
run_meta do
  let mut counts : Std.HashMap Name Nat := {}
  for p in singletons, k in [0:singletons.length] do
    let ty := mkApp3 (mkConst ``Eq [1]) (mkConst ``Program) (toExpr p) (reifyProgram p)
    let value := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Program) (reifyProgram p)
    addDecl (.thmDecl { name := Name.mkSimple s!"roundTrip_kernel_{k}", levelParams := [], type := ty, value })
    for d in p do
      if let .instr i := d then
        let c := match i with
          | .regular _ _ o => head (Freeze.rOperation o)
          | .avx _ _ o => head (Freeze.rAvxOperation o)
        counts := counts.insert c (counts.getD c 0 + 1)
  for ind in [``Operation, ``AvxOperation] do
    for c in (← getConstInfoInduct ind).ctors do
      unless counts.getD c 0 ≥ 5 do
        throwError "constructor `{c}` was checked by the kernel only {counts.getD c 0} times"

end AsmExternTests.RoundTrip
