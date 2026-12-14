/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExternal.Layout
public import AsmExternal.NonVacuity
public import AsmExternal.Subset
public import AsmExternal.Access.FirstReturn

/-!
# The certificate

For `@[asm_extern spec] def foo := P`, the attribute adds one theorem

```
theorem foo._asm_verified : AsmExternal.Certified lit elit foo n
```

where `lit` is the frozen literal of the program (`AsmExternal.reifyProgram`), `elit` the entry
label as a string literal, and `n` the stack budget as a raw numeral. Its type mentions nothing
else: the program is a literal, not a constant whose meaning depends on other declarations. It is
everything the build relies on, about the literal.

`Certified.exists_run` shows that a certificate is not vacuous: it yields an actual run of the
model from an entry state to the postcondition. `Certified.firstReturn` is the first-return
theorem (`AsmExternal.IntProfile.firstReturn`) for a certified literal.
-/

open Kraken (WellFormedLayout)
open Kraken.X64
open Kraken.X64.Stack
open Std.ExtHashMap

universe u

@[expose] public section

namespace AsmExternal

/-- The three facts `mkLayout` needs, as one Boolean that the kernel evaluates on a literal. -/
def layoutOk (p : Program) : Bool :=
  (p.all fun d => !Directive.isData d) && decide (p.length < 2 ^ 64) &&
    decide (Kraken.Program.labels p).Nodup

/-- A well-formed layout for a program that passes `layoutOk`. The attribute adds
`foo._asm_layout : WellFormedLayout lit := mkLayoutOf lit (Eq.refl true)`. -/
@[instance_reducible] def mkLayoutOf (p : Program) (h : layoutOk p = true) : WellFormedLayout p :=
  have h' := h
  mkLayout p (by simp only [layoutOk, Bool.and_eq_true] at h'; exact h'.1.1)
    (by simp only [layoutOk, Bool.and_eq_true, decide_eq_true_eq] at h'; exact h'.1.2)
    (by simp only [layoutOk, Bool.and_eq_true, decide_eq_true_eq] at h'; exact h'.2)

/-- Everything the build relies on, about the literal program `lit`: it implements `f` under
System V with stack budget `stack`, it is in the integer profile, and it has a well-formed
layout (so `implements` is not vacuous). -/
structure Certified {α : Sort u} [SysVFn α] (lit : Program) (entry : Kraken.Label) (f : α)
    (stack : Nat) : Prop where
  implements : Implements lit entry f stack
  subset : IntProfile.admits lit entry = true
  layout : Nonempty (WellFormedLayout lit)

/-- **A certificate is about an execution.** For every return address, a certified program has a
well-formed layout and an entry state satisfying the call precondition, from which every execution
reaches the return address in a state satisfying the postcondition. -/
theorem Certified.exists_run {α : Sort u} [SysVFn α] {lit : Program} {entry : Kraken.Label} {f : α}
    {d : Nat} (c : Certified lit entry f d) (ra : Int64) :
    ∃ (_ : WellFormedLayout lit) (hm : entry ∈ Kraken.Program.labels lit) (t : MachineData),
      SysV.Call d emp ra t ∧
      Eventually (step1 lit.toExecutable)
        (fun st => st.pc = ra ∧ SysV.Ret d emp ra t st.data ∧
          SysVFn.Spec f (argRegs t) st.data.regs.rax)
        ⟨t, (lit.toExecutable.labels.label? entry).get (Kraken.label?_isSome_of_mem hm)⟩ :=
  let ⟨L⟩ := c.layout
  let ⟨hm, t, ht, he⟩ := c.implements.exists_run L ra
  ⟨L, hm, t, ht, he⟩

/-- **The first-return theorem, for a certificate.** See `AsmExternal.IntProfile.firstReturn`:
for every well-formed layout, return address outside the program's span, and entry state meeting
the call precondition, every execution runs to the first `ret`, and the state right after it
satisfies the postcondition. -/
theorem Certified.firstReturn {α : Sort u} [SysVFn α] {lit : Program} {entry : Kraken.Label} {f : α}
    {d : Nat} (c : Certified lit entry f d) [L : WellFormedLayout lit] (R : Mem 64 → Prop)
    (ra : Int64) (hra : ¬ Kraken.Program.ContainsAddr lit ra) (t : MachineData)
    (ht : SysV.Call d R ra t) :
    IntProfile.FirstReturn lit.toExecutable ra t ht.1 (IntProfile.AtInstr lit (· = IntProfile.retI))
      (IntProfile.AtInstr lit fun i => IntProfile.instr i = true ∧ i ≠ IntProfile.retI)
      (fun st => SysV.Ret d R ra t st.data ∧ SysVFn.Spec f (argRegs t) st.data.regs.rax)
      ⟨t, L.start⟩ :=
  IntProfile.firstReturn c.subset c.implements R ra hra t ht

end AsmExternal
