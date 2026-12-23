/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExternTests.Inc
public import AsmExternTests.InPlace

/-! # `@[asm_extern]` rejects in-place routines that do not have the in-place form

The signature: a borrowed first argument, a second owned object, a result other than a
`ByteArray`. The spec: `Implements` for an in-place signature, `ImplementsInPlace` for another
one, and the wrong fallback symbol. The program: `ng.prog`, which always leaves for the fallback
and so implements any function in place, but has no guard. (A fallback symbol that is already an
export name is rejected in the reader fixture, `Cases/FallbackCollision.lean`: this library's
reader would reject the export.) -/

open Kraken.X64 Kraken.X64.Stack Kraken.Stack AsmExtern

public section

namespace AsmExternTests.InPlaceErrors

open InPlace (zf_implements)
open scoped AsmExtern.InPlace

/-! ### Signatures -/

def borrowed.proto (r : @& ByteArray) : ByteArray := InPlace.zeroFirst.proto r

/--
error: asm_extern: the first argument `r` of an in-place routine is borrowed (`@&`). The routine writes into the object when its count is 1, and a borrowed object with count 1 is still the caller's, which would see it change. Declare it owned: `(r : ByteArray)`.
-/
#guard_msgs in
@[asm_extern zf_implements] def borrowed (r : @& ByteArray) : ByteArray := borrowed.proto r

def twoOwned.proto (r s : ByteArray) : ByteArray := ⟨r.data ++ s.data⟩

/--
error: asm_extern: argument `s` is an owned `ByteArray`. An object argument must be borrowed, `(s : @& ByteArray)`: the callee of an owned object must release it (`lean_dec`), a call into the runtime, which a leaf routine cannot make. Only an in-place routine owns an object: its first argument, a `ByteArray`, with a `ByteArray` result.
-/
#guard_msgs in
@[asm_extern zf_implements] def twoOwned := twoOwned.proto

def toSize.proto (r : ByteArray) : UInt64 := r.size.toUInt64

/--
error: asm_extern: the first argument `r` is an owned `ByteArray`, but the result is not a `ByteArray`. An in-place routine returns the `ByteArray` it updates; any other routine takes its object arguments borrowed (`@&`).
-/
#guard_msgs in
@[asm_extern zf_implements] def toSize := toSize.proto

def fromWord.proto (x : UInt64) : ByteArray := ⟨#[x.toUInt8]⟩

/--
error: asm_extern: the result is a `ByteArray`, which only an in-place routine returns, but the first argument is not a `ByteArray`. An in-place routine takes the `ByteArray` it updates as its first argument, owned.
-/
#guard_msgs in
@[asm_extern zf_implements] def fromWord := fromWord.proto

def str.proto (s : @& String) : String := s

/--
error: asm_extern: the result has the object type `String`. Returning an object needs an allocation, a call into the runtime, which a leaf routine cannot make. Only an in-place routine returns one: its first argument, an owned `ByteArray`, updated in place.
-/
#guard_msgs in
@[asm_extern zf_implements] def str := str.proto

def dep.proto (r : ByteArray) (_h : r.size > 0) : ByteArray := InPlace.zeroFirst.proto r

/--
error: asm_extern: the type of an in-place routine depends on its first argument `r`; the rest of the type must not mention it
-/
#guard_msgs in
@[asm_extern zf_implements] def dep := dep.proto

/-! ### Specs -/

/--
error: asm_extern: `AsmExternTests.InPlaceErrors.plain` takes an owned `ByteArray` and returns a `ByteArray`, so it is an in-place routine, and `AsmExternTests.Inc.inc.spec` must state `AsmExtern.ImplementsInPlace prog entry "asm_extern__fallback_AsmExternTests_InPlaceErrors_plain" [] f`
-/
#guard_msgs in
@[asm_extern Inc.inc.spec] def plain := InPlace.zeroFirst.proto

-- `zf_implements` names the fallback symbol of `InPlace.zeroFirst`, not of `other`.
/--
error: asm_extern: the fallback symbol in `AsmExternTests.InPlace.zf_implements` must be the string literal "asm_extern__fallback_AsmExternTests_InPlaceErrors_other", the export name of the fallback wrapper of `AsmExternTests.InPlaceErrors.other`, but it is
  "asm_extern__fallback_AsmExternTests_InPlace_zeroFirst"
-/
#guard_msgs in
@[asm_extern zf_implements] def other := InPlace.zeroFirst.proto

def word.proto (x : UInt64) : UInt64 := x

-- An in-place spec for a function that is not an in-place routine.
/--
error: asm_extern: `AsmExternTests.InPlace.zf_implements` states `AsmExtern.ImplementsInPlace`, but `AsmExternTests.InPlaceErrors.word` is not an in-place routine: its first argument must be an owned `ByteArray` and its result a `ByteArray`
-/
#guard_msgs in
@[asm_extern zf_implements] def word := word.proto

/-! ### A program without the guard -/

/-- Straight to the fallback, with no guard (the `ret` is not reached). -/
def ng.prog : Program := ⸨prog|
noGuard:
  jmp asm_extern__fallback_AsmExternTests_InPlaceErrors_noGuard
  ret⸩

/-- `ng.prog` implements every function in place: it always leaves for the fallback, with the
call intact. -/
theorem ng_implements :
    ImplementsInPlace ng.prog "noGuard" "asm_extern__fallback_AsmExternTests_InPlaceErrors_noGuard"
      [] InPlace.zeroFirst.proto := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  rintro inst hal fb hfb fa R ra sa hsa t g ⟨ht, -⟩
  rw [Profile.entry_pc rfl (by decide)]
  have h1 : ng.prog.toExecutable.addrOf 1 = inst.start := by
    rw [addrOf_succ_label (k := 0) rfl, Kraken.Executable.addrOf_zero]; rfl
  rw [← h1]
  refine jmpExt_step (k := 1) rfl (by decide) (.done _ (.inr ⟨rfl, ?_, rfl, ?_, rfl, rfl, ?_⟩))
  · obtain ⟨ha, hd, hm⟩ := ht
    exact ⟨ha, hd, hm⟩
  · simp [SysV.SavedRegs]
  · exact Outside.refl _ _

/--
error: asm_extern: the program is outside the profile: instruction 0 must be the guard `cmpl $1, (%rdi)`
-/
#guard_msgs in
@[asm_extern ng_implements] def noGuard := InPlace.zeroFirst.proto

/-! ### A program that always leaves for the fallback, with the guard

`always_fallback` proves `ImplementsInPlace` for such a program; the reader fixture
(`tests/reader-fixture/Cases/InPlace*.lean`) uses it for in-place routines of its own. -/

/-- The guard, and the stub on both of its paths: an in-place routine that always leaves for the
fallback (the `ret` is not reached). -/
def tk.prog : Program := ⸨prog|
taken:
  cmpl $1, (%rdi)
  jne .Lfallback
.Lfallback:
  jmp asm_extern__fallback_AsmExternTests_InPlaceErrors_taken
  ret⸩

set_option hygiene false in
/-- The proof of `ImplementsInPlace p entry fb f`, for a program `p` of the form of `tk.prog`: the
guard, `jne .Lfallback`, then `.Lfallback: jmp fb` and an unreached `ret`. -/
macro "always_fallback " p:term:max : tactic => `(tactic| (
  refine ⟨by decide, by decide, by decide, ?_⟩
  rintro inst hal fb hfb fa R ra sa hsa t g ⟨ht, -⟩
  obtain ⟨v, r⟩ := g
  have h1 : ($p).toExecutable.addrOf 1 = inst.start := by
    rw [addrOf_succ_label (k := 0) rfl, Kraken.Executable.addrOf_zero]; rfl
  rw [Profile.entry_pc rfl (by decide), ← h1]
  have hm := AsmExternTests.InPlace.sep_rc ht.2.2
  refine guard_step (k := 1) rfl hm (fun i hi => .inl (mem_of_sep_bytes hm
    (by rw [Int.toBytes_length]; exact hi))) ?_
  intro s hregs hzmms hdf hdmem _
  refine .step _ _ (jcc_step (k := 2) (j := 3) rfl (by decide) (Q := Eventually _ _) ?_ ?_)
    (fun _ h => h)
  all_goals
    intro _
    change Eventually _ _ (⟨s, ($p).toExecutable.addrOf 3⟩ : MachineState)
    rw [← addrOf_succ_label (k := 3) rfl]
    refine .step _ _ (jmpExt_step (k := 4) rfl (by decide)
      (Q := fun st => st = (⟨s, fb⟩ : MachineState)) rfl) ?_
    rintro _ rfl
    refine .done _ (.inr ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩)
    · obtain ⟨ha, hd, hm⟩ := ht
      exact ⟨by simpa [EntryAligned, hregs] using ha, hdf.trans hd,
        hdmem ▸ by simpa [hregs] using hm⟩
    · simp [hregs]
    · simp [SysV.SavedRegs, hregs]
    · simp [argRegs, hregs]
    · simp [xmmArgs, xmmOf, hzmms]
    · rw [hdmem]; exact Outside.refl _ _))

theorem tk_implements :
    ImplementsInPlace tk.prog "taken" "asm_extern__fallback_AsmExternTests_InPlaceErrors_taken"
      [] InPlace.zeroFirst.proto := by
  always_fallback tk.prog

/-! ### The fallback wrapper cannot be added

The routine is compiled later (`compiler.postponeCompile`), when an attribute added in between
could change what the wrapper runs; or the wrapper's name is taken. Both are refused before the
certificate. -/

/-- A program of the form of `tk.prog`, for `postponed`. -/
def pp.prog : Program := ⸨prog|
postponed:
  cmpl $1, (%rdi)
  jne .Lfallback
.Lfallback:
  jmp asm_extern__fallback_AsmExternTests_InPlaceErrors_postponed
  ret⸩

theorem pp_implements :
    ImplementsInPlace pp.prog "postponed"
      "asm_extern__fallback_AsmExternTests_InPlaceErrors_postponed" [] InPlace.zeroFirst.proto := by
  always_fallback pp.prog

/--
error: asm_extern: `AsmExternTests.InPlaceErrors.postponed` is an in-place routine, and its fallback wrapper must be compiled with the routine, but `compiler.postponeCompile` is set
-/
#guard_msgs in
set_option compiler.postponeCompile true in
@[asm_extern pp_implements] def postponed := InPlace.zeroFirst.proto

/-- A program of the form of `tk.prog`, for `declared`. -/
def dc.prog : Program := ⸨prog|
declared:
  cmpl $1, (%rdi)
  jne .Lfallback
.Lfallback:
  jmp asm_extern__fallback_AsmExternTests_InPlaceErrors_declared
  ret⸩

theorem dc_implements :
    ImplementsInPlace dc.prog "declared"
      "asm_extern__fallback_AsmExternTests_InPlaceErrors_declared" [] InPlace.zeroFirst.proto := by
  always_fallback dc.prog

/-- A declaration with the name of the fallback wrapper of `declared`. -/
def declared._asm_fallback : Nat := 0

/--
error: asm_extern: `AsmExternTests.InPlaceErrors.declared._asm_fallback`, the name of the fallback wrapper of `AsmExternTests.InPlaceErrors.declared`, is already declared
-/
#guard_msgs in
@[asm_extern dc_implements] def declared := InPlace.zeroFirst.proto

/-! ### Fallback symbols and routine symbols

A routine's symbol is `asm_extern_` and its mangled name; a fallback symbol is
`asm_extern__fallback_` and the mangled name (`Manifest.fallbackSymbolFor`). No mangled name
starts with `_` followed by another character than `_`, so the two never meet: the name
`_fallback.foo`, whose routine symbol would otherwise be the fallback symbol of `foo`, mangles with
a doubled `_`. -/

#guard Manifest.fallbackSymbolFor `foo == "asm_extern__fallback_foo"
#guard (`_fallback.foo).mangle "asm_extern_" == "asm_extern___fallback_foo"
#guard (`_fallback_foo).mangle "asm_extern_" == "asm_extern___fallback__foo"

end AsmExternTests.InPlaceErrors
