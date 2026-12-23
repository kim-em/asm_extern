/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import VersoManual
import Manual.Imports
import Manual.NumericFacts

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

-- The longest lines are proofs copied from the tests.
set_option verso.code.warnLineLength 100

#doc (Manual) "Writing specs and proofs" =>
%%%
tag := "specs"
file := "specs"
%%%

```lean -show
open Kraken.X64 Kraken.X64.Stack AsmExtern
namespace Manual.Specs
```

A routine has three parts that you write: a prototype, a program and a spec.
This chapter explains what the spec says, walks through a proof, lists the supported signatures,
and shows the two ways to supply the assembly.

# What `Implements` says

The spec of a routine is a theorem of the form

```lean -keep
example (prog : Program) (f : UInt64 → UInt64) : Prop :=
  Implements prog "entry" f
```

where `prog` is a Kraken {name}`Program`, `"entry"` is the label where the routine starts, and `f` is
the Lean function it computes.
Informally, `Implements prog "entry" f` says:

:::paragraph
_Wherever the code is placed in memory, whatever the return address, and whatever the rest of
memory holds, if you call the procedure at `entry` the way the System V calling convention says,
then every execution returns to the caller, and when it does:_

 * _the result register `rax` holds `f` applied to the arguments that were in `rdi`, `rsi`, …;_
 * _the stack pointer is back where the caller expects it, and the direction flag is clear;_
 * _the callee-saved registers `rbx`, `rbp` and `r12`–`r15` are unchanged;_
 * _the caller's memory is unchanged._
:::

A few details make the statement precise:

 * *Every execution.* Kraken's {name}`Eventually` is total correctness: every path terminates, and
   where the machine leaves a value undefined, the proof must work for every choice.
 * *Narrow types.* Arguments narrower than 64 bits only fix the low bits of their register (the
   rest is garbage, as the ABI allows), and a narrow result only needs to be right in the low bits
   of `rax`. A {name}`Bool` is a `uint8_t` that is 0 or 1.
 * *The stack budget.* {name}`Implements` takes an optional stack budget, `Implements (stack := d) prog
   "entry" f`, with a default of 0. It is the number of bytes below the return address that the
   routine may use. It must be at most 4096, one page, the smallest guard below a thread's
   stack, so a call with less stack left faults instead of reaching other memory. A routine may
   move `rsp` down into the reservation with `push` and `sub`, and back with `pop` and `add`, by
   the {ref "profile-admits"}[frame rules], and a budget above 4096 makes the theorem unprovable,
   so no choice of budget makes the statement vacuous. A routine may store into this reservation
   and load from it, at `disp(%rsp)`.
 * *Nothing else is touched.* Since the caller's memory is an arbitrary frame that must come back
   unchanged, a routine can only read and write its own return slot and stack budget, and
   read its stack arguments.
   (Kraken gives back the return slot as eight bytes of unspecified value.)
 * *Aligned constants.* `movaps`, `movapd`, `movdqa` and `pcmpeqb` fault on a memory operand
   that is not 16-byte aligned. For a program that reads a constant with one of them, "wherever
   the code is placed" means every placement in which its constants start at a multiple of 16
   ({name}`ConstsAligned`), and the build places them so ({ref "profile-admits"}[What the profile
   admits]).

The library also proves that the statement is not vacuous.
For every budget up to 4096 there is a machine state satisfying the call precondition, and the
attribute builds a concrete layout of the program, so a proof of {name}`Implements` describes at least
one real run of the model.

# Walking through `double`

The prototype and the program are:

```lean
def double.prototype (x : UInt64) : UInt64 := x + x

def prog : Program := ⸨prog|
double:
  leaq (%rdi,%rdi), %rax
  ret⸩
```

The `⸨prog| … ⸩` syntax parses AT&T assembly at elaboration time into a {name}`Program` value: a list
of labels and instructions that Kraken gives a semantics to.

The spec and its proof are:

```lean
theorem double.spec : Implements prog "double" double.prototype := by asm_exec
```

{tactic}`asm_exec` runs the program symbolically and proves the calling convention. That leaves one
goal, `x.toBitVec + x.toBitVec = (double.prototype x).toBitVec` for every `x`, which {tactic}`simp`
closes. When {tactic}`simp` does not close the goal, {tactic}`asm_exec` leaves it as the only goal, and a
closing tactic such as {tactic}`grind` or {tactic}`bv_omega` follows ({ref "examples"}[Examples]).

## What `asm_exec` does

The same proof, written out:

```lean
example : Implements prog "double" double.prototype := by
  refine Implements.intro (stack := 0) (spec := fun R ra => ?_)
  rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? rfl]
  rintro t ⟨-, hdf, hmem⟩
  sym => kstep; tactic =>
  refine Eventually.done _ ⟨?_, ⟨?_, hdf, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩, ?_⟩
  · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
  · simp (config := { zetaDelta := true })
  · exact Owned.intro hmem (Int.toBytes_length _ _)
  · simp (config := { zetaDelta := true }) [argRegs, double.prototype, ← UInt64.toBitVec_inj]
    intro x hx
    rw [hx]
```

 1. {name}`Implements.intro`, here with the stack budget 0, checks by {tactic}`decide` that the
    budget is at most 4096, that the label `double` exists and that the program has no constants.
    (A routine with constants, stack arguments or object arguments starts from
    {name}`Implements.introConsts`,
    {name}`Implements.introArgs` or {name}`Implements.introObj` instead, whose frames also hold
    those, and one with object arguments and a stack budget or stack arguments from
    {name}`Implements.introObjArgs`.) The {tactic}`rw` unfolds the call specification, for an
    arbitrary caller frame `R` and return address `ra`. {tactic}`rintro` introduces the entry state `t`,
    the clear direction flag `hdf`, and the memory at entry `hmem`: the return slot, the stack
    budget and the caller's frame `R`.
 2. `sym => kstep` is Kraken's symbolic execution. It steps through `leaq` and `ret` and leaves
    the state after the `ret`.
 3. {name}`Eventually.done` splits the postcondition. The direction flag is `hdf`, and the six `rfl`s
    hold because the callee-saved registers were not written. The three bullets show that `ret`
    jumped to `ra`, that `rsp` is its entry value plus 8, and that memory is the caller's frame
    with the return slot given back.
 4. The last bullet is the functional goal: `rax` holds `rdi + rdi`, which is
    `double.prototype x` for every `x` held in `rdi`.

Steps 1 to 3 are the same for every leaf routine that makes no memory access other than its
`ret`, and {tactic}`asm_exec` does them. At a conditional jump it splits the path, names the branch
condition `hb₁`, `hb₂`, …, and does them on each side, until the two sides meet again; there it
joins them, and a register the sides set differently becomes a value `x` with
`hx : x = if c then a else b`. For step 4 it introduces the prototype's arguments under their own
names, replaces each argument register by its argument, and states the goal in {name}`BitVec`. The
values the instructions compute stay variables named after their register, `rax₁`, `rax₂`, …,
each with its definition as a hypothesis, unless they are used once. It then tries {tactic}`simp` with the prototype's definition, {tactic}`simp_all` and {tactic}`decide`.

Beyond `ret`, it reads memory where it can frame the load: the routine's own
constants, its stack slots and stack arguments, and the bytes of its object arguments, with each
load's bounds as an arithmetic goal. It proves `Block` goals, the specs of regions of a program,
and with `asm_exec using` it applies such specs where a path reaches them; a loop is proved this
way, from a spec at its head ({ref "large"}[Proving large routines]). It reports an error for a
routine with a loop that no spec covers, a call, or a memory access it cannot frame, and for one
that changes a callee-saved register.

The last declaration is the attribute:

```lean -keep
@[asm_extern double.spec] def double := double.prototype
```

`@[asm_extern double.spec]` checks that `double` is defined as its prototype, that the spec is
about that prototype and uses no axioms beyond the standard three ({name}`propext`, {name}`Classical.choice`
and {name}`Quot.sound`), and that the program is in the supported subset. It then evaluates the program
once, has the kernel check that the result is a fixed literal, and stores a certificate about that
literal. The build emits assembly from the literal alone.

# Supported signatures

`@[asm_extern spec] def foo := P` needs `foo` to be defined as its prototype `P` (or its
eta-expansion), with each argument and the result of one of these types:

:::table +header
*
  * Lean type
  * Register
  * The spec gives you
*
  * {name}`UInt8`–{name}`UInt64`, {name}`Int8`–{name}`Int64`, {name}`Bool`, {name}`Char`, {name}`USize`, {name}`ISize`
  * general-purpose, low bits
  * the low bits are `x.toBitVec` (two's complement for signed types; {name}`Bool` is 0 or 1; {name}`Char` its
    scalar value); nothing about the upper bits
*
  * {name}`Float32`, {name}`Float`
  * `xmm`, low 32 or 64 bits
  * an encoding of the value; a NaN may have any sign and payload. A result must be exactly
    `toBits` of its value ({ref "canonical-nan"}[the canonical NaN])
*
  * an enumeration, or a structure with one relevant field such as {name}`Subtype` (needs a {name}`SysVScalar`
    instance)
  * general-purpose, low bits
  * the constructor index (8 bits for fewer than 256 constructors, else 16 or 32), or the field
    as for its own type
*
  * a `Prop`, or `(α : Type)`
  * none: erased
  * a `Prop` argument is a hypothesis in the functional goal
*
  * borrowed `@& ByteArray`, `@& FloatArray`, `@& String`, `@& Array T` for `T` one of {name}`UInt8`,
    {name}`UInt32`, {name}`UInt64`, {name}`Float`
  * general-purpose, a pointer `p`
  * {name}`ByteArray.At`, {name}`FloatArray.At`, {name}`String.At` or {name}`Array.At` of `p`:
    `p.toNat ⇝[.x86_64_4level; memReader m] x`
:::

Integer arguments go in `rdi`, `rsi`, `rdx`, `rcx`, `r8` and `r9` and an integer result in `rax`;
{name}`Float32` and {name}`Float` arguments go in `xmm0`–`xmm7`, counted separately, and a float result in
`xmm0`. The arguments for which no register of their class is left go on
the stack, one eight-byte word each in argument order from `8(%rsp)`, and the spec states their
number, `Implements (stackArgs := k) prog "entry" f`, which the attribute checks against the
signature. There must be at least one argument that is not erased (a `Prop` or a type).

A borrowed object is a read-only fact about the memory at entry, which a proof obtains from the
call precondition. It is stated with the model of Lean objects of `lean_object_model` (the
library `LeanObjectModel` of kim-em/lean-object-model, which other FFI proofs share):
`ByteArray.At p b m` is `p.toNat ⇝[.x86_64_4level; memReader m] b`
({name}`LeanObjectModel.ValueAt`), which for a {name}`ByteArray` unfolds to
`∃ H, EncodesView .x86_64_4level H (· = p.toNat) (memReader m) ∧ IsByteArray H p.toNat b`, and
likewise {name}`FloatArray.At`, {name}`String.At` and {name}`Array.At` with
{name}`LeanObjectModel.IsFloatArray`, {name}`LeanObjectModel.IsString` and
{name}`LeanObjectModel.IsArray`. Here `H` is a heap of Lean objects, `IsByteArray H p x` says that
`H` holds a `ByteArray` with value `x` at `p`, and {name}`AsmExtern.memReader` `m` is the byte
reader of the entry memory, the byte `m` holds at each address below `2 ^ 64`.
{name}`LeanObjectModel.EncodesView` says that this reader agrees with some byte encoding of all of
`H`, as the runtime lays it out, on the footprint ({name}`LeanObjectModel.Obj.footprint`) of every
object reached from `p` through array elements; outside the footprints the memory need hold
nothing. The footprint is the size fields and the data
({ref "object-layouts"}[Object layouts]), and for an {name}`Array` of boxed elements the value in
each box and the box's tag byte `m_tag` (header byte 7; a box is a constructor object). It
contains no other header byte, in particular not the reference count, which other threads
may change, nor `m_capacity`, nor the NUL after a string's bytes. So the routine may read the
footprint and nothing else, and it may not write the object. The facts are stated at the address
profile {name}`LeanObjectModel.AddrProfile.x86_64_4level`, x86-64 with four-level paging, whose
addresses are `[0, 2 ^ 47)`. The encoding places each object inside the profile with its whole
extent, so every footprint is below `2 ^ 47`, and for a {name}`String` the fact also says that
the NUL's address, `p + 32 + n` for `n` bytes, is below `2 ^ 47`, as it is in a real string.

{tactic}`asm_exec` introduces each object argument under the argument's name `x`, with its fact
`h_x : ByteArray.At p x m` about the entry memory and the bounds of the pointer as `h_x_1`,
`h_x_2` and `h_x_3` (`p ≠ 0`, `p % 8 = 0`, and the object below `2 ^ 47`,
{name}`ByteArray.At.bounds`). A memory holds at most one value at `p`
({name}`ByteArray.At.unique`), so the goal is about this `x`. A load from an object reads the field
or element its address points to, as its value: the size field as `x.size`, the byte at index
`i` as `x[i]`, the element word `i` of a {name}`FloatArray` or an {name}`Array` as `h_x.words[i]`
({name}`FloatArray.At.ofBits_words` relates it to the element), and a load through the word of an
element of an `Array UInt64` reads the element's box, as the element. An index scaled by 8 is read
as `8 * i.toNat` when its bounds goal shows that the product does not wrap. A {name}`Float` element
read from its box is its encoding {name}`Array.At.boxBits`, related to the element by
{name}`Array.At.ofBits_boxBits`. As for a {name}`Float` argument, a {name}`Float` element may be
stored as any encoding of its value, so the result must not depend on a NaN's sign or payload.

Each load leaves a goal that the loaded bytes lie inside the object, such as `i < x.size` for a
byte; {tactic}`asm_exec` closes these with {tactic}`lia` and the branch conditions when it can, and
otherwise leaves them, tagged `bound`. A load outside the footprint is an error that names the
argument and what the load reads:

```
asm_exec: a load of 4 bytes at offset 0 of the `ByteArray` argument `b` (rdi) reads its header
(offsets 0 to 7: the reference count and the tag), which is not in the object's footprint
(`m_size` at offset 8 and the data from 24); the memory there may hold anything.
```

The fields come from `lean_object_model`'s read lemmas, such as
{name}`LeanObjectModel.ValueAt.byteArray_size`, as separating facts about Kraken's memory, which is
what the steps of a proof read ({name}`ByteArray.At.size_sep`, {name}`ByteArray.At.data_sep`, in
`AsmExtern/ObjRead.lean`).

A loop over an object is a block spec at the loop's head ({ref "large"}[Proving large routines]),
whose precondition states the object fact about the state's memory, here `Pre`. {tactic}`asm_exec`
reads that fact as it reads an argument's. {name}`Block.loop` makes the loop from one iteration:
the iteration returns to the head with `Pre` again, a measure that decreases and a value `V` that
is unchanged, or leaves with the postcondition about `V`. The iteration's `Keeps` says the memory
is unchanged, so `Pre` does not restate it. Here the routine xors the bytes of a
{name}`ByteArray` into the low byte of `rax`:

```lean
def xorBytes.prototype (b : @& ByteArray) : UInt64 :=
  b.data.foldl (fun h x => h ^^^ x.toUInt64) 0

def xorBytes.prog : Program := ⸨prog|
xorBytes:
  movq 8(%rdi), %rcx
  xorl %eax, %eax
  xorl %edx, %edx
loop:
  cmpq %rcx, %rdx
  je done
  movb 24(%rdi,%rdx), %r9b
  xorb %r9b, %al
  incq %rdx
  jmp loop
done:
  ret⸩

/-- The xor of the bytes of `b` from `i` on, into `h`. -/
def xorFrom (b : ByteArray) (i : Nat) (h : UInt64) : UInt64 :=
  (b.data.toList.drop i).foldl (fun h x => h ^^^ x.toUInt64) h

theorem xorFrom_size {b : ByteArray} {i : Nat} (hi : b.size ≤ i) (h : UInt64) :
    xorFrom b i h = h := by
  simp [xorFrom, List.drop_eq_nil_of_le (show b.data.toList.length ≤ i by simpa using hi)]

theorem xorFrom_step {b : ByteArray} {i : Nat} (hi : i < b.size) (h : UInt64) :
    xorFrom b (i + 1) (h ^^^ b[i].toUInt64) = xorFrom b i h := by
  simp [xorFrom, List.drop_eq_getElem_cons (show i < b.data.toList.length by simpa using hi),
    ByteArray.getElem_eq_getElem_data]

/-- At `loop:`: the object at `rdi`, its size in `rcx`, the index `rdx` inside it. -/
def Pre (b : ByteArray) (s : MachineData) : Prop :=
  ByteArray.At s.regs.rdi.toBitVec b s.dmem ∧ s.regs.rcx.toNat = b.size ∧
    s.regs.rdx.toNat ≤ b.size

theorem iter_blk [Kraken.WellFormedLayout xorBytes.prog] (b : ByteArray) :
    Block xorBytes.prog "loop" ["loop", "done"] (Pre b) (fun e s s' => Keeps s s' ∧
      (e = "loop" → Pre b s' ∧ b.size - s'.regs.rdx.toNat < b.size - s.regs.rdx.toNat ∧
        xorFrom b s'.regs.rdx.toNat s'.regs.rax = xorFrom b s.regs.rdx.toNat s.regs.rax) ∧
      (e ≠ "loop" → s'.regs.rax = xorFrom b s.regs.rdx.toNat s.regs.rax)) := by
  unfold Pre
  asm_exec
  · rw [xorFrom_size (by asm_lia)]
  · have hi : s.regs.rdx.toNat < b.size := by asm_lia
    rw [← xorFrom_step hi, hrdx₁, replaceLow_xor8]
    congr 2
    simp [UInt64.toNat_add]; lia

theorem loop_blk [Kraken.WellFormedLayout xorBytes.prog] (b : ByteArray) :
    Block xorBytes.prog "loop" ["done"] (Pre b) (fun _ s₀ s' => Keeps s₀ s' ∧
      s'.regs.rax = xorFrom b s₀.regs.rdx.toNat s₀.regs.rax) :=
  Block.loop (fun s => b.size - s.regs.rdx.toNat)
    (fun s => xorFrom b s.regs.rdx.toNat s.regs.rax) (fun _ s' v => s'.regs.rax = v) (iter_blk b)

theorem xorBytes.spec : Implements xorBytes.prog "xorBytes" xorBytes.prototype := by
  asm_exec using loop_blk b
  simp [xorFrom, xorBytes.prototype]
```

In `iter_blk`, the load at `24(%rdi,%rdx)` reads `b[s.regs.rdx.toNat]`, and its bounds goal
follows from the loop condition `rdx ≠ rcx`. The two goals left are `xorFrom` at the exit and
after one byte. In the spec, {tactic}`asm_exec` applies `loop_blk` at `loop:`, closes its
precondition from `h_b` and the prologue, and leaves the equation at `ret`.
{ref "fnv1a"}[FNV-1a] reads a {name}`ByteArray` in a loop the same way.

{name}`USize` and {name}`ISize` are accepted only when {name}`System.Platform.numBits` is 64, and a {name}`USize` is
passed as its zero extension to 64 bits. The kernel does not know the platform's width, so a spec
about wrapping {name}`USize` arithmetic needs the premise {lean}`System.Platform.numBits = 64`, which
{tactic}`asm_exec` introduces as `h_bits` for {name}`usize_toUInt64_add`, {name}`usize_toUInt64_sub` and
{name}`usize_toUInt64_mul`; the certificate is under that premise anyway, and the build's
configuration check establishes it:

```lean
def usizeAdd.prototype (x y : USize) : USize := x + y

def usizeAdd.prog : Program := ⸨prog|
usize_add:
  leaq (%rdi,%rsi), %rax
  ret⸩

theorem usizeAdd.spec :
    System.Platform.numBits = 64 → Implements usizeAdd.prog "usize_add" usizeAdd.prototype := by
  asm_exec
  rw [usizeAdd.prototype, usize_toUInt64_add h_bits, UInt64.toBitVec_add]
```

An enumeration (at least two constructors, none with an argument other than a proof) or a
structure with one relevant field of a type above needs a {name}`SysVScalar` instance; the library has
one for {name}`Ordering` and for {name}`Subtype`, and the attribute checks that yours is the one
{name}`SysVScalar.enum` (with the width and `ctorIdx`) or {name}`SysVScalar.ofField` builds:

```lean
inductive Color | red | green | blue

instance : SysVScalar Color := .enum Color 8 Color.ctorIdx

structure Meters where
  val : UInt64

instance : SysVScalar Meters := .ofField Meters.val
```

A `Prop` argument costs nothing at the call, and its proof is a hypothesis of the functional goal
only. The routine must still return, without faulting, for every value of the argument registers,
so it cannot use the hypothesis to skip a check that keeps it from faulting.

Everything else is refused with an error that says why: {name}`Unit`, monadic types such as {lean}`IO UInt64`,
closures, `Thunk` and `Task`, other type arguments, owned objects, object results, and other boxed
values such as {name}`Nat` or {lean}`Option UInt64` ({ref "roadmap"}[Limitations and roadmap]).

The program must be in the _profile_: a leaf routine in x86-64-v1 with no calls or indirect jumps,
unique labels and a final `ret`, that never writes `rsp` other than by `ret`. It may use the
integer instructions with register operands, SSE and SSE2 scalar instructions, the 16-byte
moves `movaps`, `movapd`, `movdqa` and `movdqu`, the packed SSE2 byte instructions `pcmpeqb` and
`pmovmskb`, the SSE bitwise instructions between registers, and three kinds of memory operand:
constants in a data block after the code, `disp(%rsp)` (stores within the stack budget, loads
also from the stack arguments), and loads from borrowed objects. An in-place routine may also use
`mulx`, `adcx` and `adox`, behind a CPU feature gate ({ref "cpu-gate"}[CPU feature gates]). The
attribute checks the profile with a decision procedure that the kernel evaluates, and the check
can be stated directly:

```lean
theorem double_admits : Profile.admits prog "double" [] = true := by decide +kernel
```

{include 1 Manual.NumericFacts}

# In-place routines
%%%
tag := "in-place"
%%%

A routine whose first argument is an owned {name}`ByteArray` and whose result is a {name}`ByteArray`,
with every other object argument borrowed, may update its first argument in place when no one
else holds a reference to it, and otherwise hand the call to Lean's compiled code for the
prototype. Its spec is a theorem of the form

```lean -keep
open scoped AsmExtern.InPlace in
example (prog : Program) (f : ByteArray → ByteArray → ByteArray → UInt64 → ByteArray) : Prop :=
  ImplementsInPlace prog "addN" "asm_extern__fallback_AsmExternTests_AddN_addN" [] f (stack := 8)
```

where the third argument is the _fallback symbol_ of the declaration: `asm_extern__fallback_`
followed by the mangled name of the declaration (here `AsmExternTests.AddN.addN`). The attribute
defines that symbol as the C function of a wrapper whose body is the prototype, with the
declaration's own ABI, and the program may leave by a single `jmp` to it.
The fourth argument is the routine's capability set, `[]` for a routine without a CPU feature
gate ({ref "cpu-gate"}[CPU feature gates]).
Informally, {name}`ImplementsInPlace` says:

:::paragraph
_Wherever the code is placed, whatever the return address, the address of the fallback symbol
(outside the code) and the rest of memory, if you call the procedure at `entry` the way the System
V calling convention says, with an object whose reference count is `v` in `rdi`, then every
execution either returns to the caller or jumps to the fallback symbol, and:_

 * _it returns only if `v = 1`; then `rax` is `rdi`, the object at `rax` holds `f` applied to the
   arguments, and the rest is as for {name}`Implements`, except that the bytes of the array's data
   may have changed;_
 * _when it jumps to the fallback symbol, the state is again a call of the same procedure with the
   same memory, return address and budget: `rsp`, the argument registers and the callee-saved
   registers are those of the entry, and memory is unchanged outside the stack budget._
:::

The details:

 * *The count.* `m_rc` is the four bytes at offset 0 of the object, and the statement holds for
   every value there ({name}`RcCell`). The routine's first instruction must be the guard
   `cmpl $1, (%rdi)`, followed by `jne` to the fallback stub; no later instruction may read the
   count, since another thread may change a negative count at any time.
 * *Ownership.* When the count is 1, the array's data, `r.size` bytes at offset 24, is the
   routine's to write, separated from the caller's frame, which holds `m_size` and every borrowed
   argument ({name}`InPlaceFrame`). When it is not, the whole object is part of the caller's frame,
   read-only. The count, `m_size` and `m_capacity` are never writable, so a routine cannot change
   the size, and a prototype that changes it cannot be proved.
 * *The fallback.* Any check that fails may jump to the stub, as long as the arguments are as
   they came: {name}`Intact` requires the argument registers, the callee-saved registers, `rsp` and
   the memory outside the stack budget to be those of the entry. The stub `jmp F` is the only jump
   out of the program.
 * *The stack budget.* As for {name}`Implements`, and every step after the guard may read or
   write the budget only at or above the red zone of its own `rsp`
   ({ref "call-profile"}[The call profile]).
 * *Vacuity.* A routine that always jumps to the fallback satisfies the spec for every `f`. The
   theorem says the fast path is correct when it runs; the runtime tests show that it runs.

The example is `addN` (`tests/AsmExternTests/AddN.lean`), multi-limb addition with a carry in:

```
def addN.proto (r : ByteArray) (x y : @& ByteArray) (cin : UInt64) : ByteArray := …

theorem an_implements :
    ImplementsInPlace an.prog "addN" "asm_extern__fallback_AsmExternTests_AddN_addN"
      [] addN.proto 8 := …

@[asm_extern an_implements] def addN := addN.proto
```

Its program checks the count, that `r.size` is a nonzero multiple of 8, and that `x` and `y` hold
at least `r.size - 8` bytes, falling back if any check fails; then it saves `rdi` on the stack,
adds the limbs, writes the carry into the last limb of `r`, and pops the saved pointer into `rax`.
Its proof composes checked blocks: the checks, a loop with an invariant over the limbs written so
far, and the carry. The test module also proves the precondition satisfiable for a count of 1 and
for a count other than 1, so neither case of the precondition is vacuous. That the fast path
runs is shown by the runtime tests, not by the theorem.
Its sibling `subN` (`tests/AsmExternTests/SubN.lean`), subtraction with a borrow in and the borrow
out in the last limb, has the same program with `sbbq` in place of `adcq`, and the same proof; the
lemmas they share are in `tests/AsmExternTests/Limbs.lean`.
{ref "in-place-objects"}[Why the in-place assumptions hold] explains why the separation of the
data from the borrowed arguments holds for every call that Lean's compiler emits.

## CPU feature gates
%%%
tag := "cpu-gate"
%%%

`mulx` (BMI2), and `adcx` and `adox` (ADX), at 64 bits with a register or memory source, are
outside x86-64-v1. An in-place routine may use them behind a _gate_: right after the guard, two
instructions read the flag of the routine's capability set and leave through the stub when it is
0. For `mul1` (`tests/AsmExternTests/Mul1.lean`), which needs BMI2:

```
mul1:
  cmpl $1, (%rdi)
  jne .Lfallback
  cmpb $0, asm_extern__cpu_bmi2(%rip)
  je .Lfallback
  …
.Lfallback:
  jmp asm_extern__fallback_AsmExternTests_Mul1_mul1
```

Each nonempty capability set has its own flag ({name}`AsmExtern.Profile.gateFlag`):
`asm_extern__cpu_bmi2` for `[.bmi2]`, `asm_extern__cpu_adx` for `[.adx]`, and
`asm_extern__cpu_bmi2_adx` for `[.bmi2, .adx]`. The gate must be exactly these two instructions,
at this place, on the flag of the routine's set; its read of the flag is the only reference
outside the program other than the fallback symbol. The flags are bytes of the flag object
`AsmExtern.CpuFlags`, which every image that links `AsmExtern` links once, and which sets them from
`cpuid` leaf 7 when the image is initialized; until then they are 0. Nothing else is needed in the
lakefile.

The capability set is the fourth argument of the spec:

```lean -keep
open scoped AsmExtern.InPlace in
example (prog : Program) (f : ByteArray → ByteArray → UInt64 → ByteArray) : Prop :=
  ImplementsInPlace prog "mul1" "asm_extern__fallback_AsmExternTests_Mul1_mul1" [.bmi2] f
```

and the attribute checks the profile with it. The profile admits a capability row only in a
routine with the gate of a set that includes its feature, so `Profile.admitsInPlace` of `mul1`'s
program is true with `[.bmi2]` and false with `[]`. In a routine that is not in place, the
attribute refuses these rows. The attribute line is as for any in-place routine:

```
theorem mu_implements :
    ImplementsInPlace mu.prog "mul1" "asm_extern__fallback_AsmExternTests_Mul1_mul1"
      [.bmi2] mul1.proto := …

@[asm_extern mu_implements] def mul1 := mul1.proto
```

The spec holds for both values of the flag: with the flag nonzero, the fast path must compute
`f`; with the flag 0, the routine leaves through the fallback. The proof treats the flag as an
arbitrary byte outside the object. {name}`AsmExtern.CertifiedInPlace.gate_closed` states the
second case for a certified routine: from the entry, with the flag byte 0, the run reaches the
fallback symbol within 5 steps, with the registers and memory of the entry, and runs no `mulx`,
`adcx` or `adox` on the way. That a nonzero flag means the CPU has the features is an assumption
({ref "what-you-trust"}[What you trust]).

The examples are `mul1`, `addmul1` and `submul1` (`tests/AsmExternTests/Mul1.lean`,
`AddMul1.lean` and `SubMul1.lean`): a limb vector times a limb, written, added to, or subtracted
from `r`. `addmul1` and `submul1` use the set `[.bmi2, .adx]` and keep two carry chains, one in
`CF` with `adcx` and one in `OF` with `adox`. The runtime tests run each routine on both paths,
the second through a copy of the test executable with the flags forced to 0
(`tests/inplace/gate.sh`).

# `include_asm` versus inline assembly
%%%
tag := "include-asm"
%%%

There are two ways to write the program.

*Inline*, with `⸨prog| … ⸩`, as above. The assembly is next to its proof. This suits short
routines written by hand.

*From a file*, with `include_asm "f.s"`, which reads a file relative to the Lean file:

```
def prog : Program := include_asm "Max.S"
```

This suits assembly that a compiler printed, because `include_asm` accepts the directives that C
compilers put around a single function. Before the entry label (the first label outside a
`.section`) it allows `.text`, `.file`, `.ident`, alignment directives, `.globl` (or `.global`)
and `.type` for the entry, and the `.note.GNU-stack` section; inside the routine, `.cfi_*`
directives; after `.size` for the entry, only `.cfi_endproc`, `.ident`, `.addrsig`, the stack
note and read-only data.
Any other directive, a `;` statement separator, or a directive on a label's line is an error that
names the line.

A constant pool is read too: in a `.rodata` or `.rodata.*` section, before or after the routine,
or after the last instruction, labels and the data directives `.byte`, `.short`, `.value`,
`.long`, `.quad`, `.ascii`, `.asciz`, `.string` and `.zero`, with literal values. They become the
program's constants, after the code and in the order of the file ({ref "profile-admits"}[What the
profile admits]). In a data section, `.type` and `.size` for a label of the constants are dropped,
and an alignment directive becomes fill bytes up to the next multiple of its alignment, counted
from the start of the constants. A value that is not a literal, such as a jump table's `.long .L3-.L4`, is an error.

The file's path and SHA-256 are kept in the program term itself, and recorded with the
certificate.
Lean does not tell Lake which files a module read, so add the directory of assembly files to the
library's `needs`, as in the {ref "quickstart"}[Quick start]. Then editing a `.s` file
re-elaborates the library and checks the proof again.
Without it, the build detects the stale file and stops, without linking the old code, with an
error that says how to fix the lakefile.

# Object layouts
%%%
tag := "object-layouts"
%%%

The layouts of the borrowed objects, from `lean.h` (offsets in bytes from the object pointer;
the header, at 0, is never read, except for the count of an {ref "in-place"}[in-place routine]'s
owned argument, by its guard). These are the footprints of `lean_object_model`'s
{name}`LeanObjectModel.Obj.footprint`:

:::table +header
*
  * Object
  * Size field (offset)
  * Data (offset)
  * Element encoding
*
  * {name}`ByteArray`
  * `m_size` (8): the number of bytes
  * 24
  * one byte each
*
  * {name}`FloatArray`
  * `m_size` (8): the number of elements
  * 24
  * eight bytes each, a binary64 encoding
*
  * {name}`String`
  * `m_size` (8): the number of bytes plus one, for the NUL; `m_length` (24): the number of
    characters
  * 32
  * UTF-8 bytes; the NUL after them is not readable
*
  * `Array T`
  * `m_size` (8): the number of elements
  * 24
  * one eight-byte word each: for {name}`UInt8` and {name}`UInt32` the scalar `2 * x + 1`; for {name}`UInt64` and
    {name}`Float` a pointer to a box with the value at offset 8 (two elements may share a box)
:::

A loop over a {name}`String`'s bytes runs to `m_size - 1`, not to `m_length`, which is smaller as soon
as a character takes more than one byte.
{ref "borrowed-objects"}[Why the borrowed-object assumptions hold] explains why the routine may
rely on these bytes during the call.

```lean -show
end Manual.Specs
```
