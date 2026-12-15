/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import VersoManual
import Manual.Imports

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
This chapter explains what the spec says, walks through a proof, shows how `asm_extern def` writes
all of it in one command, and shows the two ways to supply the assembly.

# What `Implements` says

The spec of a routine is a theorem of the form

```lean -keep
example (prog : Program) (f : UInt64 → UInt64) : Prop :=
  Implements prog "entry" f
```

where `prog` is a Kraken `Program`, `"entry"` is the label where the routine starts, and `f` is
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

 * *Every execution.* Kraken's `Eventually` is total correctness: every path terminates, and
   where the machine leaves a value undefined, the proof must work for every choice.
 * *Narrow types.* Arguments narrower than 64 bits only fix the low bits of their register (the
   rest is garbage, as the ABI allows), and a narrow result only needs to be right in the low bits
   of `rax`. A `Bool` is a `uint8_t` that is 0 or 1.
 * *The stack budget.* `Implements` takes an optional stack budget, `Implements (stack := d) prog
   "entry" f`, with a default of 0. It is the number of bytes below the return address that the
   routine may use. It must be at most 128, the size of the System V ABI's _red zone_, which
   signal handlers leave alone. A routine never moves `rsp` (except by its final `ret`), and a
   budget above 128 makes the theorem unprovable, so no choice of budget makes the statement
   vacuous. A float-profile routine may store into this reservation and load from it, at
   `disp(%rsp)` (`docs/stack.md` in the repository).
 * *Nothing else is touched.* Since the caller's memory is an arbitrary frame that must come back
   unchanged, a routine can only read and write its own return slot and stack budget (and, in
   the float profile, read its stack arguments).
   (Kraken gives back the return slot as eight bytes of unspecified value.)

The library also proves that the statement is not vacuous.
For every budget up to 128 there is a machine state satisfying the call precondition, and the
attribute builds a concrete layout of the program, so a proof of `Implements` describes at least
one real run of the model.

# Walking through `double`

The prototype and the program are:

```lean
def double_prototype (x : UInt64) : UInt64 := x + x

def prog : Program := ⸨prog|
double:
  leaq (%rdi,%rdi), %rax
  ret⸩
```

The `⸨prog| … ⸩` syntax parses AT&T assembly at elaboration time into a `Program` value: a list
of labels and instructions that Kraken gives a semantics to.

The spec and its proof are:

```lean
theorem double_spec : Implements prog "double" double_prototype := by asm_vcgen
```

`asm_vcgen` runs the program symbolically and proves the calling convention. That leaves one
goal, `x.toBitVec + x.toBitVec = (double_prototype x).toBitVec` for every `x`, which `simp`
closes. When `simp` does not close the goal, `asm_vcgen` leaves it as the only goal, and a
closing tactic such as `grind` or `bv_omega` follows ({ref "examples"}[Examples]).

## What `asm_vcgen` does

The same proof, written out:

```lean
example : Implements prog "double" double_prototype := by
  refine Implements.intro (stack := 0) (spec := fun R ra => ?_)
  rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? rfl]
  rintro t ⟨-, hdf, hmem⟩
  sym => kstep; tactic =>
  refine Eventually.done _ ⟨?_, ⟨?_, hdf, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩, ?_⟩
  · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
  · simp (config := { zetaDelta := true })
  · exact Owned.intro hmem (Int.toBytes_length _ _)
  · simp (config := { zetaDelta := true }) [argRegs, double_prototype, ← UInt64.toBitVec_inj]
    intro x hx
    rw [hx]
```

 1. `Implements.intro` fixes the stack budget at 0 and checks by `decide` that it is at most 128
    and that the label `double` exists. The `rw` unfolds the call specification, for an
    arbitrary caller frame `R` and return address `ra`. `rintro` introduces the entry state `t`,
    the clear direction flag `hdf`, and the memory at entry `hmem`: the return slot, the stack
    budget and the caller's frame `R`.
 2. `sym => kstep` is Kraken's symbolic execution. It steps through `leaq` and `ret` and leaves
    the state after the `ret`.
 3. `Eventually.done` splits the postcondition. The direction flag is `hdf`, and the six `rfl`s
    hold because the callee-saved registers were not written. The three bullets show that `ret`
    jumped to `ra`, that `rsp` is its entry value plus 8, and that memory is the caller's frame
    with the return slot given back.
 4. The last bullet is the functional goal: `rax` holds `rdi + rdi`, which is
    `double_prototype x` for every `x` held in `rdi`.

Steps 1 to 3 are the same for every leaf routine that makes no memory access other than its
`ret`, and `asm_vcgen` does them. At a conditional jump it splits the path, names the branch
condition `hb₁`, `hb₂`, …, and does them on each side, until the two sides meet again; there it
joins them, and a register the sides set differently becomes a value `x` with
`hx : x = if c then a else b`. For step 4 it introduces the prototype's arguments under their own
names, replaces each argument register by its argument, and states the goal in `BitVec`. The
values the instructions compute stay variables named after their register, `rax₁`, `rax₂`, …,
each with its definition as a hypothesis, unless they are used once. It then tries `simp` with the prototype's definition, `simp_all` and `decide`. It reports an
error for a routine with a loop, a call or a memory access, and for one that changes a
callee-saved register.

The last declaration is the attribute:

```lean -keep
@[asm_extern double_spec] def double := double_prototype
```

`@[asm_extern double_spec]` checks that `double` is defined as its prototype, that the spec is
about that prototype and uses no axioms beyond the standard three (`propext`, `Classical.choice`
and `Quot.sound`), and that the program is in the supported subset. It then evaluates the program
once, has the kernel check that the result is a fixed literal, and stores a certificate about that
literal. The build emits assembly from the literal alone.

# The command form: `asm_extern def`
%%%
tag := "asm-extern-def"
%%%

`asm_extern def` writes the four declarations in one command:

```lean
asm_extern def addThree (x : UInt64) : UInt64 := x + 3
  implemented_by ⸨prog|
add_three:
  leaq 3(%rdi), %rax
  ret⸩ at "add_three"
  proof by asm_vcgen
```

It adds `addThree.prototype`, defined by the body; `addThree.prog`, the program; the theorem
`addThree.spec`, proved by the term after `proof`; and `addThree`, defined as
`addThree.prototype` and marked `@[asm_extern addThree.spec]`:

```lean
example : addThree.prototype = fun x => x + 3 := rfl
example : Implements addThree.prog "add_three" addThree.prototype := addThree.spec
```

The program may be any term of type `Program`, such as `include_asm "f.s"`. If it is a name, the
command uses it as it is and adds no `addThree.prog`, so that lemmas about the named program
apply to the spec's goal; a long proof with lemmas of its own is easier to write that way.

The statement is `Implements` or, if the signature needs it (a `Float32`, `Float` or object
argument or result, or arguments on the stack), `ImplementsFloat` with the signature's number of
stack argument words. Two options after the entry label change it: `(stack := d)` sets the stack
budget, and `(profile := float)` states `ImplementsFloat` for an integer signature, for a routine
that uses its stack reservation.

The doc comment and attributes go to `addThree`, the visibility (`private`) to all four
declarations. Nothing is checked by the command itself: the attribute checks everything it checks
for the long form, and its errors are reported on `asm_extern def addThree`.

# Supported signatures

`@[asm_extern spec] def foo := P` needs `foo` to be defined as its prototype `P` (or its
eta-expansion). Each argument and the result must have one of the types below, and arguments may
be borrowed (`@&`).

| Lean type | Passed as (C type) | Register |
|---|---|---|
| `UInt8`, `UInt16`, `UInt32`, `UInt64` | `uint8_t` … `uint64_t` | general-purpose |
| `Bool` | `uint8_t`, 0 or 1 | general-purpose |
| `USize` | `size_t` | general-purpose |
| `Int8`, `Int16`, `Int32`, `Int64` | the unsigned type of the same width: the two's-complement bits | general-purpose |
| `ISize` | `size_t` | general-purpose |
| `Char` | `uint32_t`, the scalar value | general-purpose |
| an enumeration | `uint8_t` (fewer than 256 constructors), `uint16_t` or `uint32_t`: the constructor index | general-purpose |
| a structure with one relevant field, such as `Subtype` | the field | the field's |
| a `Prop` | nothing: the argument is erased | none |
| `(α : Type)` | nothing: the argument is erased | none |
| `Float32` | `float` | `xmm`, low 32 bits |
| `Float` | `double` | `xmm`, low 64 bits |
| `@& ByteArray` (borrowed) | `lean_object*` | general-purpose (a pointer) |
| `@& FloatArray` (borrowed) | `lean_object*` | general-purpose (a pointer) |
| `@& String` (borrowed) | `lean_object*` | general-purpose (a pointer) |
| `@& Array T` (borrowed), `T` one of `UInt8`, `UInt32`, `UInt64`, `Float` | `lean_object*` | general-purpose (a pointer) |

Integer arguments go in `rdi`, `rsi`, `rdx`, `rcx`, `r8` and `r9`, at most six of them, and an
integer result in `rax`. In the float profile, the arguments for which no register of their class
is left go on the stack, one eight-byte word each, in argument order, from `8(%rsp)` up; the spec
states their number, `ImplementsFloat (stackArgs := k) prog "entry" f`, and the attribute checks
it against the signature. `Float32` and `Float` arguments go in `xmm0`–`xmm7`, counted separately,
and need the float profile: the spec states `ImplementsFloat` instead of `Implements`, and a
`Float32` or `Float` result is in `xmm0`. There must be at least one argument that is not a
`Prop`. `USize` and `ISize` are accepted only when `System.Platform.numBits` is 64.

A `USize` is passed as its zero extension to 64 bits. The kernel does not know the platform's
width, so a spec about `USize` addition, which wraps at `2^32` on a 32-bit platform and at `2^64`
on a 64-bit one, can only be proved under the premise `System.Platform.numBits = 64`. The spec may
state it; `asm_vcgen` introduces it as `h_bits`, and `usize_toUInt64_add`, `usize_toUInt64_sub`
and `usize_toUInt64_mul` use it:

```lean
def usizeAdd_prototype (x y : USize) : USize := x + y

def usizeAddProg : Program := ⸨prog|
usize_add:
  leaq (%rdi,%rsi), %rax
  ret⸩

theorem usizeAdd_spec :
    System.Platform.numBits = 64 → Implements usizeAddProg "usize_add" usizeAdd_prototype := by
  asm_vcgen
  rw [usizeAdd_prototype, usize_toUInt64_add h_bits, UInt64.toBitVec_add]
```

The certificate of a routine with `USize` or `ISize` in its signature is under the premise
whether or not the spec has it, and the build's configuration check establishes it for the
runtime that the image links. A spec without the premise must hold at both widths, which bitwise
operations, comparisons and constants do.

A borrowed `@& ByteArray` argument is a pointer to the Lean object, and needs the float profile.
The routine may read the object's size (eight bytes at offset 8) and its bytes (from offset 24),
and nothing else of it: not the header, whose reference count other threads may change. It may
not write the object. In the spec, the object is a read-only fact about the memory at entry,
`leanByteArray p bs`, which a proof obtains from the call precondition; each load from it leaves
a goal that the loaded bytes lie inside the array. `asm_vcgen` does this: it introduces the
array under the argument's name, with its facts `h_a_mem₁` (the size) and `h_a_mem₂` (the
bytes), reads each load from the one whose address it falls in, and closes the bounds goal with
`omega` when it can, using the branch conditions; otherwise it leaves it, tagged `bound`. An owned `ByteArray` (the routine would have to
release it) and a `ByteArray` result (an allocation) are refused. The example
{ref "fnv1a"}[FNV-1a] reads a `ByteArray` in a loop.

A borrowed `@& FloatArray` is the same object with eight-byte elements: its size at offset 8 and
element `i` at offset `24 + 8 * i`. In the spec it is `leanFloatArray p xs`: the memory holds
words `ws`, eight bytes each, with `ws.map Float.ofBits = xs`. As for a `Float` argument, an
element may be stored as any encoding of its value, so a NaN element may have any sign and
payload, and the routine's result must not depend on them.

A borrowed `@& String` stores two lengths: `m_size` at offset 8 is the number of bytes plus one
(for the NUL that follows them), and `m_length` at offset 24 is the number of characters; the
UTF-8 bytes start at offset 32. In the spec it is `leanString p s`: the bytes are
`s.toByteArray`, `m_size` is `s.utf8ByteSize + 1` and `m_length` is `s.length`. A loop over the
bytes runs to `m_size - 1`, not to `m_length`, which is smaller as soon as a character takes more
than one byte. The NUL is not part of the footprint, so a routine may not read it.

A borrowed `@& Array UInt8`, `@& Array UInt32`, `@& Array UInt64` or `@& Array Float` has its
size at offset 8 and, from offset 24, one eight-byte word per element, the element boxed as
Lean boxes it. A `UInt8` or `UInt32` word is the scalar `2 * x + 1`, so the routine shifts it
right by one. A `UInt64` or `Float` word is a pointer to a box whose eight bytes at offset 8 are
the value; the routine may read those bytes but not the box's header. In the spec it is
`leanArray p xs`, with `xs = a.toList`; as in a `FloatArray`, a `Float` box may hold any NaN
pattern. Two elements may share a box.

An *enumeration* is an inductive type with at least two constructors, none of which takes an
argument other than a proof. A *structure with one relevant field* has exactly one field that is
not a proof or a type; the field must have an integer type from this table (possibly another such
structure). Both need an instance of `SysVScalar` that says how they are passed. The library has
one for `Ordering` and for `Subtype`; for your own types, write it with `SysVScalar.enum` or
`SysVScalar.ofField`:

```lean
inductive Color | red | green | blue

instance : SysVScalar Color := .enum Color 8 Color.ctorIdx

structure Meters where
  val : UInt64

instance : SysVScalar Meters := .ofField Meters.val
```

The width given to `.enum` is 8, 16 or 32, as in the table, and the index is the type's
`ctorIdx`. The attribute checks that the instance is this one.

A `Prop` argument costs nothing at the call, and its proof is a hypothesis in the functional goal.
In this routine, `movl` keeps only the low 32 bits, which is right because of `h`:

```lean
def low32_prototype (x : UInt64) (_h : x.toNat < 2 ^ 32) : UInt64 := x

def low32Prog : Program := ⸨prog|
low32:
  movl %edi, %eax
  ret⸩

theorem low32_spec : Implements low32Prog "low32" low32_prototype := by
  asm_vcgen
  simp only [low32_prototype]
  apply BitVec.eq_of_toNat_eq
  simp at _h ⊢
  omega

@[asm_extern low32_spec] def low32 := low32_prototype
```

The proposition is a hypothesis of the result only. The routine must still return, without
faulting, for every value of the argument registers, so it cannot use the hypothesis to skip a
check that keeps it from faulting (a division by zero, say). A `Subtype` argument works the same
way, with the property in the argument's type.

Some types are refused, with an error that says why:

 * `Unit`, and any other type with one constructor and no relevant fields, is passed as a boxed
   `lean_object*` that carries no information.
 * A monadic type such as `IO UInt64` or `BaseIO UInt64`: write the prototype as a pure function
   and lift it with `pure` where it is used.
 * A function argument (a closure), `Thunk` or `Task`: using one needs a call into the runtime,
   which a routine cannot make.
 * A type argument other than `(α : Type)`, such as `(f : Type → Type)` or `(α : Type 1)`.
 * Any other type, such as `Nat`, `Option UInt64` or a structure with two fields, is passed as a
   `lean_object*`. Borrowed `ByteArray`, `FloatArray`, `String` and `Array UInt8`, `UInt32`,
   `UInt64` and `Float` arguments are supported (above); other Lean objects are on {ref "roadmap"}[the roadmap].

The program must be in the _integer profile_: register operands only, no writes to `rsp`, no
calls or indirect jumps, x86-64-v1 instructions, unique labels, and a final `ret`.
The attribute checks this with a decision procedure that the kernel evaluates.
The same check can be stated and proved directly:

```lean
theorem double_admits : IntProfile.admits prog "double" = true := by decide +kernel
```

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
compilers put around a single function. Before the entry label (the first label) it allows
`.text`, `.file`, `.ident`, alignment directives, `.globl` and `.type` for the entry, and the
`.note.GNU-stack` section; inside the routine, `.cfi_*` directives; after `.size` for the entry,
only `.cfi_endproc`, `.ident` and the stack note.
Any other directive, a `;` statement separator, or a directive on a label's line is an error that
names the line.

The file's path and SHA-256 are kept in the program term itself, and recorded with the
certificate.
Lean does not tell Lake which files a module read, so add the directory of assembly files to the
library's `needs`, as in the {ref "quickstart"}[Quick start]. Then editing a `.s` file
re-elaborates the library and checks the proof again.
Without it, the build detects the stale file and stops, without linking the old code, with an
error that says how to fix the lakefile.

```lean -show
end Manual.Specs
```
