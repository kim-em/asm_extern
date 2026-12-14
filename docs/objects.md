# Milestone 8 design note: borrowed Lean objects

Milestone 8 lets a `float-v1` routine take Lean objects as arguments, borrowed (`@&`) and read
only. This note covers the admitted types: `ByteArray`, `FloatArray`, `String`, and the arrays
of scalars `Array UInt8`, `Array UInt32`, `Array UInt64` and `Array Float`. It fixes the layout we rely on, the model of an
object in memory, the statement, the locality theorem that makes the footprint meaningful for a
real call, what is checked where, and what is trusted. Section numbers of the form S§n refer to
`docs/soundness.md`, F§n to `docs/floats.md`, K§n to `docs/stack.md`.

Not in scope: owned object arguments (the callee would have to release them with `lean_dec`) and
object results (an allocation). Both are calls into the runtime, which a leaf routine cannot
make, and the attribute refuses both with that reason. Stores into an object are not admitted
either: the subset check allows stores only into the stack reservation (K§3).

## 1. Scope

| Lean type | C type | Footprint (from the object pointer `p`) | Model |
|---|---|---|---|
| `@& ByteArray` | `lean_object*` | `m_size`, 8 bytes at `p + 8`; the `m_size` data bytes at `p + 24` | `leanByteArray p bs` with `bs = b.data.toList` |
| `@& FloatArray` | `lean_object*` | `m_size`, 8 bytes at `p + 8`; the `8 * m_size` data bytes at `p + 24` | `leanFloatArray p xs` with `xs = a.data.toList` |
| `@& String` | `lean_object*` | `m_size`, 8 bytes at `p + 8`; `m_length`, 8 bytes at `p + 24`; the `m_size - 1` UTF-8 bytes at `p + 32` (not the NUL after them) | `leanString p s` |
| `@& Array UInt8`, `@& Array UInt32` | `lean_object*` | `m_size`, 8 bytes at `p + 8`; the `m_size` element words at `p + 24`, each `2 * x + 1` | `leanArray p xs` with `xs = a.toList` |
| `@& Array UInt64`, `@& Array Float` | `lean_object*` | `m_size`, 8 bytes at `p + 8`; the `m_size` element words at `p + 24`; for each word `q`, the 8 bytes at `q + 8` | `leanArray p xs` with `xs = a.toList` |

An object argument is passed as a pointer, an INTEGER argument: the next free general-purpose
argument register, or, when none is left, the next stack word (K§1). It is admitted in the float
profile only (`ImplementsFloat`), since `int-v1` has no memory operand (S§7). A routine with an
object argument but no floats states its specification with `ImplementsFloat`, as a routine with
stack memory does.

## 2. Layout

The layout is that of `lean.h` in the pinned toolchain (`v4.37.0-rc2`):

```c
typedef struct {
    int      m_rc;            /* offset 0 */
    unsigned m_cs_sz:16;      /* offset 4 */
    unsigned m_other:8;       /* offset 6 */
    unsigned m_tag:8;         /* offset 7 */
} lean_object;                /* 8 bytes */

typedef struct {
    lean_object   m_header;
    size_t        m_size;     /* offset 8 */
    size_t        m_capacity; /* offset 16 */
    uint8_t       m_data[];   /* offset 24 */
} lean_sarray_object;
```

A `ByteArray` is a `lean_sarray_object` with one-byte elements: `lean_byte_array_size` is
`m_size`, and its bytes are `m_data[0 .. m_size)`. A `FloatArray` is a `lean_sarray_object`
with eight-byte elements: `lean_float_array_cptr` casts `m_data` to `double*`, so element `i`
is the `double` at `p + 24 + 8 * i`, an IEEE binary64 encoding stored little-endian.

```c
typedef struct {
    lean_object m_header;
    size_t      m_size;       /* offset 8: the bytes, and the terminating NUL */
    size_t      m_capacity;   /* offset 16 */
    size_t      m_length;     /* offset 24: the number of characters */
    char        m_data[];     /* offset 32 */
} lean_string_object;
```

A `String` is a `lean_string_object`. Two lengths are stored: `m_size` counts bytes and includes
the NUL that the runtime writes after the last byte (`lean_string_utf8_byte_size` is
`m_size - 1`), and `m_length` counts characters (`String.length` is `lean_string_length`, which
returns `m_length`). They differ as soon as a character takes more than one byte: `"L∃∀N"` has
`m_size = 9` and `m_length = 4`.

The footprint of a `ByteArray` or a `FloatArray` is `m_size` and the data bytes, and nothing
else; that of a `String` is `m_size`, `m_length` and the `m_size - 1` bytes, not the NUL. The
header is not in it: `m_rc` is the reference count, which other threads may change during the
call (a borrowed object may be shared), and the other header fields say nothing the routine
needs. `m_capacity` and the bytes after the last element are not in it either. A routine that
reads any of them cannot be proved (§6).

```c
typedef struct {
    lean_object   m_header;
    size_t        m_size;     /* offset 8 */
    size_t        m_capacity; /* offset 16 */
    lean_object * m_data[];   /* offset 24 */
} lean_array_object;

typedef struct {
    lean_object   m_header;
    lean_object * m_objs[];   /* offset 8, followed by the scalar fields */
} lean_ctor_object;
```

An `Array` is a `lean_array_object`: element `i` is the word at `p + 24 + 8 * i`, a
`lean_object*`, which holds the element boxed as Lean's compiler boxes a value of the element
type. On a 64-bit platform a `UInt8` or a `UInt32` is boxed by `lean_box` (`lean_box_uint32`
takes its 64-bit branch): the word is the scalar `2 * x + 1`, and no memory is read. A `UInt64`
is boxed by `lean_box_uint64` and a `Float` by `lean_box_float`: the word is a pointer to a
constructor object with no object fields, whose eight scalar bytes at offset 8 are the value
(`lean_ctor_get_uint64(o, 0)`, `lean_ctor_get_float(o, 0)`). Two elements may share a box. The
footprint of an array is `m_size`, the element words and, for a pointer word `q`, the eight
bytes at `q + 8`; the headers of the array and of the boxes are not in it, for the same reason
as above (a box may be shared, and its `m_rc` changes with it).

`tests/abi/lean_abi.c` asserts the offsets of `m_size`, `m_capacity` and `m_data` (and of
`m_length` for `String`), the size of the header and the types of the fields, by
`static_assert(offsetof(…))` against the toolchain's `lean.h` (S§3.3), and for `FloatArray` that
`double` is eight bytes, IEEE binary64 and stored little-endian, and that `lean_float_array_cptr`
returns a `double*`; for `Array`, that the elements are `lean_object*`, that a constructor's
fields start at offset 8, the types of `lean_box_uint64` and `lean_box_float`, and that pointers
are 64 bits so that `lean_box_uint32` is `lean_box`; so a layout change fails the build rather than the proofs. The header's
bit-fields are outside every footprint, and only the header's size is relied on.

## 3. The model and the statement

`AsmExternal/ABI/Object.lean`:

```lean
def Readable (bs : List UInt8) (a : BitVec 64) (m : Mem 64) : Prop :=
  ∃ R : Mem 64 → Prop, m =⋆ Eq (bs.At a) ⋆ R

def ObjAddr (p : BitVec 64) (n : Nat) : Prop :=
  p ≠ 0 ∧ p.toNat % 8 = 0 ∧ p.toNat + n ≤ 2 ^ 64

def leanByteArray (p : BitVec 64) (bs : List UInt8) (m : Mem 64) : Prop :=
  ObjAddr p (24 + bs.length) ∧ Readable (Int.toBytes 8 bs.length) (p + 8) m ∧
    Readable bs (p + 24) m

def wordBytes (ws : List UInt64) : List UInt8 :=
  ws.flatMap fun w => Int.toBytes 8 w.toNat

def leanFloatArray (p : BitVec 64) (xs : List Float) (m : Mem 64) : Prop :=
  ObjAddr p (24 + 8 * xs.length) ∧ Readable (Int.toBytes 8 xs.length) (p + 8) m ∧
    ∃ ws : List UInt64, ws.map Float.ofBits = xs ∧ Readable (wordBytes ws) (p + 24) m
```

The elements of a `FloatArray` are stored as some binary64 encoding of each, the words `ws`,
related to the values by `Float.ofBits`: the "in" rule for a `Float` argument (F§3.1, F§3.3). In
Lean's model there is one NaN, and `Float.ofBits` maps every NaN pattern to it; the memory of a
real `FloatArray` may hold any of them, since arithmetic produces NaNs with other signs and
payloads (x86's `0.0 / 0.0` is `0xfff8000000000000`) and the array stores what it is given. So
the model does not fix the stored bits of a NaN element, and a routine must give the same result
for every encoding: `xorBits` (§6) replaces a NaN pattern by `0x7ff8000000000000` before it uses
it, as `(Float.ofBits w).toBits = F64.canon w` requires. A model with the elements' `toBits` as
the stored bytes would describe only arrays whose NaNs are canonical, and would admit routines
that read the payload. `wordBytes_slice` gives the eight bytes of word `i` at offset `8 * i`, and
`wordBytes_inj` that the bytes determine the words.

```lean
def leanString (p : BitVec 64) (s : String) (m : Mem 64) : Prop :=
  ObjAddr p (32 + s.toByteArray.size) ∧
    Readable (Int.toBytes 8 (s.toByteArray.size + 1)) (p + 8) m ∧
    Readable (Int.toBytes 8 s.length) (p + 24) m ∧
    Readable s.toByteArray.data.toList (p + 32) m
```

A `String` is its UTF-8 bytes with a proof that they are well-formed
(`String.ofByteArray :: toByteArray, isValidUTF8`), so the model relates the memory to one Lean
value `s`: the bytes are `s.toByteArray`, `m_size` is their number plus one, and `m_length` is
`s.length`, the number of characters. The memory of an object that is not a `String` in this
sense (bytes that are not UTF-8, or an `m_length` that is not the number of characters) is not
described by any `s`, so the precondition does not hold and the specification says nothing about
such a call. That every `String` object holds valid UTF-8 with the right `m_length` is an
invariant of Lean's runtime, which Lean's own code relies on (`String.length` reads `m_length`);
§7 checks it for the runtime's constructors and §9 lists it. It is broken only by C code that
calls the unchecked constructors (`lean_mk_string_unchecked`, `lean_mk_string_from_bytes_unchecked`)
with bytes or a length that do not match; the fixture builds two such objects and checks that the
model rejects them.

The NUL after the bytes is not in the footprint: no routine needs it (the byte count is `m_size -
1`), and leaving it out means one less fact about the runtime to rely on. A routine that reads it
cannot be proved (`readNul`, §6).

```lean
class SysVBoxed (α : Type) where
  Boxed : UInt64 → α → Mem 64 → Prop

def boxedScalar (w : UInt64) (x : Nat) : Prop := w.toNat = 2 * x + 1

def boxedWord (w : UInt64) (v : UInt64) (m : Mem 64) : Prop :=
  ObjAddr w.toBitVec 16 ∧ Readable (Int.toBytes 8 v.toNat) (w.toBitVec + 8) m

def leanArray {α : Type} [SysVBoxed α] (p : BitVec 64) (xs : List α) (m : Mem 64) : Prop :=
  ObjAddr p (24 + 8 * xs.length) ∧ Readable (Int.toBytes 8 xs.length) (p + 8) m ∧
    ∃ ws : List UInt64, ws.length = xs.length ∧ Readable (wordBytes ws) (p + 24) m ∧
      ∀ i (hw : i < ws.length) (hx : i < xs.length), SysVBoxed.Boxed ws[i] xs[i] m
```

The instances: a `UInt8` or a `UInt32` element is `boxedScalar w x.toNat`; a `UInt64` element
is `boxedWord w x`; a `Float` element is `∃ v, Float.ofBits v = x ∧ boxedWord w v`, so, as in a
`FloatArray`, a box may hold any NaN pattern and a routine must canonicalize it (`xorF`, §6).
`SysVObj (Array T)` is `leanArray p a.toList m` for the four element types, by four instances
(`instSysVObjArrayUInt8` and so on); `SysVBoxed.Lawful` collects what a proof needs of an element
representation (it holds in a larger memory, and it determines the element), and gives
`leanArray.part` and `leanArray.unique`. The boxes are `Readable` facts like the rest, so they
may overlap one another and the array: a box shared by several elements is described once per
element.

`Readable` is a read-only fact: it does not separate from anything, so two of them about the same
memory may overlap, and two arguments may be the same object. `ObjAddr` records what Lean's
allocators and the compactor guarantee of every object: not null, 8-byte aligned, and the
footprint does not wrap around the address space.

`SysVFnF` (F§2.2) has a second field, `Pre : ArgRegs → Mem 64 → Prop`, which is `True` for every
scalar argument. For an object argument at pointer `p`:

* `Pre`: the caller's memory holds some value of the type at `p` (`∃ x, SysVObj.At p x m`);
* `Spec`: for every value `x` that the memory at entry holds at `p`, the rest of the
  specification holds of `f x`.

`ArgRegs` carries the memory at entry (`entryArgs t sa` sets it to `t.dmem`), from which `Spec`
reads the value. The statement puts `Pre` on the frame:

```lean
SysV.Call d (Consts prog ⋆ (StackArgs sa rsp ⋆ WithPre R (SysVFnF.Pre α (entryArgs t sa)))) ra t
```

with `WithPre R P m := R m ∧ P m`. So the frame `R` is still arbitrary, and the part of memory
that `R` describes also holds the objects. The postcondition (`SysV.Ret`) requires the frame `R`
on return, unchanged, as before: a proof shows that the routine does not write the objects.

A proof reads an object through `SysV.Call.pre`, which gives a part `m'` of the entry memory with
`Pre m'`, and `leanByteArray.part`, which carries the `Readable` facts to the whole memory. Each
load from the object then has the bounds goal of `FloatStep.consts_slice`: that the loaded span
lies inside the data. The value of the argument comes from `leanByteArray.unique`: memory holds at
most one `ByteArray` at a pointer. For a `FloatArray` these are `leanFloatArray.part` and
`leanFloatArray.unique`, for a `String` `leanString.part` and `leanString.unique` (the size field
gives the number of bytes, and the bytes give the string).

`asm_vcgen` takes these steps (`ImplementsFloat.introObj`, for a routine without a stack budget or
stack arguments). It introduces the value of each object argument `x` under the binder's name,
with `h_x : SysVObj.At p x t.dmem` and the facts it unfolds to: `h_x_mem₁`, `h_x_mem₂`, … for
the bytes (`(Eq (bs.At a) ⋆ R_xᵢ) t.dmem`), and `h_x_1`, `h_x_2`, … for the others (the bounds
of `ObjAddr`, and for a `FloatArray` the words and their number). At an integer or SSE load, it
reads from the fact whose address is part of the load's address (`pickObj`: the same registers,
and the largest constant offset not above the load's), with the offset as a sum of registers and
a constant. The bounds goal of the load (`offset + width ≤ bs.length`) is tried with `omega` and
`bv_omega`, with the branch conditions in terms of the fields, and left, tagged `bound`, if they
do not close it. A word field reads back as its value (`ofInt_ofBytes_toBytes`), a byte as
`bs[i]?.getD 0`, and a word of a `FloatArray` at `8 * i` as `ws[i]?.getD 0`. In the functional
goal the argument is identified with the introduced value by `SysVObj.Lawful.unique`.
`byteSize`, `length64`, `sizeSum` and `byteAt` are proved this way, and `sizeXmm` reads the size
field of a `ByteArray` with `movsd`. The boxes of an `Array` of `UInt64` or `Float` are not byte
facts (they are under a `∀`), so `asm_vcgen` does not read them.

## 4. Locality

`ImplementsFloat` quantifies over the frame `R`, and the first-return theorem
(`CertifiedFloat.firstReturn`, F§6.3) allows an indexed load to read any byte of the memory at
entry. With an object argument, a real call's memory is much larger than the footprint: it holds
the object's header (whose `m_rc` may change), the rest of the heap and everything else mapped.
That the routine's reads stay inside the footprint is `CertifiedFloat.firstReturn_frame`
(`AsmExternal/Access/Frame.lean`):

```lean
theorem CertifiedFloat.firstReturn_frame (c : CertifiedFloat lit entry f stack stackArgs)
    … (t : MachineData) (ht : SysV.Call stack (… WithPre R (SysVFnF.Pre α (entryArgs t sa))) ra t)
    (X : Mem 64) :
    FirstReturnF lit.toExecutable (readSpan lit t.dmem …) (InRes …)
      (fun m' => ∃ m, Keep … t.dmem m ∧ m' = X.union m) ra (Frame.frame X t) ht.1 …
      (fun st' => ∃ st, (SysV.Ret … ∧ SysVFnF.Spec f (entryArgs t sa) st.data) ∧
        st' = ⟨Frame.frame X st.data, st.pc⟩)
      ⟨Frame.frame X t, L.start⟩
```

`Frame.frame X t` is `t` with the memory `X` added (where both have a byte, `t`'s is kept). Take
`t` with the empty frame (`R` the object footprints only), and any memory `X`: every run from
`frame X t`, up to the first `ret`, reads only spans that `readSpan lit t.dmem` allows (the
constants, the stack, the bytes of `t.dmem`, so the footprint), writes only the reservation, and
returns in the frame of a state that satisfies the postcondition from `t`. The bytes of `X` that
`t.dmem` does not have, the header among them, are never read, so their values, and any change to
them during the call, do not matter.

The proof is a simulation between the effect tree of an instruction in `s` and in `frame X s`
(`Frame.Sub`): a load that succeeds in `s.dmem` reads the same bytes in `X.union s.dmem`
(`loadInt_union`), a store commutes with adding `X` (`storeInt_union`), the read and write
requests are the same, and a failure in the small tree may be matched by anything, since the run
from `t` is known not to fail. It is proved for every general-purpose `Operation` (`sub_op`) and
for every SSE operation that `float-v1` admits (`sub_avxop`), and lifted to `FirstReturnF` by
induction. No change to Kraken is needed: the theorem is over Kraken's definitions, in this
repository.

This also closes the locality item of F§6.3 for indexed loads of the constants (S§15).

## 5. Non-vacuity

`ImplementsFloat.exists_run_byteArray` (`AsmExternal/NonVacuityObject.lean`): for a signature
whose first argument is a borrowed `ByteArray` and whose other arguments require nothing of
memory, a proof of `ImplementsFloat` gives an entry state with `rdi = 2^33` and an empty
`ByteArray`'s footprint there (its `m_size`, eight zero bytes at `2^33 + 8`), satisfying the call
precondition with that footprint as the frame, from which every execution returns. So the object
precondition is satisfiable, and the statement is about at least one run.
`ImplementsFloat.eventually_obj` is the same run for any object type as the first argument,
from a footprint `O` for it at `2^33` (`ObjMemAbove O`: no byte of it below `2^33`, where the
rest of the entry state lies), stated for the layout `mkFloatLayout`; the regressions of §6 use
it. For an empty array of either type `O` is the eight zero bytes of `m_size`
(`leanByteArray_empty`, `leanFloatArray_empty`, and `leanArray_empty` for an `Array` of any
element type); for the empty `String` it is `m_size = 1` and `m_length = 0` (`emptyStringMem`,
`leanString_empty`).

## 6. Regressions

`tests/AsmExternalTests/Objects.lean`:

* **Aliased pair.** `sizeSum (a b : @& ByteArray) : UInt64` reads both size fields. Its
  specification is proved from two `leanByteArray` facts about the same memory, which nothing
  keeps apart, so it holds when `a` and `b` are the same object; `Main` and `tests/objects` call it
  that way. It is proved by `asm_vcgen` and by hand (`sizeSum_spec_by_hand`).
* **An indexed byte.** `byteAt (a : @& ByteArray) (i : UInt64) : UInt8` compares `i` with the
  size and loads `movb 24(%rdi,%rsi), %al`. `asm_vcgen` closes the bounds goal from the branch
  condition; `Main` calls it inside, at and past the end.
* **Out-of-footprint read.** `readRc` loads `m_rc` (`movl (%rdi), %eax`). It passes the subset
  check (`readRc_admits`), and `readRc_not` proves that no specification holds of it: from the
  entry state of §5, its load leaves the memory.
* **Boundary-crossing read.** `readCross` loads eight bytes from offset 12: four bytes of `m_size`
  and four of `m_capacity`. `readCross_not` proves that no specification holds of it.
* **Read past the end.** `readPast` loads the first data byte of an array that may be empty.
  `readPast_not`. `readPastF` loads the first element of a `FloatArray` that may be empty (`movq
  24(%rdi), %rax`); `readPastF_not`.
* **A loop over a `FloatArray`.** `xorBits (a : @& FloatArray) : UInt64` xors the bit patterns
  (`Float.toBits`) of the elements. It loads element `i` with `movq 24(%rdi,%rdx,8), %r9`,
  replaces a NaN pattern by `0x7ff8000000000000` (§3), and its specification is proved with the
  loop invariant `rax = xorTake xs i`. `Main` calls it on NaNs computed at run time and
  `tests/objects` on arrays in which every seventh element is a NaN with a random sign and
  payload.
* **Strings: bytes and characters.** `byteSize (s : @& String) : UInt64` returns
  `s.utf8ByteSize` (`m_size - 1`), `length64` returns `s.length` (`m_length`), and `leadBytes`
  loops over the `m_size - 1` bytes (`movb 32(%rdi,%rdx), %r9b`) counting those that do not start
  with the bits `10`; its specification, proved with a loop invariant, is in terms of the bytes
  only. On a valid string `leadBytes` and `length64` agree; the fixtures compare the two on every
  string they build, which checks `m_length` against the bytes independently of the runtime.
* **Read past the end of a string.** `readNul` loads the byte at offset 32 of a string that may be
  empty: its NUL terminator. `readNul_not`.
* **Arrays of scalars** (`tests/AsmExternalTests/Arrays.lean`). `sumU8` and `sumU32`, one
  program over an `Array UInt8` or an `Array UInt32`, add `w >>> 1` for each element word `w`;
  `sumBoxed_impl` proves it for any element type whose box `w` has `w >>> 1` the element's value.
  `sumU64` loads each element word and then the eight bytes at offset 8 of the box it points to.
  `xorF` does the same over an `Array Float` and canonicalizes NaN patterns, as `xorBits` does.
  All are proved with loop invariants. `readPastA` loads the first element word of an array that
  may be empty; `readPastA_not`. `readBoxRc` loads the first element word of an `Array UInt64`
  and then the header of its box: from the entry state of §5 with the footprint of `#[0]`
  (`boxMem`: `m_size`, the element word and the box's value, not its header), the second load
  leaves the memory, and `readBoxRc_not` proves that no specification holds of it.
* **Refusals.** An owned object argument and an object result are refused by the
  attribute, with the reason (`#guard_msgs`).
* **Read-only mapping** (a positive test). §7.

## 7. Runtime-to-model fixtures

The model must describe the objects the runtime makes. For each admitted type, before the
attribute accepts it:

* **Each allocator.** `tests/objects/objects.c` allocates `ByteArray`s with `lean_alloc_sarray`
  at sizes on both sides of mimalloc's small-size limit (`MI_SMALL_SIZE_MAX`) and of
  `LEAN_MAX_SMALL_OBJECT_SIZE`, so through each of the runtime's allocation paths, and checks
  that the bytes at the pointer are those of `leanByteArray` (nonzero 8-aligned pointer, `m_size`
  as eight little-endian bytes at offset 8, the data at offset 24). It calls `fnv1a` and
  `sizeSum` (with an aliased pair) on each, against reference implementations in C. It does the
  same for `FloatArray`s (`lean_alloc_sarray(8, n, n)`, filled through `lean_float_array_cptr`)
  at object sizes on both sides of the same limits: the bytes are those of `leanFloatArray`, each
  stored word as eight little-endian bytes, and `xorBits` agrees with a reference in C.
* **The compacted form.** `examples/FNV1a/FNV1aDemo.lean` writes arrays with Lean's compactor
  (`saveModuleData`, the `.olean` format), maps them back (`readModuleData`) and compares
  `ByteArray.fnv1a` with the Lean prototype on them. Where the mapping succeeds (it does on
  Linux), the region is a read-only mapping of the file. `tests/AsmExternalTests/Main.lean` (run
  by `lake test`) does the same for `FloatArray`s, from empty to 100000 elements, comparing
  `xorBits` with its prototype and the elements' bit patterns with the originals.
* **Strings.** `tests/objects/objects.c` builds strings with the runtime's constructors
  (`lean_mk_string`, `lean_mk_string_from_bytes`) from random UTF-8 of one- to four-byte
  characters, at byte sizes on both sides of the same limits, from invalid input (which the
  constructors replace by U+FFFD), with NULs inside, by `lean_string_push` (in place and
  reallocating), `lean_string_append` and `lean_string_utf8_extract`. On each it checks the model
  from the bytes alone: `m_size - 1` bytes of well-formed UTF-8 (no overlong forms, surrogates or
  values above U+10FFFF), and `m_length` their number of code points; and it calls `byteSize`,
  `length64` and `leadBytes` against those counts. Two objects built with the unchecked
  constructors, one with invalid bytes and one with a wrong `m_length`, are rejected by the
  model check (negative controls). `lake test` calls the routines on literals (whose
  `m_length` the compiler computes), on about two thousand strings built by Lean code (`push`,
  `++`, `intercalate`, `map`, `replace`, `String.fromUTF8?`, `String.ofList`) and on strings in a
  compacted region (the same region as its `FloatArray`s, mapped read-only), against
  `s.toList.length`, which decodes the bytes.
* **A genuinely read-only mapping.** `tests/objects/objects.c` also builds objects by hand in an
  anonymous mapping, made read-only (`PROT_READ`), with the data ending against an inaccessible
  page (within 7 bytes, to keep the pointer 8-aligned; exactly, when the size is a multiple of 8,
  so always for a `FloatArray`), and separately with the header on an inaccessible page, for
  every type. A string's bytes are placed with no NUL after them, so its last byte is the last
  readable byte when the size is a multiple of 8. The fixture first checks that reading the
  inaccessible byte faults; the verified routines then run on these objects and return the
  reference results. So a routine that reads only its footprint runs on an object whose header
  cannot be read at all.

* **Arrays of scalars.** `tests/objects/objects.c` builds arrays of the four element types with
  `lean_alloc_array`, and with `lean_array_push` from an empty array (which reallocates), at
  object sizes on both sides of the same limits, boxing each element as the compiler does
  (`lean_box`, `lean_box_uint32`, `lean_box_uint64`, `lean_box_float`, with NaNs of random sign
  and payload) and sharing every fifth element's box with the one before. It checks the model
  from the bytes alone (each word `2 * x + 1`, or a nonzero 8-aligned pointer to the value at
  offset 8) and calls the four routines against references in C. Two negative controls: an
  `Array UInt64` holding a scalar box and an `Array UInt8` holding a pointer are rejected by the
  model check. In read-only mappings, arrays are placed with their header on an inaccessible
  page or their words against one, and, for `UInt64` and `Float`, the boxes after another
  inaccessible page that holds the header of box 0, with up to 64 boxes shared by the elements.
  `lake test` calls the routines on literals, on arrays of every length up to 600 and of 65536
  and 1000000 elements built by Lean code, on an array whose elements are all one box
  (`Array.replicate`), on boxes of values and NaNs computed at run time, and on arrays in the
  compacted region, against the prototypes.

`tests/objects/run.sh` also checks the prototypes that `objects.c` declares against the C that
Lean generates for the three modules: a borrowed object is `lean_object*`.

The strings in the fixtures all come out as the model says. The cases looked at and why they
cannot break it: `lean_string_push` updates `m_size`, `m_length` and the bytes in place, but only
when the string is exclusive, which a borrowed argument is not while its caller is busy with the
call (§9); the validating constructors repair invalid input rather than store it; the compiler
emits string literals with `lean_mk_string_unchecked` and a length it computes, which the
literals in `lake test` check.

## 8. Signature, manifest and reader

* **Classification** (`AsmExternal/Classify.lean`). A parameter whose type is one of
  `Manifest.objectTypes` (`ByteArray`, `FloatArray`, `String`, and `Array T` for `T` one of
  `UInt8`, `UInt32`, `UInt64` and `Float`) is an object parameter. An array type is recorded as
  the name `Array.T` (`objectTypeName?`, `objectTypeExpr`), and printed as `Array T`.
  It must be borrowed: Lean's compiler records `@&` as the parameter's `borrow` flag, and an
  owned one is refused with the hint `(b : @& ByteArray)`. An object result is refused. An object
  inside a structure is not a scalar and is refused as before.
* **Instances.** The canonical instances are `instSysVFnFArgObj` (and `instSysVFnFArgObjPi` for a
  dependent arrow), over `SysVObj` with the instances `instSysVObjByteArray`,
  `instSysVObjFloatArray`, `instSysVObjString` and `instSysVObjArrayUInt8`, `…UInt32`,
  `…UInt64` and `…Float`. The attribute builds the expected instance
  from the signature and compares it with the specification's, as for scalars (S§10).
* **Manifest** (S§8.1). Version 3 adds the parameter kind `object`, with `type` the object type's
  name, `lean` empty, `c` `lean_object*` and the impure type `obj`; object parameters are
  INTEGER arguments for the counts. The decoder refuses an object type outside `objectTypes`, an
  owned object parameter, an object result and an object parameter in an `int-v1` manifest.
* **Lowering** (S§10). The attribute's lowering check requires the compiler's pure parameter type
  to be the object type (for an array, `Array T` itself) and its `borrow` flag to be set (so `compiler.ignoreBorrowAnnotation` is
  caught, as for scalars). The reader requires the final (impure) parameter type to be `obj` and
  maps it to `lean_object*` when it rebuilds the prototype; the image check compares every
  caller's prototype with that one (S§9.3).
* **Subset.** A `mov` of any width from memory into a register is admitted (F§5), so that a
  routine can read one byte of an object (`movb 24(%rdi,%rdx), %r9b`) or one element of a
  `FloatArray` (`movq 24(%rdi,%rdx,8), %r9`).

## 9. What is trusted (S§14)

| Trusted | Why |
|---|---|
| The layout of §2 | the model is stated over it, for a `FloatArray` with each element stored as a binary64 encoding of it, related by `Float.ofBits` as for a `Float` argument (F§3.3). The offsets and field types are asserted against the toolchain's `lean.h` by `tests/abi`, and the runtime's objects are compared with the model by `tests/objects` and the demo (§7) |
| A `String` object holds well-formed UTF-8, `m_size` is its number of bytes plus one and `m_length` its number of characters | Lean's runtime keeps this invariant and Lean's code relies on it; the model describes only such objects (§3), and the fixtures check it for the runtime's constructors, for strings built by Lean code and for compacted strings (§7). C code that calls the unchecked constructors with mismatched arguments can break it |
| A borrowed object argument is a live object of its type, and its footprint does not change during the call | the precondition describes the footprint at entry as part of the caller's memory and the postcondition requires it unchanged. Lean's compiler passes a borrowed argument only while the caller holds a reference, so the object is not freed; an object is updated in place only when its reference count is one, by the thread that holds that reference, which is the calling thread, busy with the call. The boxes of an array's elements are referenced by the array, so they live as long as it does, and no box is updated in place while the array holds it. `m_rc` may change (another thread may take or drop a reference to a shared object), and is outside the footprint (§4) |
| An element of an `Array UInt8` or `Array UInt32` is the scalar `lean_box(x)`, and one of an `Array UInt64` or `Array Float` points to a box with the value at offset 8 | the boxing that Lean's compiler emits for these types on a 64-bit platform (`lean_box`, `lean_box_uint32`, `lean_box_uint64`, `lean_box_float` in `lean.h`); the field offsets are asserted by `tests/abi`, and the fixtures check the boxing for arrays from the runtime, from Lean code (including literals and `replicate`) and from the compactor (§7) |
| Objects are 8-byte aligned and their footprint does not wrap | `ObjAddr`; Lean's allocators and its compactor align every object to 8 bytes; checked at run time by the fixtures for each allocator and for the compacted form |

The locality of Kraken's semantics, which F§10 and the README listed as unproved for indexed
loads, is no longer trusted: it is `CertifiedFloat.firstReturn_frame` (§4).

## 10. Backlog

| Item | What | When |
|---|---|---|
| other element types | `Array` of `UInt16`, the signed integers, `USize`, `Bool`, `Char` or `Float32`, and arrays of other objects: an instance of `SysVBoxed` each, with its boxing asserted and checked by fixtures as for the four admitted types | on demand |
| a proved `leadBytes = length` | a theorem that the number of non-continuation bytes of `s.toByteArray` is `s.length`, so that the agreement of `leadBytes` and `length64` that the fixtures test is also a consequence of the model | on demand |
| owned objects, object results | `lean_dec`, `lean_is_exclusive`, in-place update, allocation; need an allocator contract and reference-count invariants | after milestone 8 |
| the compacted form from C | build a compacted region from C (the compactor is not part of `lean.h`); today it is covered from Lean (§7) | on demand |
| `asm_vcgen` for more object loads | the boxes of an `Array UInt64` or `Array Float` (a load through an element word); objects together with a stack budget or stack arguments; an index offset `x * 8` as `8 * x.toNat` when the bounds goal gives that it does not wrap | on demand |
