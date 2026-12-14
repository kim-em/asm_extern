# Milestone 8 design note: borrowed Lean objects

Milestone 8 lets a `float-v1` routine take Lean objects as arguments, borrowed (`@&`) and read
only. This note covers `ByteArray` and `FloatArray`, the admitted types; `String` and arrays of
scalars follow, each added here once admitted. It fixes the layout we rely on, the model of an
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

The footprint of a `ByteArray` or a `FloatArray` is `m_size` and the data bytes, and nothing
else. The header is not in it: `m_rc` is the reference count, which other threads may change
during the call (a borrowed object may be shared), and the other header fields say nothing the
routine needs. `m_capacity` and the bytes after the last element are not in it either. A routine
that reads any of them cannot be proved (§6).

`tests/abi/lean_abi.c` asserts the offsets of `m_size`, `m_capacity` and `m_data`, the size of
the header and the types of the fields, by `static_assert(offsetof(…))` against the toolchain's
`lean.h` (S§3.3), and for `FloatArray` that `double` is eight bytes, IEEE binary64 and stored
little-endian, and that `lean_float_array_cptr` returns a `double*`; so a layout change fails the
build rather than the proofs. The header's bit-fields are outside every footprint, and only the
header's size is relied on.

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
`leanFloatArray.unique`.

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
from a footprint for it at `2^33` in the same memory (`leanByteArray_empty` and
`leanFloatArray_empty`: an empty array of either type is the eight zero bytes of `m_size`), stated
for the layout `mkFloatLayout`; the regressions of §6 use it.

## 6. Regressions

`tests/AsmExternalTests/Objects.lean`:

* **Aliased pair.** `sizeSum (a b : @& ByteArray) : UInt64` reads both size fields. Its
  specification is proved from two `leanByteArray` facts about the same memory, which nothing
  keeps apart, so it holds when `a` and `b` are the same object; `Main` and `tests/objects` call it
  that way.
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
* **A genuinely read-only mapping.** `tests/objects/objects.c` also builds objects by hand in an
  anonymous mapping, made read-only (`PROT_READ`), with the data ending against an inaccessible
  page (within 7 bytes, to keep the pointer 8-aligned; exactly, when the size is a multiple of 8,
  so always for a `FloatArray`), and separately with the header on an inaccessible page, for both
  types. The fixture first checks that reading the inaccessible byte faults; the verified
  routines then run on these objects and return the reference results. So a routine that reads
  only its footprint runs on an object whose header cannot be read at all.

`tests/objects/run.sh` also checks the prototypes that `objects.c` declares against the C that
Lean generates for the two modules: a borrowed object is `lean_object*`.

## 8. Signature, manifest and reader

* **Classification** (`AsmExternal/Classify.lean`). A parameter whose type is one of
  `Manifest.objectTypes` (today `ByteArray` and `FloatArray`) is an object parameter. It must be
  borrowed: Lean's compiler records `@&` as the parameter's `borrow` flag, and an owned one is
  refused with the hint `(b : @& ByteArray)`. An object result is refused. An object inside a
  structure is not a scalar and is refused as before.
* **Instances.** The canonical instances are `instSysVFnFArgObj` (and `instSysVFnFArgObjPi` for a
  dependent arrow), over `SysVObj` with the instances `instSysVObjByteArray` and
  `instSysVObjFloatArray`. The attribute builds the expected instance from the signature and
  compares it with the specification's, as for scalars (S§10).
* **Manifest** (S§8.1). Version 3 adds the parameter kind `object`, with `type` the object type's
  name, `lean` empty, `c` `lean_object*` and the impure type `obj`; object parameters are
  INTEGER arguments for the counts. The decoder refuses an object type outside `objectTypes`, an
  owned object parameter, an object result and an object parameter in an `int-v1` manifest.
* **Lowering** (S§10). The attribute's lowering check requires the compiler's pure parameter type
  to be the object type and its `borrow` flag to be set (so `compiler.ignoreBorrowAnnotation` is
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
| A borrowed object argument is a live object of its type, and its footprint does not change during the call | the precondition describes the footprint at entry as part of the caller's memory and the postcondition requires it unchanged. Lean's compiler passes a borrowed argument only while the caller holds a reference, so the object is not freed; a `ByteArray` or `FloatArray` is updated in place only when its reference count is one, by the thread that holds that reference, which is the calling thread, busy with the call. `m_rc` may change (another thread may take or drop a reference to a shared object), and is outside the footprint (§4) |
| Objects are 8-byte aligned and their footprint does not wrap | `ObjAddr`; Lean's allocators and its compactor align every object to 8 bytes; checked at run time by the fixtures for each allocator and for the compacted form |

The locality of Kraken's semantics, which F§10 and the README listed as unproved for indexed
loads, is no longer trusted: it is `CertifiedFloat.firstReturn_frame` (§4).

## 10. Backlog

| Item | What | When |
|---|---|---|
| `String`, arrays of scalars | the next admitted types, each with its layout assertions and fixtures | milestone 8, in that order |
| owned objects, object results | `lean_dec`, `lean_is_exclusive`, in-place update, allocation; need an allocator contract and reference-count invariants | after milestone 8 |
| the compacted form from C | build a compacted region from C (the compactor is not part of `lean.h`); today it is covered from Lean (§7) | on demand |
| `asm_vcgen` for object loads | apply the object step lemmas at each load and leave the bounds as goals, as for the constants (F§6.3) | milestone 9 (ergonomics) |
