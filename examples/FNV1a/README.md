# FNV-1a over a borrowed `ByteArray`, verified

FNV-1a (Fowler, Noll, Vo) is a simple non-cryptographic hash: for each byte, xor it into the state
and multiply by a prime. This example hashes a Lean `ByteArray` with a nine-instruction loop that
reads the array's object in memory, proves in Lean that the loop computes the hash, and makes it
the compiled implementation of `ByteArray.fnv1a`. It is the first example with a Lean object as
an argument (manual, "Object layouts").

| File | What it is |
|---|---|
| [`FNV1a.lean`](FNV1a.lean) | the prototype, test vectors, the assembly, the proof, the binding |
| [`FNV1aDemo.lean`](FNV1aDemo.lean) | an executable that runs the assembly next to the Lean code |

## The specification

```lean
def fnvStep (h : UInt64) (x : UInt8) : UInt64 := (h ^^^ x.toUInt64) * prime

def fnv1a.prototype (b : @& ByteArray) : UInt64 := b.data.foldl fnvStep offsetBasis
```

with the published offset basis `0xcbf29ce484222325` and prime `0x100000001b3`. `#guard`s check
the published test vectors for `""`, `"a"` and `"foobar"` when the file is built.

## The assembly and the proof

The argument is borrowed (`@&`), so Lean passes the object's address in `rdi` and keeps its own
reference for the duration of the call. A `ByteArray` is a `lean_sarray_object`: its size
`m_size` is eight bytes at offset 8 and its bytes start at offset 24 (`lean.h`). The routine loads
the size into `rcx` and loops over `rdx = 0, 1, …`, loading each byte with
`movb 24(%rdi,%rdx), %r9b`.

The spec is `Implements prog "fnv1a" fnv1a.prototype`. Its precondition says that the
caller's memory holds a `ByteArray` at `rdi`, as a read-only fact `ByteArray.At p b` that names
the size field and the bytes and nothing else of the object; its postcondition is that `rax` is
`fnv1a.prototype` of the array that the memory holds there. The proof runs one iteration of the
loop with `asm_exec`, from `loop:` back to `loop:` or on to `done:`: with `rdx = i ≤ b.size`, the
iteration hashes the byte `b[i]` into `rax`, so that the hash of the bytes from `i` on, continued
from `rax`, is unchanged. `Block.loop` makes the loop from it, and `asm_exec using` the loop proves
the routine. Each byte load leaves the goal that the byte lies inside `b`, which follows from the
loop condition `rdx < rcx`.

The object's header, with its reference count, is not in the precondition, so the routine cannot
be proved if it reads it (`tests/AsmExternTests/Objects.lean` has such regressions). For a real
call, whose memory is the whole process, `Certified.firstReturn_frame` shows that the run
reads only what a run in the object's footprint would read.

## Running it

```
lake build FNV1a fnv1a_demo                    # proof, subset check, object check
lake exe fnv1a_demo                            # test vectors, comparisons, timing
lake run asm_extern_imagecheck fnv1a_demo      # image check of the linked executable
lake run asm_extern_replay --image fnv1a_demo  # kernel replay, bound to the checked image
```

The demo compares the assembly with the compiled prototype on the test vectors, on arrays of every
length up to 5000 bytes and on larger ones (from each of the runtime's allocation paths), on a
shared array and on slices of it, and on arrays in a compacted region (written by Lean's
compactor, as for `.olean` files, and mapped back read-only), and times both:

```
ok   assembly and Lean agree on 5004 arrays of lengths 0 to 1000000 (0 mismatches)
ok   a shared array and 50 slices of it
ok   5 arrays in a compacted region (a read-only mapping of the file)
time per byte (1000 hashes of 64 KiB, including a copy): assembly 1.10 ns, Lean 1.65 ns
```

`tests/objects/run.sh` calls the routine from C on objects from the runtime's allocator and on
objects in a read-only mapping next to inaccessible pages.
