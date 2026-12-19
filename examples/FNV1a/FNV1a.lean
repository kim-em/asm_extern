/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExtern
import Kraken.SeparationTactics
import Kraken.Tactics

/-!
# FNV-1a over a borrowed `ByteArray`

`ByteArray.fnv1a` below is compiled to a nine-instruction loop that reads the bytes of its
argument, a Lean `ByteArray` passed as a borrowed `lean_object*`. The file has
four parts:

1. `fnv1a.prototype`, the 64-bit FNV-1a hash, in plain Lean;
2. `prog`, the assembly: it loads the size field `m_size` at offset 8 of the object, then hashes
   the bytes at offset 24 one at a time;
3. `fnv1a.spec`, a proof that `prog` computes `fnv1a.prototype` under the System V calling
   convention, in Kraken's model of x86-64. `asm_exec` does not handle loops, so the proof is
   written out: the loop is proved with `tailrec_loop` and an invariant (the index, and the hash
   of the bytes before it), one iteration at a time (`loop_body`);
4. the one-line `@[asm_extern fnv1a.spec] def ByteArray.fnv1a := fnv1a.prototype`.

The object is a read-only fact about memory (`ByteArray.At`): the proof reads the size and the bytes
from its footprint (`ByteArray.At.foot`), and every load's bounds goal (that the byte at `rdx` lies
inside the data) comes from the loop condition `rdx < m_size`.
-/

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.Stack AsmExtern

public section

namespace FNV1a

/-! ## The prototype -/

/-- The FNV-1a 64-bit offset basis. -/
def offsetBasis : UInt64 := 14695981039346656037

/-- The FNV 64-bit prime, `2^40 + 2^8 + 0xb3`. -/
def prime : UInt64 := 1099511628211

/-- One step of FNV-1a: xor in the byte, then multiply by the prime. -/
def fnvStep (h : UInt64) (x : UInt8) : UInt64 := (h ^^^ x.toUInt64) * prime

/-- FNV-1a, 64-bit, over the bytes of `b`. -/
def fnv1a.prototype (b : @& ByteArray) : UInt64 := b.data.foldl fnvStep offsetBasis

-- The published test vectors (Fowler, Noll, Vo).
#guard fnv1a.prototype ByteArray.empty == 0xcbf29ce484222325
#guard fnv1a.prototype "a".toUTF8 == 0xaf63dc4c8601ec8c
#guard fnv1a.prototype "foobar".toUTF8 == 0x85944171f73967e8

/-! ## The assembly -/

/-- `rdi` is the object; `rcx` its size, `rdx` the index, `rax` the hash and `r8` the prime. -/
def prog : Program := ⸨prog|
fnv1a:
  movq 8(%rdi), %rcx
  movabsq $0xcbf29ce484222325, %rax
  movabsq $0x100000001b3, %r8
  xorl %edx, %edx
loop:
  cmpq %rcx, %rdx
  je done
  movb 24(%rdi,%rdx), %r9b
  xorb %r9b, %al
  imulq %r8, %rax
  incq %rdx
  jmp loop
done:
  ret
⸩

/-! ## The proof -/

/-- The hash of the bytes of `b` from `i` on, from the hash `h` of those before. -/
def hashFrom (b : ByteArray) (i : Nat) (h : UInt64) : UInt64 :=
  (b.data.toList.drop i).foldl fnvStep h

/-- Past the last byte there is nothing left to hash. -/
theorem hashFrom_size {b : ByteArray} {i : Nat} (hi : b.size ≤ i) (h : UInt64) :
    hashFrom b i h = h := by
  simp [hashFrom, List.drop_eq_nil_of_le (show b.data.toList.length ≤ i by simpa using hi)]

/-- One byte hashed. -/
theorem hashFrom_step {b : ByteArray} {i : Nat} (hi : i < b.size) (h : UInt64) :
    hashFrom b (i + 1) (fnvStep h b[i]) = hashFrom b i h := by
  simp [hashFrom, List.drop_eq_getElem_cons (show i < b.data.toList.length by simpa using hi),
    ByteArray.getElem_eq_getElem_data]

/-- What an iteration needs: the object at `rdi`, its size in `rcx`, the index `rdx` inside it
and the prime in `r8`. -/
def Pre (b : ByteArray) (s : MachineData) : Prop :=
  ByteArray.At s.regs.rdi.toBitVec b s.dmem ∧ s.regs.rcx.toNat = b.size ∧
    s.regs.rdx.toNat ≤ b.size ∧ s.regs.r8 = prime

/-- One iteration, from `loop:`: back to it with the byte at `rdx` hashed, or on to `done:`. -/
theorem iter_blk [WellFormedLayout prog] (b : ByteArray) :
    Block prog "loop" ["loop", "done"] (Pre b) (fun e s s' => Keeps s s' ∧
      (e = "loop" → Pre b s' ∧ b.size - s'.regs.rdx.toNat < b.size - s.regs.rdx.toNat ∧
        hashFrom b s'.regs.rdx.toNat s'.regs.rax = hashFrom b s.regs.rdx.toNat s.regs.rax) ∧
      (e ≠ "loop" → s'.regs.rax = hashFrom b s.regs.rdx.toNat s.regs.rax)) := by
  unfold Pre
  asm_exec
  · rw [hashFrom_size (by asm_lia)]
  · have hi : s.regs.rdx.toNat < b.size := by asm_lia
    rw [← hashFrom_step hi, hrdx₁, h_pre₄, replaceLow_xor8]
    congr 2
    simp [UInt64.toNat_add]; lia

/-- The loop, from one iteration (`Block.loop`). -/
theorem loop_blk [WellFormedLayout prog] (b : ByteArray) :
    Block prog "loop" ["done"] (Pre b) (fun _ s₀ s' => Keeps s₀ s' ∧
      s'.regs.rax = hashFrom b s₀.regs.rdx.toNat s₀.regs.rax) :=
  Block.loop (fun s => b.size - s.regs.rdx.toNat) (fun s => hashFrom b s.regs.rdx.toNat s.regs.rax)
    (fun _ s' v => s'.regs.rax = v) (iter_blk b)

/-- The routine computes `fnv1a.prototype`: the prologue reads the size, the loop runs
`tailrec_loop` with the invariant `rax = hashTake bs i`, and the epilogue returns. The value of
the argument is read from the entry memory, and the memory holds at most one `ByteArray` at `rdi`
(`ByteArray.At.unique`). -/
theorem fnv1a.spec : Implements prog "fnv1a" fnv1a.prototype := by
  asm_exec using loop_blk b
  simp [hashFrom, fnv1a.prototype, offsetBasis]

/-- The program is admitted by the profile (also checked by `@[asm_extern]`). -/
theorem fnv1a_admits : Profile.admits prog "fnv1a" = true := by decide +kernel

end FNV1a

/-! ## The binding -/

/-- FNV-1a, 64-bit, computed by the verified loop. -/
@[asm_extern FNV1a.fnv1a.spec] def ByteArray.fnv1a := FNV1a.fnv1a.prototype
