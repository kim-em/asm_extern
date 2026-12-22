/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExtern

/-! # Stack frames: `push`, `pop`, and `sub`/`add` of `rsp`

`det3` is clang's unedited output for `Det3.c` (clang 15.0.7, `regenerate-det3.sh`): it saves the
callee-saved registers `r14` and `rbx` with `push`, reads its three stack arguments above them, and
restores them with `pop`. Its frame is 16 bytes, so its budget is `stack := 16`. -/

open Kraken.X64 Kraken.X64.Stack AsmExtern

public section

namespace AsmExternTests.Frames

/-- The determinant of `[a b c; d e f; g h i]`, modulo `2^64`. -/
def det3.prototype (a b c d e f g h i : UInt64) : UInt64 :=
  a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)

def det3.prog : Program := include_asm "Det3.s"

theorem det3.spec :
    Implements (stack := 16) (stackArgs := 3) det3.prog "det3" det3.prototype := by
  asm_exec
  simp only [det3.prototype, UInt64.toBitVec_add, UInt64.toBitVec_sub, UInt64.toBitVec_mul]
  grind

@[asm_extern det3.spec] def det3 := det3.prototype

/-! ## A frame made with `sub`, and immediate stores

`spill` moves `rsp` down by 32 bytes, stores an argument and two immediates into the frame, reads
them back, and moves `rsp` up again. The immediates are 8- and 64-bit stores; the 64-bit one is a
sign-extended 32-bit value. -/

def spill.prototype (a : UInt64) : UInt64 := a + 0xFFFFFFFFFFFFFFF9 + 0x25

def spill.prog : Program := ⸨prog|
spill:
  subq $32, %rsp
  movq %rdi, 8(%rsp)
  movq $-7, 16(%rsp)
  movb $37, (%rsp)
  movq 8(%rsp), %rax
  movq 16(%rsp), %rcx
  movb (%rsp), %dl
  movzbl %dl, %edx
  addq %rcx, %rax
  addq %rdx, %rax
  addq $32, %rsp
  ret
⸩

theorem spill.spec : Implements (stack := 32) spill.prog "spill" spill.prototype := by
  asm_exec
  -- The two immediates, read back from their bytes.
  rw [show BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofInt 8 (Int.ofBytes (Int.toBytes 1 37))))
      = 37#64 by decide, show BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (-7))) = -7#64 by decide]
  simp [spill.prototype]
  bv_omega

@[asm_extern spill.spec] def spill := spill.prototype

/-! ## Frames at labels

`orElse` saves `rbx`, and both paths of its branch reach the label `done` with the same frame:
`rsp` 8 bytes below the entry `rsp`. -/

def orElse.prototype (a b : UInt64) : UInt64 := if a = 0 then b else a

def orElse.prog : Program := ⸨prog|
orElse:
  pushq %rbx
  movq %rsi, %rbx
  testq %rdi, %rdi
  je done
  movq %rdi, %rbx
done:
  movq %rbx, %rax
  popq %rbx
  ret
⸩

theorem orElse.spec : Implements (stack := 8) orElse.prog "orElse" orElse.prototype := by
  asm_exec

@[asm_extern orElse.spec] def orElse := orElse.prototype

/-! ## The frames the profile assigns -/

/-- The frame of each directive, as the profile checks it. -/
def framesOf (p : Program) (stack : Nat) : List (Nat × Bool) :=
  (Emit.frames p stack).map fun f => (f.depth, f.up)

/--
info: [(0, false), (0, false), (8, false), (16, false), (16, false), (16, false), (16, false), (16, false), (16, false),
  (16, false), (16, false), (16, false), (16, false), (16, false), (16, false), (16, false), (16, false), (16, false),
  (16, false), (16, false), (16, false), (16, false), (16, false), (8, true), (0, true), (0, false)]
-/
#guard_msgs in
#eval framesOf det3.prog 16

/-- info: [(0, false), (0, false), (8, false), (8, false), (8, false), (8, false), (8, false), (8, false), (8, false), (0, true)] -/
#guard_msgs in
#eval framesOf orElse.prog 8

/-! ## Rejections

Each program is rejected by the profile, and the emitter gives the reason. -/

/-- The emitter's reason for rejecting `p` with budget `stack`. -/
def reason (p : Program) (stack : Nat) (args : Nat := 0) : String :=
  match Emit.admitProgram p "f" [] stack args with
  | .error m => m
  | .ok _ => "admitted"

def rejected (p : Program) (stack : Nat) (args : Nat := 0) : Bool :=
  !Profile.admits p "f" [] stack args

/-- Two pushes with a budget of 8. -/
def overBudget : Program := ⸨prog| f: pushq %rbx; pushq %rbp; popq %rbp; popq %rbx; ret⸩

/-- info: "directive 2: `rsp` moves to 16 bytes below the entry `rsp`, past the stack budget of 8 bytes" -/
#guard_msgs in
#eval reason overBudget 8
example : rejected overBudget 8 := by decide
example : Profile.admits overBudget "f" [] 16 := by decide

/-- `rsp` moves down again after it has moved up. -/
def downAfterUp : Program := ⸨prog| f: pushq %rbx; popq %rbx; pushq %rbx; popq %rbx; ret⸩

/-- info: "directive 3: `rsp` moves down after it has moved up (a routine builds its frame before it tears it down)" -/
#guard_msgs in
#eval reason downAfterUp 16
example : rejected downAfterUp 16 := by decide

/-- `ret` with the frame still in place. -/
def retInFrame : Program := ⸨prog| f: pushq %rbx; movq %rdi, %rax; ret⸩

/-- info: "directive 3: `ret` with `rsp` 8 bytes below the entry `rsp` (the frame must be torn down before `ret`)" -/
#guard_msgs in
#eval reason retInFrame 8
example : rejected retInFrame 8 := by decide

/-- `rsp` above the entry `rsp`. -/
def popAtEntry : Program := ⸨prog| f: popq %rax; ret⸩

/-- info: "directive 1: `rsp` moves 8 bytes above the entry `rsp`" -/
#guard_msgs in
#eval reason popAtEntry 8
example : rejected popAtEntry 8 := by decide

/-- A jump to a label from a different frame. -/
def frameMismatch : Program := ⸨prog|
f:
  testq %rdi, %rdi
  je out
  pushq %rbx
  popq %rbx
out:
  movq %rdi, %rax
  ret
⸩

/-- info: "directive 5: label `out` is reached by falling through with `rsp` at the entry `rsp`, after it has moved up, but by a jump with `rsp` at the entry `rsp`" -/
#guard_msgs in
#eval reason frameMismatch 8
example : rejected frameMismatch 8 := by decide

/-- A jump out of a frame to a label inside the entry frame. -/
def jumpFromFrame : Program := ⸨prog|
f:
  pushq %rbx
  testq %rdi, %rdi
  je out
  popq %rbx
  movq %rdi, %rax
  ret
out:
  popq %rbx
  ret
⸩

/-- info: "admitted" -/
#guard_msgs in
#eval reason jumpFromFrame 8

/-- A load below `rsp` once `rsp` has moved up: the space is the caller's again. -/
def loadAfterUp : Program := ⸨prog| f: pushq %rdi; popq %rcx; movq -8(%rsp), %rax; ret⸩

/-- info: "directive 3: the 8-byte stack load at -8(%rsp) lies below `rsp` after `rsp` has moved up (the frame is being torn down, so the space below `rsp` is not the routine's)" -/
#guard_msgs in
#eval reason loadAfterUp 8
example : rejected loadAfterUp 8 := by decide

/-- A store below the red zone of the current `rsp`, inside the reservation. -/
def belowRedZone : Program := ⸨prog| f: subq $8, %rsp; movq %rdi, -136(%rsp); addq $8, %rsp; ret⸩

/-- info: "directive 2: the 8-byte stack store at -136(%rsp) lies below the red zone [rsp - 128, rsp)" -/
#guard_msgs in
#eval reason belowRedZone 256
example : rejected belowRedZone 256 := by decide

/-- A store to the return address, from inside a frame. -/
def retAddrStore : Program := ⸨prog| f: subq $16, %rsp; movq %rdi, 16(%rsp); addq $16, %rsp; ret⸩

/-- info: "directive 2: the 8-byte stack store at 16(%rsp), with `rsp` 16 bytes below the entry `rsp`, lies at entry offset 0, outside the reservation [-16, 0) (the return address and the caller's frame are never written)" -/
#guard_msgs in
#eval reason retAddrStore 16
example : rejected retAddrStore 16 := by decide

/-- The forms of `push`, `pop`, `sub` and `add` that are not admitted. -/
def pushImm : Program := ⸨prog| f: pushq $1; popq %rax; ret⸩
def pushMem : Program := ⸨prog| f: pushq (%rdi); popq %rax; ret⸩
def popRsp : Program := ⸨prog| f: pushq %rax; popq %rsp; ret⸩
def subReg : Program := ⸨prog| f: subq %rdi, %rsp; ret⸩
def subZero : Program := ⸨prog| f: subq $0, %rsp; ret⸩
def subEsp : Program := ⸨prog| f: subl $8, %esp; ret⸩
def leaRsp : Program := ⸨prog| f: leaq -8(%rsp), %rsp; ret⸩

/-- info: "directive 1: `push` of an immediate is not supported" -/
#guard_msgs in
#eval reason pushImm 8
/-- info: "directive 1: `push` of a memory operand is not supported" -/
#guard_msgs in
#eval reason pushMem 8
/-- info: "directive 2: `rsp` may not be written" -/
#guard_msgs in
#eval reason popRsp 8
/-- info: "directive 1: `sub` of `rsp` takes an integer immediate" -/
#guard_msgs in
#eval reason subReg 8
/-- info: "directive 1: an adjustment of `rsp` by 0 is not admitted" -/
#guard_msgs in
#eval reason subZero 8
/-- info: "directive 1: `sub` of `rsp` must be 64-bit" -/
#guard_msgs in
#eval reason subEsp 8
/-- info: "directive 1: `rsp` may not be written" -/
#guard_msgs in
#eval reason leaRsp 8

example : rejected pushImm 8 ∧ rejected pushMem 8 ∧ rejected popRsp 8 ∧ rejected subReg 8 ∧
    rejected subZero 8 ∧ rejected subEsp 8 ∧ rejected leaRsp 8 := by decide

end AsmExternTests.Frames
