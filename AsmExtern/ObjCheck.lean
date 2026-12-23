/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import AsmExtern.Emit
public import AsmExtern.ObjCheck.Canon
public import AsmExtern.ObjCheck.Congr
public import AsmExtern.ObjCheck.Elf
public import AsmExtern.ObjCheck.Json
public import AsmExtern.ObjCheck.Objdump

/-!
# The object check

`checkObject e obj` decides whether the relocatable object `obj` is exactly the routine `e.symbol`
whose code is the literal program `e.program`. The record's capability set `e.caps` must be
exactly the capabilities the literal's instructions need (`Profile.capsOf`), and the literal must
be an admitted program with it (`Profile.admits`: entry label first, final `ret`, no reference to
a trailing label, closed, unique labels, every instruction an integer row, an SSE row or a row of
the capability set, constants only after the code); this is checked first. A record with a
nonempty capability set must be an in-place routine (`Expected.inPlace`), whose literal then has
the gate (`Profile.capsSited`, below). It runs
`llvm-readobj` and `llvm-objdump` (LLVM 15, the LLVM MC disassembler, independent of GNU `as`),
and requires:

1–4. the ELF conditions of `checkElf` (one section `.text.S`, one hidden function symbol `S`
  covering it, no relocations);
5. that the disassembly of `.text.S` is a sequence of instructions, one per `.instr` directive of
  the literal, that tile the section exactly, with bytes equal to the section's contents; that the
  physical layout (Kraken's `Layout` for the literal, with the section's start and the decoded size
  of each instruction) is a `WellFormedLayout` whose addresses are the decoded offsets and whose
  entry label is at offset 0; and that each decoded instruction, in the comparison representation
  `NInstr`, equals the literal's instruction with its labels resolved in that layout, and that its
  prefixes, read from the raw bytes, are exactly the ones its form needs (`checkEncoding`: no
  address-size override, so every `lea` has 64-bit addressing, and `nop` is the byte `90`).
6. for a literal with constants: only the first `m` decoded
  instructions are read (`m` the literal's instruction count; LLVM decodes the constants as
  instructions too), they must tile `[0, c)`, and the section's bytes `[c, size)`, from
  `llvm-readobj` and not from the decoder, must be `padSize (constAlign p) c` zero bytes followed
  by exactly the literal's data bytes. So the constants start at a multiple of `constAlign p`
  from the start of the section, whose alignment is 16 (`checkElf`). In the physical layout the
  padding is counted in the size of the last instruction, the `ret`. A
  RIP-relative operand (a constant load, or `leaq L(%rip)` of a tail label) is compared by its
  target `next + disp`, which must be the layout address of its label, and agree with LLVM's
  `# 0x… <S+0x…>` annotation. An indexed memory operand compares exactly (base, index, scale,
  displacement). Programs with SSE rows, constants, or integer instructions with a memory operand
  are read with the listing grammar for SSE rows.

**The fallback exit.** If the record names a fallback symbol `F` and the owned register `r` of an
in-place routine (`Expected.inPlace`, with `F` of the prefix `asm_extern__fallback_`), the
literal must be admitted as an in-place routine on `r` with `F` as its exit
(`Profile.admitsInPlace`: the guard on `r` and its stub, one direct `jmp F`, `F` not a label of
the program, and stores to indexed addresses), and the conditions above change only as follows:
- the ELF conditions admit exactly one relocation (`checkElf`, 2'–4'): `R_X86_64_PLT32` against
  the undefined global symbol `F`, addend −4;
- its offset is the last 4 bytes of the decoded jump to `F`, which is `e9 rel32` with no prefix,
  and those 4 bytes are zero; the listing shows the relocation, once, right after
  that instruction (`parseListing`);
- in the comparison, `F` resolves to the end of that jump (its target in the object, where the
  displacement is zero), and the jump is exempt from the instruction-boundary check.
The evidence then records `F` and the displacement's offset, for the aggregate and image checks.

**The gate.** If the record also has a nonempty capability set `C`, the literal's instruction 2
is the gate `cmpb $0, G(%rip)` for the flag `G = Profile.gateFlag C` (`Profile.gateSited`), and
the conditions change again:
- the ELF conditions admit exactly two relocations (`checkElf`, 2''–4''): first `R_X86_64_PC32`
  against the undefined, global, hidden symbol `G`, addend −5, then the one against `F`;
- the decoded instruction 2 is exactly the bytes `80 3d 00 00 00 00 00` (no prefix, a zero
  displacement), and the relocation against `G` is at its offset + 2, the displacement; the
  listing shows it, once, right after that instruction (`parseListing`);
- in the comparison, `G` resolves to the end of the gate (its target in the object).
The addend −5 is the distance from the displacement to the end of the instruction (4 bytes of
displacement and the immediate), so the linked gate reads the byte at `G`. The evidence records `G`
and the displacement's offset.

In the build, its input is the certified literal: the reader `asm_extern_read` takes it from the
certificate's type, and the `asm_extern.o` facet runs the check (`asm_extern_objcheck`) on each
routine's object, which writes the evidence only after the comparison succeeds.
-/

open Lean Kraken

public section

namespace AsmExtern.ObjCheck

export AsmExtern.ObjCheck.Json (Expected)

/-- The LLVM major version whose disassembly syntax `parseInsn` reads. -/
def llvmMajor : Nat := 15

/-- The physical layout of `p`: start 0, and size `sizes[i]` for directive `i` (labels have size 0
in any layout). Sizes are at least 1. -/
@[instance_reducible] def physLayout (p : Program) (sizes : Array Nat) : Layout p where
  start := 0
  instrSize i := max 1 (sizes.getD i 1)
  instrSize_pos _ := Nat.lt_of_lt_of_le Nat.one_pos (Nat.le_max_left _ _)

/-- The conditions for the physical layout: the two fields of `WellFormedLayout`. -/
def wellFormed (p : Program) (L : Layout p) : Bool :=
  decide (Program.size p (layout := L) < 2 ^ 64) && decide (Program.labels p).Nodup

/-- The number of zero bytes between code of `off` bytes and constants aligned to `align`, in
a routine at the start of its 16-byte aligned section: up to the next multiple of `align`. -/
def padSize (align off : Nat) : Nat := (align - off % align) % align

export AsmExtern.ObjCheck.Json (fallbackPrefix)

/-- What a successful check reports. -/
structure Summary where
  instructions : Nat
  size : Nat
  bytes : ByteArray
  /-- The fallback symbol and the offset of the displacement it relocates. -/
  fallback : Option (String × Nat) := none
  /-- For a gated routine, the gate's flag and the offset of the displacement it relocates. -/
  gate : Option (String × Nat) := none

def fail {α} (sym msg : String) : Except String α :=
  throw s!"asm_extern: object check failed for `{sym}`: {msg}"

/-- The pure part of the check: the ELF conditions on `readobj`, and the comparison of the listing
`objdump` with the literal. -/
def checkCore (e : Expected) (file : String) (readobj : Json) (objdump : String) : Except String Summary := do
  let sym := e.symbol
  -- The record's capability set is exactly what the literal needs: no capability row without
  -- its capability, and no capability the routine does not use.
  let need := Profile.capsOf e.program
  unless e.caps == need do
    let names (cs : Profile.Caps) := cs.map (·.name)
    fail sym s!"the record's capability set {names e.caps} is not {names need}, the capabilities \
      the literal's instructions need"
  -- Capability rows only in a gated in-place routine.
  unless e.caps.isEmpty || e.inPlace.isSome do
    fail sym s!"the record has the capability set {e.caps.map (·.name)}, but is not an in-place \
      routine: capability rows are admitted only in a gated in-place routine"
  -- The literal must be an admitted program (with its fallback exit, if it has one).
  match e.inPlace with
  | none =>
    if let .error m := Emit.admitProgram e.program e.entry e.caps e.stack e.stackArgs then
      fail sym s!"the literal is not an admitted program: {m}"
  | some (fb, owned) =>
    unless fb.startsWith fallbackPrefix && fb != sym do
      fail sym s!"the fallback symbol `{fb}` does not start with `{fallbackPrefix}`, or is the \
        routine's own"
    if let .error m := Emit.admitInPlace e.program e.entry fb owned e.caps e.stack e.stackArgs then
      fail sym s!"the literal is not an admitted program: {m}"
  -- The gate's flag, for an in-place routine with a nonempty capability set.
  let gate := if e.caps.isEmpty then none else e.fallback.map fun _ => Profile.gateFlag e.caps
  let (data, relOff, gateOff) ← (checkElf sym file readobj e.fallback gate).mapError
    (s!"asm_extern: object check failed for `{sym}`: " ++ ·)
  let p := e.program
  let consts := (dataBytes p).toArray
  -- Instruction `k` of the literal is decoded instruction `k`.
  let instrIdx := (p.zipIdx.filterMap fun (d, i) => if let .instr _ := d then some i else none)
  -- A program with SSE rows or constants is read with the float listing grammar (LLVM's lane
  -- comments, RIP-target lines), up to the first `m` instructions: with constants, only the code
  -- is decoded; without, the tiling check below still requires those `m` to cover the section.
  -- A purely integer program keeps the integer grammar.
  let hasSse := p.any fun
    | .instr (.avx ..) => true
    | .instr (.regular _ _ (.lea _ ⟨some .rip, _, _⟩)) => true
    | .instr (.regular _ _ (.mov _ (.regOrMem (.mem _)))) => true
    | .instr (.regular _ _ (.mov (.mem _) _)) => true
    | .instr (.regular _ _ (.mulx _ _ (.mem _))) | .instr (.regular _ _ (.adcx _ (.mem _)))
    | .instr (.regular _ _ (.adox _ (.mem _))) => true
    | .instr (.regular _ _ o) => memOperand o
    | _ => false
  let limit := if consts.isEmpty && !hasSse then none else some instrIdx.length
  let reloc := match e.fallback, relOff with
    | some fb, some o => some (o, fb)
    | _, _ => none
  let gateReloc := match gate, gateOff with
    | some g, some o => some (o, g)
    | _, _ => none
  let decoded ← match parseListing sym file objdump limit reloc gateReloc with
    | .ok d => pure d
    | .error m => fail sym m
  -- The decoded instructions tile the code, `[0, c)`, and their bytes are the section's; the
  -- rest of the section, `[c, size)`, is exactly the constants.
  let mut off := 0
  let mut bytes : Array UInt8 := #[]
  for d in decoded do
    unless d.offset == off do fail sym s!"the disassembly is not contiguous at offset {off}"
    off := off + d.bytes.length
    bytes := bytes ++ d.bytes.toArray
  -- The constants start at the next multiple of their alignment, after zero padding.
  let pad := if consts.isEmpty then 0 else padSize (constAlign p) off
  if consts.isEmpty then
    unless off == data.size do
      fail sym s!"the disassembly covers {off} bytes, but the section has {data.size}"
    unless bytes == data.data do fail sym "the disassembled bytes differ from the section's contents"
  else
    unless instrIdx.length == decoded.size do
      fail sym s!"the object has {decoded.size} instructions, but the literal has {instrIdx.length}"
    unless off + pad + consts.size == data.size do
      fail sym s!"the code covers {off} bytes, the padding {pad} and the constants {consts.size}, but the section has {data.size}"
    unless bytes == data.data.extract 0 off do
      fail sym "the disassembled bytes differ from the section's contents"
    unless (data.data.extract off (off + pad)).all (· == 0) do
      fail sym s!"the {pad} bytes of padding after the code (offset {off}) are not zero"
    unless data.data.extract (off + pad) data.size == consts do
      fail sym s!"the section's bytes after the code and the padding (offset {off + pad}) are not the literal's constants"

  unless instrIdx.length == decoded.size do
    fail sym s!"the object has {decoded.size} instructions, but the literal has {instrIdx.length}"
  let mut sizes : Array Nat := Array.replicate p.length 1
  for (i, d) in instrIdx.zip decoded.toList do
    sizes := sizes.set! i d.bytes.length
  -- The padding is part of the last instruction, the `ret`: it never falls through, so in
  -- Kraken's semantics its size changes nothing but the span of its instruction fetch, which is
  -- inside the section.
  if let some i := instrIdx.getLast? then
    sizes := sizes.modify i (· + pad)
  -- The physical layout.
  let L := physLayout p sizes
  unless wellFormed p L do
    fail sym "the program has no well-formed layout (a label is defined more than once)"
  let exec := L.apply p
  for (a, i) in exec.withAddresses.zipIdx do
    if let .instr _ := a.directive then
      let k := instrIdx.idxOf i
      unless a.addr.toBitVec.toNat == decoded[k]!.offset do
        fail sym s!"instruction {k + 1} is at offset {decoded[k]!.offset}, but at {a.addr.toBitVec.toNat} in the layout"
  -- The jump to the fallback symbol: instruction `kf`, a `jmp` (`e9`) with a 4-byte
  -- displacement, the last 4 bytes of the instruction, which are zero in the object and are
  -- where the one relocation applies. Its target in the object is therefore its own end, which is
  -- where the comparison below resolves the fallback symbol.
  let fbJump : Option (String × Nat × Nat) ← match e.fallback, relOff with
    | some fb, some o =>
      let some kf := instrIdx.findIdx? fun i => (p[i]?.map (Profile.jumpsTo fb)).getD false
        | fail sym s!"the literal has no jump to `{fb}`"
      let d := decoded[kf]!
      let bs := d.bytes
      unless bs.length == 5 && bs[0]? == some 0xe9 do
        fail sym s!"instruction {kf + 1} (`{display d.text}`), the jump to `{fb}`, is not a `jmp` \
          with a 4-byte displacement and no prefix (`e9 rel32`)"
      let disp := d.offset + bs.length - 4
      unless o == disp do
        fail sym s!"the relocation against `{fb}` is at offset {o}, not at {disp}, the \
          displacement of instruction {kf + 1} (`{display d.text}`)"
      unless bs.drop (bs.length - 4) == [0, 0, 0, 0] do
        fail sym s!"the displacement of instruction {kf + 1} (`{display d.text}`) is not zero"
      pure (some (fb, kf, d.offset + bs.length))
    | _, _ => pure none
  -- The gate: instruction 2, exactly the bytes `80 3d d32 00` (`cmpb $0, G(%rip)`, with no
  -- prefix), whose zero displacement at offset 2 is where the gate relocation applies. Its
  -- target in the object is therefore its own end, where the comparison resolves `G`.
  let gateEnd : Option (String × Nat) ← match gateReloc with
    | none => pure none
    | some (o, g) =>
      let some d := decoded[2]? | fail sym "the object has no instruction 2, the gate"
      unless d.bytes == [0x80, 0x3d, 0, 0, 0, 0, 0] do
        fail sym s!"instruction 2 (`{display d.text}`), the gate, is not exactly the bytes \
          `80 3d 00 00 00 00 00` (`cmpb $0, {g}(%rip)` with a zero displacement, no prefix)"
      unless o == d.offset + 2 do
        fail sym s!"the relocation against `{g}` is at offset {o}, not at {d.offset + 2}, the \
          displacement of the gate"
      pure (some (g, d.offset + 7))
  let addr (l : Kraken.Label) : Except String Nat :=
    match (Executable.labels exec).label? l, fbJump, gateEnd with
    | some a, _, _ => pure a.toBitVec.toNat
    | none, _, some (g, t) => if l == g then pure t else match fbJump with
      | some (fb, _, t') => if l == fb then pure t' else
        throw s!"the program refers to label `{l}`, which it does not define"
      | none => throw s!"the program refers to label `{l}`, which it does not define"
    | none, some (fb, _, t), none => if l == fb then pure t else
      throw s!"the program refers to label `{l}`, which it does not define"
    | none, none, none => throw s!"the program refers to label `{l}`, which it does not define"
  unless (addr e.entry).toOption == some 0 do fail sym s!"the entry label `{e.entry}` is not at offset 0"
  -- Branch targets are instruction boundaries, or the end of the routine if labels follow it
  -- (and there are no constants).
  let trailing := (p.reverse.takeWhile fun | .label _ => true | _ => false) != []
  let boundaries := decoded.toList.map (·.offset) ++
    (if trailing && consts.isEmpty then [data.size] else [])
  -- Compare.
  for (i, k) in instrIdx.zipIdx do
    let d := decoded[k]!
    let some (.instr j) := p[i]? | fail sym "internal error: not an instruction"
    let jText := display ((Emit.instrText (Profile.tail p) e.caps e.stack e.stackArgs
      ((Emit.frames p e.stack).getD i {}) id j e.inPlace.isSome).toOption.getD (reprStr j))
    let expected ← match canonInstr addr j with
      | .ok n => pure n
      | .error m => fail sym s!"instruction {k + 1} of the literal (`{jText}`) is not supported: {m}"
    let actual ← match parseInsn sym d.text (d.offset + d.bytes.length) with
      | .ok n => pure n
      | .error m => fail sym s!"instruction {k + 1} decodes as `{display d.text}`: {m}"
    if let .error m := checkEncoding actual d.bytes then
      fail sym s!"instruction {k + 1} (`{display d.text}`) is not accepted: {m}"
    match actual with
    | .jcc _ t | .jrcxz t | .jmp t =>
      unless boundaries.contains t || (fbJump.map (·.2.1 == k)).getD false do
        fail sym s!"instruction {k + 1} (`{display d.text}`) jumps to offset {t}, which is not an instruction boundary"
    | _ => pure ()
    -- A RIP-relative operand: LLVM's annotation, when present, must be its target.
    let ripTarget : Option Nat := match actual with
      | .sse _ (.rip t) _ | .sse _ _ (.rip t) | .load _ _ (.rip t) | .leaRip _ t
      | .binLoad _ _ _ (.rip t) | .binMem _ _ (.rip t) _ | .imul2Load _ _ (.rip t)
      | .imul3Load _ _ (.rip t) _ | .mulx _ _ (.rip t) | .adx _ _ (.rip t) => some t
      | _ => none
    match d.target, ripTarget with
    | some a, some t =>
      unless a == t do
        fail sym s!"instruction {k + 1} (`{display d.text}`) is annotated with target {a}, not {t}"
    | some a, none =>
      fail sym s!"instruction {k + 1} (`{display d.text}`) is annotated with target {a}, but has no RIP-relative operand"
    | none, _ => pure ()
    unless actual == expected do
      fail sym s!"instruction {k + 1} decodes as `{display d.text}`, but the literal has `{jText}`"
  let fallback := reloc.map fun (o, fb) => (fb, o)
  let gate := gateReloc.map fun (o, g) => (g, o)
  return { instructions := decoded.size, size := data.size, bytes := data, fallback, gate }

/-! ## Running the tools -/

/-- Run a command, returning its standard output, or an error with its standard error. -/
def runTool (cmd : String) (args : Array String) : IO (Except String String) := do
  let out ← try IO.Process.output { cmd, args } catch e =>
    return .error s!"asm_extern: could not run `{cmd}`: {e}"
  if out.exitCode != 0 then
    return .error s!"asm_extern: `{cmd} {" ".intercalate args.toList}` failed:\n{out.stderr}"
  return .ok out.stdout

/-- The version that `llvm-<tool> --version` reports (`LLVM version 15.0.7`, or
`Ubuntu LLVM version 15.0.7` from Ubuntu's packages), if it is LLVM `llvmMajor`. -/
def llvmVersion (tool : String) : IO (Except String String) := do
  match ← runTool tool #["--version"] with
  | .error m => return .error m
  | .ok out =>
    let some line := (out.splitOn "\n").find? (·.contains "LLVM version ") |
      return .error s!"asm_extern: `{tool} --version` does not report an LLVM version"
    let [_, v] := line.splitOn "LLVM version " |
      return .error s!"asm_extern: cannot read the LLVM version `{line.trimAscii}` of `{tool}`"
    let v := v.trimAscii.toString
    if v.startsWith s!"{llvmMajor}." then return .ok v
    return .error s!"asm_extern: `{tool}` is LLVM {v}, but the object check requires LLVM {llvmMajor} \
      (put LLVM {llvmMajor}'s `bin` directory first on `PATH`)"

def objdumpArgs (sym : String) (obj : System.FilePath) : Array String :=
  #["-d", "-r", "-z", "--no-print-imm-hex", "--x86-asm-syntax=att", "-j", s!".text.{sym}", obj.toString]

def readobjArgs (obj : System.FilePath) : Array String :=
  #["--elf-output-style=JSON", "--file-headers", "--sections", "--section-data", "--symbols",
    obj.toString]

/-- Run `act` on a private copy of `raw`, so that every tool reads exactly these bytes. -/
def withSnapshot {α} (raw : ByteArray) (act : System.FilePath → IO α) : IO α := do
  let (h, tmp) ← IO.FS.createTempFile
  try
    h.write raw
    h.flush
    act tmp
  finally
    try IO.FS.removeFile tmp catch _ => pure ()

/-- The object check on the bytes `raw` of an object (read once by the caller). The tools run on a
private copy of exactly these bytes. -/
def checkObjectBytes (e : Expected) (raw : ByteArray) : IO (Except String Summary) := do
  for tool in ["llvm-objdump", "llvm-readobj"] do
    if let .error m ← llvmVersion tool then return .error m
  if let .error m := checkHeaderBytes raw then
    return .error s!"asm_extern: object check failed for `{e.symbol}`: {m}"
  withSnapshot raw fun obj => do
    let readobj ← match ← runTool "llvm-readobj" (readobjArgs obj) with
      | .ok s => pure s
      | .error m => return .error m
    let readobj ← match Json.parse readobj with
      | .ok j => pure j
      | .error m => return .error s!"asm_extern: cannot parse the output of llvm-readobj: {m}"
    let objdump ← match ← runTool "llvm-objdump" (objdumpArgs e.symbol obj) with
      | .ok s => pure s
      | .error m => return .error m
    return checkCore e obj.toString readobj objdump

/-- The object check on a file. -/
def checkObject (e : Expected) (obj : System.FilePath) : IO (Except String Summary) := do
  let raw ← try IO.FS.readBinFile obj catch err =>
    return .error s!"asm_extern: cannot read `{obj}`: {err}"
  checkObjectBytes e raw

/-- The aggregate check on the bytes `raw` of the `ld -r` output: exactly the checked routines
(`checkAggregate`). -/
def checkAggregateBytes (members : Array Checked) (raw : ByteArray) :
    IO (Except String Unit) := do
  if let .error m ← llvmVersion "llvm-readobj" then return .error m
  if let .error m := checkHeaderBytes raw then
    return .error s!"asm_extern: aggregate check failed: {m}"
  withSnapshot raw fun obj => do
    let readobj ← match ← runTool "llvm-readobj" (readobjArgs obj) with
      | .ok s => pure s
      | .error m => return .error m
    let readobj ← match Json.parse readobj with
      | .ok j => pure j
      | .error m => return .error s!"asm_extern: cannot parse the output of llvm-readobj: {m}"
    return (checkAggregate obj.toString readobj members).mapError
      (s!"asm_extern: aggregate check failed: " ++ ·)

/-- Assemble `src` into `obj` with GNU `as` and the emitter's flags for the capability set
`caps` (`Emit.asFlagsFor`). -/
def assemble (src obj : System.FilePath) (caps : Profile.Caps) : IO (Except String Unit) := do
  return (← runTool "as" (Emit.asFlagsFor caps ++ #["-o", obj.toString, src.toString])).map
    fun _ => ()

end AsmExtern.ObjCheck
