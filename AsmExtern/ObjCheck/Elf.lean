/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Lean.Data.Json

/-!
# The ELF checks of the object check

`checkElf` reads the output of
`llvm-readobj --elf-output-style=JSON --file-headers --sections --section-data --symbols` (LLVM 15)
for the object of routine `S`, and checks:

1. ELF64, little-endian, `EM_X86_64`, `ET_REL`;
2. the sections are exactly these, each once, each with exactly its role (type, flags, link,
   info, entry size): the null section at index 0; `.text.S` (`SHT_PROGBITS`, flags exactly
   `SHF_ALLOC | SHF_EXECINSTR`, alignment 16); empty `.text` (`SHT_PROGBITS`, `AX`), `.data`
   (`SHT_PROGBITS`, `WA`) and `.bss` (`SHT_NOBITS`, `WA`), which `as` always creates;
   `.note.GNU-stack` (empty, no flags); `.note.gnu.property` (`SHT_NOTE`, `SHF_ALLOC`, alignment 8),
   whose 32 bytes are exactly the SHSTK property note (`shstkNoteBytes`); `.symtab` (`SHT_SYMTAB`, no flags, linked to `.strtab`, two
   24-byte entries, one local); `.strtab` and `.shstrtab` (`SHT_STRTAB`, no flags), with
   `.shstrtab` the header's section-name table. The header's section count matches, and there are
   no program headers. In particular there is no relocation section, no `.eh_frame`, and no
   other property than SHSTK (no IBT, no `ISA_1_USED`);
3. besides the null symbol, the only symbol is `S`: `STB_GLOBAL`, `STT_FUNC`, `STV_HIDDEN`, in
   `.text.S`, value 0, size equal to the section's;
4. there are no relocations: an ELF object keeps relocations only in `SHT_REL`/`SHT_RELA` sections,
   and condition 2 admits none. (LLVM 15's JSON output for `--relocations` is not valid JSON when
   there are relocations, so it is not used. The disassembly is also run with `-r`, which lists
   relocations inline, and the listing parser rejects such lines.)

For a routine with a fallback symbol `F` (`Expected.fallback`), conditions 2–4 admit exactly one
relocation, as GNU `as` emits it for `jmp F` with `F` undefined:
- 2'. one more section, `.rela.text.S` (`SHT_RELA`, flags exactly `SHF_INFO_LINK`, linked to
  `.symtab`, applying to `.text.S`, alignment 8, one 24-byte entry), right after `.text.S`; and
  `.symtab` holds three symbols;
- 3'. symbol 2 is `F`: undefined, `STB_GLOBAL`, `STT_NOTYPE`, `STV_DEFAULT`, value and size 0;
- 4'. the one entry, read from the section's bytes, is `R_X86_64_PLT32` against symbol 2 with
  addend −4. Its offset is returned: the caller checks that it is the 4-byte displacement of the
  literal's jump to `F`.

For a gated routine, with the gate's flag `G` (`gate`, given only with a fallback symbol), the
conditions admit exactly one more relocation, as GNU `as` emits it for `cmpb $0, G(%rip)` with `G`
undefined and declared `.hidden` (`Emit.emit`):
- 2''. `.rela.text.S` has two entries, and `.symtab` four symbols;
- 3''. symbol 2 is `G`: undefined, `STB_GLOBAL`, `STT_NOTYPE`, `STV_HIDDEN`, value and size 0, and
  `F` is symbol 3;
- 4''. the first entry is `R_X86_64_PC32` against symbol 2 with addend −5 (the `imm8` follows the
  displacement), the second is the fallback's, against symbol 3. The first offset is returned
  too: the caller checks that it is the displacement of the gate, instruction 2.

It returns the contents of `.text.S`, the fallback relocation's offset if there is a fallback,
and the gate relocation's offset if there is a gate.
-/

open Lean

public section

namespace AsmExtern.ObjCheck

/-- The bytes of the `.note.gnu.property` section that the emitter writes (`Emit.shstkNote`): an
`NT_GNU_PROPERTY_TYPE_0` note (`namesz` 4, `descsz` 16, type 5, `GNU\0`) holding one property,
`GNU_PROPERTY_X86_FEATURE_1_AND` (`0xc0000002`, size 4) with value `SHSTK` (2), and 4 bytes of
padding to the 8-byte alignment. -/
def shstkNoteBytes : ByteArray :=
  ⟨#[4, 0, 0, 0, 16, 0, 0, 0, 5, 0, 0, 0, 0x47, 0x4e, 0x55, 0,
     2, 0, 0, 0xc0, 4, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0]⟩

private def field (j : Json) (k : String) : Except String Json :=
  (j.getObjVal? k).mapError fun _ => s!"llvm-readobj output has no field `{k}`"

private def path (j : Json) : List String → Except String Json
  | [] => pure j
  | k :: ks => do path (← field j k) ks

private def nat (j : Json) (ks : List String) : Except String Nat := do
  let v ← path j ks
  (v.getNat?).mapError fun _ => s!"llvm-readobj field `{".".intercalate ks}` is not a number"

private def str (j : Json) (ks : List String) : Except String String := do
  let v ← path j ks
  (v.getStr?).mapError fun _ => s!"llvm-readobj field `{".".intercalate ks}` is not a string"

private def arr (j : Json) (ks : List String) : Except String (Array Json) := do
  let v ← path j ks
  (v.getArr?).mapError fun _ => s!"llvm-readobj field `{".".intercalate ks}` is not an array"

/-- A section, as listed by `llvm-readobj`. -/
structure ElfSection where
  index : Nat
  name : String
  type : Nat
  flags : Nat
  size : Nat
  align : Nat
  link : Nat
  info : Nat
  entsize : Nat
  data : Array UInt8

private def readSection (j : Json) : Except String ElfSection := do
  let s ← field j "Section"
  let type ← nat s ["Type", "RawValue"]
  -- `SHT_NOBITS` sections (`.bss`) have no data.
  let data ← if type == 8 then pure #[] else
    (← arr s ["SectionData", "Bytes"]).mapM fun b =>
      match b.getNat? with
      | .ok n => if n < 256 then pure n.toUInt8 else throw "llvm-readobj: byte out of range"
      | .error _ => throw "llvm-readobj: section bytes are not numbers"
  return { index := ← nat s ["Index"], name := ← str s ["Name", "Value"], type,
           flags := ← nat s ["Flags", "RawFlags"], size := ← nat s ["Size"],
           align := ← nat s ["AddressAlignment"], link := ← nat s ["Link"],
           info := ← nat s ["Info"], entsize := ← nat s ["EntrySize"], data }

private def need (b : Bool) (msg : String) : Except String Unit :=
  if b then pure () else throw msg

/-- The `st_other` byte: a number for the null symbol, an object with `RawFlags` otherwise. -/
private def symOther (s : Json) : Except String Nat := do
  let o ← field s "Other"
  match o.getNat? with
  | .ok n => pure n
  | .error _ => nat o ["RawFlags"]

/-- The ELF header fields `as` produces for a relocatable x86-64 object, checked on the raw
bytes of the file, independently of LLVM: the magic, ELFCLASS64, little-endian, EV_CURRENT,
OS/ABI SystemV, ABI version 0 and zero padding; then `e_type` ET_REL, `e_machine` EM_X86_64,
`e_version` 1, `e_entry` 0, `e_phoff` 0, `e_flags` 0, `e_ehsize` 64, `e_phentsize` 0,
`e_phnum` 0 and `e_shentsize` 64. An archive, a bitcode file or any other container fails. -/
def checkHeaderBytes (b : ByteArray) : Except String Unit := do
  need (b.size ≥ 64) "the object is shorter than an ELF64 header"
  let u8 (i : Nat) : Nat := (b.get! i).toNat
  let le (i n : Nat) : Nat := (List.range n).foldr (fun k acc => acc * 256 + u8 (i + k)) 0
  need ((List.range 4).map u8 == [0x7f, 0x45, 0x4c, 0x46]) "the object does not start with the ELF magic"
  need ((List.range 12).map (fun k => u8 (4 + k)) == [2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0])
    "the ELF identification is not ELF64, little-endian, version 1, SystemV, ABI 0, zero padding"
  need (le 16 2 == 1) "the object is not ET_REL"
  need (le 18 2 == 62) "the object is not EM_X86_64"
  need (le 20 4 == 1 && le 24 8 == 0 && le 32 8 == 0 && le 48 4 == 0)
    "the ELF header's version, entry, program header offset or flags are not those of `as`"
  need (le 52 2 == 64 && le 54 2 == 0 && le 56 2 == 0 && le 58 2 == 64)
    "the ELF header's sizes are not those of `as`"

/-- `R_X86_64_PLT32`, the type of the fallback relocation. -/
def R_X86_64_PLT32 : Nat := 4

/-- `R_X86_64_PC32`, the type of the gate relocation. -/
def R_X86_64_PC32 : Nat := 2

/-- Check conditions 1–4 for routine `sym` in the file `path` (2'–4' with a fallback symbol, 2''–4''
with a gate), and return the bytes of `.text.sym` and the offsets of the fallback and gate
relocations. -/
def checkElf (sym path : String) (readobj : Json) (fallback : Option String := none)
    (gate : Option String := none) : Except String (ByteArray × Option Nat × Option Nat) := do
  need (gate.isNone || fallback.isSome) "a gate needs a fallback symbol"
  let nrel := if gate.isSome then 2 else 1
  let files ← (readobj.getArr?).mapError fun _ => "llvm-readobj output is not an array"
  let #[file] := files | throw "llvm-readobj output does not describe exactly one file"
  let obj ← (file.getObj?).mapError fun _ => "llvm-readobj output is not an object"
  let [(key, f)] := obj.toList | throw "llvm-readobj output does not describe exactly one file"
  -- An archive member would be reported under another key (`path(member)`).
  need (key == path) s!"llvm-readobj describes `{key}`, not `{path}`"
  need ((← str f ["FileSummary", "File"]) == path) s!"llvm-readobj describes a file other than `{path}`"
  -- 1. File.
  need ((← str f ["FileSummary", "Format"]) == "elf64-x86-64") "the object is not ELF64 x86-64"
  need ((← nat f ["ElfHeader", "Ident", "OS/ABI", "RawValue"]) == 0) "the OS/ABI is not SystemV"
  need ((← nat f ["ElfHeader", "Ident", "ABIVersion"]) == 0) "the ABI version is not 0"
  need ((← nat f ["ElfHeader", "Ident", "FileVersion"]) == 1) "the ELF identification version is not 1"
  need ((← arr f ["ElfHeader", "Ident", "Unused", "Bytes"]).all (·.getNat?.toOption == some 0))
    "the ELF identification padding is not zero"
  need ((← nat f ["ElfHeader", "Version"]) == 1) "the ELF version is not 1"
  need ((← nat f ["ElfHeader", "Entry"]) == 0) "the entry point is not 0"
  need ((← nat f ["ElfHeader", "Flags", "RawFlags"]) == 0) "the ELF flags are not 0"
  need ((← nat f ["ElfHeader", "Ident", "Class", "RawValue"]) == 2) "the object is not ELF64"
  need ((← nat f ["ElfHeader", "Ident", "DataEncoding", "RawValue"]) == 1)
    "the object is not little-endian"
  need ((← nat f ["ElfHeader", "Machine", "RawValue"]) == 62) "the object is not EM_X86_64"
  need ((← str f ["ElfHeader", "Type"]) == "Relocatable (0x1)") "the object is not ET_REL"
  -- 2. Sections.
  let secs ← (← arr f ["Sections"]).mapM readSection
  for h : i in [:secs.size] do
    need (secs[i].index == i) "llvm-readobj lists the sections out of order"
  let some null := secs[0]? | throw "the object has no sections"
  need (null.type == 0 && null.name == "") "section 0 is not the null section"
  let text := s!".text.{sym}"
  let rela := s!".rela.text.{sym}"
  let expected := ["", ".text", ".data", ".bss", text] ++ (if fallback.isSome then [rela] else []) ++
    [".note.GNU-stack", ".note.gnu.property", ".symtab", ".strtab", ".shstrtab"]
  for s in secs do
    unless expected.contains s.name do
      throw s!"the object has an unexpected section `{s.name}`"
  for n in expected do
    need ((secs.filter (·.name == n)).size == 1) s!"the object must have exactly one section `{n}`"
  let get (n : String) : Except String ElfSection := match secs.find? (·.name == n) with
    | some s => pure s
    | none => throw s!"the object has no section `{n}`"
  -- Every section has exactly its role: type, flags, link, info and entry size (and, for the
  -- empty ones, size 0). `(type, flags, link, info, entsize)`; `SHT_PROGBITS = 1`,
  -- `SHT_SYMTAB = 2`, `SHT_STRTAB = 3`, `SHT_NOBITS = 8`; `SHF_WRITE | SHF_ALLOC = 3`,
  -- `SHF_ALLOC | SHF_EXECINSTR = 6`.
  let t ← get text
  let strtab ← get ".strtab"
  let shstrtab ← get ".shstrtab"
  let symtab ← get ".symtab"
  let role (s : ElfSection) (type flags link info entsize : Nat) : Except String Unit :=
    need (s.type == type && s.flags == flags && s.link == link && s.info == info &&
      s.entsize == entsize)
      s!"section `{s.name}` does not have the expected type, flags, link, info and entry size"
  role null 0 0 0 0 0
  need (null.size == 0 && null.align == 0) "section 0 is not the null section"
  role t 1 6 0 0 0
  role (← get ".text") 1 6 0 0 0
  role (← get ".data") 1 3 0 0 0
  role (← get ".bss") 8 3 0 0 0
  role (← get ".note.GNU-stack") 1 0 0 0 0
  -- The SHSTK note: `SHT_NOTE = 7`, `SHF_ALLOC = 2`.
  let note ← get ".note.gnu.property"
  role note 7 2 0 0 0
  need (note.align == 8 && note.size == shstkNoteBytes.size && note.data == shstkNoteBytes.data)
    "section `.note.gnu.property` is not exactly the SHSTK property note"
  -- `.symtab` links to `.strtab`; `info` is the index of the first global symbol (after the null
  -- symbol); each entry is 24 bytes, and there are two.
  role symtab 2 0 strtab.index 1 24
  let nsyms := if gate.isSome then 4 else if fallback.isSome then 3 else 2
  need (symtab.size == 24 * nsyms) s!"`.symtab` must hold exactly \
    {match nsyms with | 2 => "two" | 3 => "three" | _ => "four"} symbols"
  -- The relocation section: `SHT_RELA = 4`, `SHF_INFO_LINK = 0x40`, right after `.text.S`.
  if fallback.isSome then
    let r ← get rela
    role r 4 0x40 symtab.index t.index 24
    need (r.index == t.index + 1 && r.align == 8 && r.size == 24 * nrel &&
        r.data.size == 24 * nrel)
      s!"section `{rela}` is not {if nrel == 1 then "one relocation entry" else
        "two relocation entries"} for `{text}`, right after it"
  role strtab 3 0 0 0 0
  role shstrtab 3 0 0 0 0
  need ((← str f ["ElfHeader", "StringTableSectionIndex"]) == toString shstrtab.index)
    "the section-name string table is not `.shstrtab`"
  need ((← str f ["ElfHeader", "SectionHeaderCount"]) == toString secs.size)
    "the section-header count does not match the sections listed"
  need ((← nat f ["ElfHeader", "ProgramHeaderCount"]) == 0) "the object has program headers"
  need (t.align == 16) s!"the alignment of `{text}` is {t.align}, not 16"
  need (t.data.size == t.size) s!"llvm-readobj returned {t.data.size} bytes of `{text}`, not {t.size}"
  for n in [".text", ".data", ".bss", ".note.GNU-stack"] do
    need ((← get n).size == 0) s!"section `{n}` must be empty"
  -- 3. Symbols.
  let syms ← arr f ["Symbols"]
  need (syms.size == nsyms) <| match fallback, gate with
    | none, _ => s!"the object must have exactly one symbol, `{sym}`, but has {syms.size - 1}"
    | some fb, none => s!"the object must have exactly two symbols, `{sym}` and `{fb}`, but has \
        {syms.size - 1}"
    | some fb, some g => s!"the object must have exactly three symbols, `{sym}`, `{g}` and \
        `{fb}`, but has {syms.size - 1}"
  let some s0 := syms[0]? | throw "the object has no symbols"
  let some s1 := syms[1]? | throw "the object has no symbols"
  let s0 ← field s0 "Symbol"
  need ((← str s0 ["Name", "Value"]) == "" && (← nat s0 ["Value"]) == 0 &&
    (← nat s0 ["Size"]) == 0 && (← nat s0 ["Binding", "RawValue"]) == 0 &&
    (← nat s0 ["Type", "RawValue"]) == 0 && (← symOther s0) == 0 &&
    (← nat s0 ["Section", "RawValue"]) == 0) "symbol 0 is not the null symbol"
  let s1 ← field s1 "Symbol"
  need ((← str s1 ["Name", "Value"]) == sym) s!"the object's symbol is not `{sym}`"
  need ((← nat s1 ["Binding", "RawValue"]) == 1) s!"`{sym}` is not STB_GLOBAL"
  need ((← nat s1 ["Type", "RawValue"]) == 2) s!"`{sym}` is not STT_FUNC"
  need ((← symOther s1) == 2) s!"`{sym}` is not STV_HIDDEN"
  need ((← nat s1 ["Section", "RawValue"]) == t.index) s!"`{sym}` is not in `{text}`"
  need ((← nat s1 ["Value"]) == 0) s!"`{sym}` is not at the start of `{text}`"
  need ((← nat s1 ["Size"]) == t.size)
    s!"the size of `{sym}` is not the size of `{text}` ({t.size})"
  -- 4. Relocations: no relocation section (checked with the section list above), or, with a
  -- fallback symbol, only `.rela.text.S`.
  for s in secs do
    need ((s.type != 4 && s.type != 9) || (fallback.isSome && s.name == rela))
      s!"the object has a relocation section `{s.name}`"
  let some fb := fallback | return (⟨t.data⟩, none, none)
  -- 3''. The gate's flag, symbol 2, before the fallback symbol.
  let fbIdx := if gate.isSome then 3 else 2
  if let some g := gate then
    let some sg := syms[2]? | throw "the object has no flag symbol"
    let sg ← field sg "Symbol"
    need ((← str sg ["Name", "Value"]) == g) s!"the object's second symbol is not `{g}`"
    need ((← nat sg ["Section", "RawValue"]) == 0) s!"`{g}` is defined in the object"
    need ((← nat sg ["Binding", "RawValue"]) == 1) s!"`{g}` is not STB_GLOBAL"
    need ((← nat sg ["Type", "RawValue"]) == 0) s!"`{g}` is not STT_NOTYPE"
    need ((← symOther sg) == 2) s!"`{g}` is not STV_HIDDEN"
    need ((← nat sg ["Value"]) == 0 && (← nat sg ["Size"]) == 0) s!"`{g}` has a value or a size"
  -- 3'. The fallback symbol.
  let some s2 := syms[fbIdx]? | throw "the object has no fallback symbol"
  let s2 ← field s2 "Symbol"
  need ((← str s2 ["Name", "Value"]) == fb)
    s!"the object's {if gate.isSome then "third" else "second"} symbol is not `{fb}`"
  need ((← nat s2 ["Section", "RawValue"]) == 0) s!"`{fb}` is defined in the object"
  need ((← nat s2 ["Binding", "RawValue"]) == 1) s!"`{fb}` is not STB_GLOBAL"
  need ((← nat s2 ["Type", "RawValue"]) == 0) s!"`{fb}` is not STT_NOTYPE"
  need ((← symOther s2) == 0) s!"`{fb}` is not STV_DEFAULT"
  need ((← nat s2 ["Value"]) == 0 && (← nat s2 ["Size"]) == 0) s!"`{fb}` has a value or a size"
  -- 4'. The relocation entry: `r_offset`, `r_info` (symbol index in the high 32 bits, type in
  -- the low ones) and `r_addend`, little-endian.
  -- 4''. With a gate, the first entry is the gate's.
  let r ← get rela
  let le (i n : Nat) : Nat := (List.range n).foldr (fun k acc => acc * 256 + (r.data[i + k]!).toNat) 0
  let gateOff ← match gate with
    | none => pure none
    | some g =>
      let info := le 8 8
      need (info % 2 ^ 32 == R_X86_64_PC32)
        s!"the first relocation in `{rela}` has type {info % 2 ^ 32}, not R_X86_64_PC32"
      need (info / 2 ^ 32 == 2) s!"the first relocation in `{rela}` is not against `{g}`"
      need (le 16 8 == 2 ^ 64 - 5) s!"the first relocation in `{rela}` does not have the addend -5"
      pure (some (le 0 8))
  let b := 24 * (nrel - 1)
  let info := le (b + 8) 8
  need (info % 2 ^ 32 == R_X86_64_PLT32)
    s!"the fallback relocation in `{rela}` has type {info % 2 ^ 32}, not R_X86_64_PLT32"
  need (info / 2 ^ 32 == fbIdx) s!"the fallback relocation in `{rela}` is not against `{fb}`"
  need (le (b + 16) 8 == 2 ^ 64 - 4)
    s!"the fallback relocation in `{rela}` does not have the addend -4"
  return (⟨t.data⟩, some (le b 8), gateOff)

/-- A checked routine, from its evidence: its symbol, the bytes of its `.text.S`, its fallback
symbol with the offset of the displacement that its relocation applies to, and, for a gated
routine, the gate's flag with the offset of the gate's displacement. -/
structure Checked where
  symbol : String
  bytes : ByteArray
  fallback : Option (String × Nat) := none
  gate : Option (String × Nat) := none

/-- The checks on the `ld -r` aggregate of a module's routine objects, `members` (from their
evidence): ELF64 x86-64 `ET_REL`; the sections
are the null section, empty `.text`, `.data`, `.bss` and `.note.GNU-stack`, the SHSTK property
note `.note.gnu.property`, `.symtab`, `.strtab`, `.shstrtab`, and one `.text.S` per routine (`SHT_PROGBITS`, `AX`, alignment 16) whose contents are
exactly the routine's checked bytes, and nothing else (in particular no relocation section other
than those below); the symbols are the null symbol, local section symbols, and for each routine
`S`: `STB_GLOBAL`, `STT_FUNC`, `STV_HIDDEN`, at offset 0 of `.text.S`, covering it.

A routine with a fallback symbol `F` also has `.rela.text.S` (`SHT_RELA`, `SHF_INFO_LINK`, linked
to `.symtab`, applying to `.text.S`), with exactly one entry: `R_X86_64_PLT32` against `F` at
the offset its evidence records, addend −4; and `F` is a symbol of the aggregate: undefined,
`STB_GLOBAL`, `STT_NOTYPE`, `STV_DEFAULT`, once. A gated routine with the flag `G` has two entries
there: first `R_X86_64_PC32` against `G` at the offset its evidence records, addend −5, then the
fallback's; and `G` is a symbol of the aggregate: undefined, `STB_GLOBAL`, `STT_NOTYPE`,
`STV_HIDDEN`, once (routines with the same capability set share it). -/
def checkAggregate (path : String) (readobj : Json) (members : Array Checked) :
    Except String Unit := do
  let files ← (readobj.getArr?).mapError fun _ => "llvm-readobj output is not an array"
  let #[file] := files | throw "llvm-readobj output does not describe exactly one file"
  let obj ← (file.getObj?).mapError fun _ => "llvm-readobj output is not an object"
  let [(key, f)] := obj.toList | throw "llvm-readobj output does not describe exactly one file"
  need (key == path) s!"llvm-readobj describes `{key}`, not `{path}`"
  need ((← str f ["FileSummary", "Format"]) == "elf64-x86-64") "the aggregate is not ELF64 x86-64"
  need ((← str f ["ElfHeader", "Type"]) == "Relocatable (0x1)") "the aggregate is not ET_REL"
  need ((← nat f ["ElfHeader", "ProgramHeaderCount"]) == 0) "the aggregate has program headers"
  let secs ← (← arr f ["Sections"]).mapM readSection
  for h : i in [:secs.size] do
    need (secs[i].index == i) "llvm-readobj lists the sections out of order"
  let texts := members.map fun m => s!".text.{m.symbol}"
  let relas := (members.filter (·.fallback.isSome)).map fun m => s!".rela.text.{m.symbol}"
  let fixed := ["", ".text", ".data", ".bss", ".note.GNU-stack", ".note.gnu.property", ".symtab",
    ".strtab", ".shstrtab"]
  for s in secs do
    unless fixed.contains s.name || texts.contains s.name || relas.contains s.name do
      throw s!"the aggregate has an unexpected section `{s.name}`"
  -- An object without symbols (a module without routines) has no symbol table.
  let optional := if members.isEmpty then [".symtab", ".strtab"] else []
  for n in fixed ++ texts.toList ++ relas.toList do
    let k := (secs.filter (·.name == n)).size
    need (k == 1 || (k == 0 && optional.contains n))
      s!"the aggregate must have exactly one section `{n}`"
  let get (n : String) : Except String ElfSection := match secs.find? (·.name == n) with
    | some s => pure s
    | none => throw s!"the aggregate has no section `{n}`"
  let role (s : ElfSection) (type flags : Nat) : Except String Unit :=
    need (s.type == type && s.flags == flags && s.link == 0 && s.info == 0 && s.entsize == 0)
      s!"section `{s.name}` does not have the expected type, flags, link, info and entry size"
  role (← get ".text") 1 6
  role (← get ".data") 1 3
  role (← get ".bss") 8 3
  role (← get ".note.GNU-stack") 1 0
  for n in [".text", ".data", ".bss", ".note.GNU-stack"] do
    need ((← get n).size == 0) s!"section `{n}` of the aggregate must be empty"
  -- The SHSTK note, which `ld -r` keeps when every member has it.
  let note ← get ".note.gnu.property"
  need (note.type == 7 && note.flags == 2 && note.link == 0 && note.info == 0 &&
      note.align == 8 && note.data == shstkNoteBytes.data)
    "section `.note.gnu.property` of the aggregate is not exactly the SHSTK property note"
  need ((← get ".shstrtab").type == 3) "`.shstrtab` is not SHT_STRTAB"
  if secs.any (·.name == ".symtab") || secs.any (·.name == ".strtab") then
    let strtab ← get ".strtab"
    let symtab ← get ".symtab"
    need (symtab.type == 2 && symtab.link == strtab.index && symtab.entsize == 24)
      "`.symtab` of the aggregate does not have the expected type, link and entry size"
    need (strtab.type == 3) "`.strtab` is not SHT_STRTAB"
  for s in secs do
    need ((s.type != 4 && s.type != 9) || relas.contains s.name)
      s!"the aggregate has a relocation section `{s.name}`"
  let syms ← (← arr f ["Symbols"]).mapM (field · "Symbol")
  for m in members do
    let some (fb, off) := m.fallback | continue
    let sym := m.symbol
    need (!members.any (·.symbol == fb) &&
        (members.filter (·.fallback.map (·.1) == some fb)).size == 1)
      s!"the fallback symbol `{fb}` of `{sym}` is a routine's symbol, or another routine's fallback"
    let t ← get s!".text.{sym}"
    let r ← get s!".rela.text.{sym}"
    let nrel := if m.gate.isSome then 2 else 1
    need (r.type == 4 && r.flags == 0x40 && r.link == (← get ".symtab").index &&
        r.info == t.index && r.entsize == 24 && r.size == 24 * nrel && r.data.size == 24 * nrel)
      s!"section `{r.name}` of the aggregate is not {if nrel == 1 then "one relocation entry" else
        "two relocation entries"} for `{t.name}`"
    let le (i n : Nat) : Nat := (List.range n).foldr (fun k acc => acc * 256 + (r.data[i + k]!).toNat) 0
    if let some (g, goff) := m.gate then
      let info := le 8 8
      let some x := syms[info / 2 ^ 32]? | throw s!"the relocation in `{r.name}` names no symbol"
      need (le 0 8 == goff && info % 2 ^ 32 == R_X86_64_PC32 && le 16 8 == 2 ^ 64 - 5 &&
          (← str x ["Name", "Value"]) == g)
        s!"the first relocation in `{r.name}` of the aggregate is not R_X86_64_PC32 against \
          `{g}` at offset {goff}, addend -5, as the evidence of `{sym}` records"
    let b := 24 * (nrel - 1)
    let info := le (b + 8) 8
    let some x := syms[info / 2 ^ 32]? | throw s!"the relocation in `{r.name}` names no symbol"
    need (le b 8 == off && info % 2 ^ 32 == R_X86_64_PLT32 && le (b + 16) 8 == 2 ^ 64 - 4 &&
        (← str x ["Name", "Value"]) == fb)
      s!"the relocation in `{r.name}` of the aggregate is not R_X86_64_PLT32 against `{fb}` at \
        offset {off}, addend -4, as the evidence of `{sym}` records"
  for m in members do
    let sym := m.symbol
    let bytes := m.bytes
    let t ← get s!".text.{sym}"
    role t 1 6
    need (t.align == 16) s!"the alignment of `{t.name}` in the aggregate is {t.align}, not 16"
    need (t.size == bytes.size && t.data == bytes.data)
      s!"the bytes of `{t.name}` in the aggregate are not the checked bytes of `{sym}`"
  -- Symbols.
  if let some s0 := syms[0]? then
    need ((← str s0 ["Name", "Value"]) == "" && (← nat s0 ["Binding", "RawValue"]) == 0 &&
      (← nat s0 ["Type", "RawValue"]) == 0 && (← nat s0 ["Section", "RawValue"]) == 0)
      "symbol 0 of the aggregate is not the null symbol"
  let mut seen : Array String := #[]
  for s in syms.extract 1 syms.size do
    let ty ← nat s ["Type", "RawValue"]
    let name ← str s ["Name", "Value"]
    if ty == 3 then
      -- A local section symbol, as `ld -r` adds them.
      need ((← nat s ["Binding", "RawValue"]) == 0 && (← nat s ["Value"]) == 0 &&
        (← nat s ["Size"]) == 0 && (← symOther s) == 0)
        s!"the section symbol for `{name}` in the aggregate is not local, at 0, of size 0"
      continue
    need (!seen.contains name) s!"the aggregate has the symbol `{name}` more than once"
    seen := seen.push name
    if members.any (·.gate.map (·.1) == some name) then
      -- A gate's flag: the reference of a gate relocation.
      need (!members.any (·.symbol == name) && !members.any (·.fallback.map (·.1) == some name))
        s!"the flag `{name}` is a routine's symbol or a fallback symbol"
      need ((← nat s ["Section", "RawValue"]) == 0 && (← nat s ["Binding", "RawValue"]) == 1 &&
        ty == 0 && (← symOther s) == 2 && (← nat s ["Value"]) == 0 && (← nat s ["Size"]) == 0)
        s!"the flag `{name}` is not undefined, STB_GLOBAL, STT_NOTYPE and STV_HIDDEN in the \
          aggregate"
      continue
    if members.any (·.fallback.map (·.1) == some name) then
      -- A fallback symbol: the reference of the one relocation.
      need ((← nat s ["Section", "RawValue"]) == 0 && (← nat s ["Binding", "RawValue"]) == 1 &&
        ty == 0 && (← symOther s) == 0 && (← nat s ["Value"]) == 0 && (← nat s ["Size"]) == 0)
        s!"the fallback symbol `{name}` is not undefined, STB_GLOBAL, STT_NOTYPE and STV_DEFAULT \
          in the aggregate"
      continue
    let some m := members.find? (·.symbol == name) |
      throw s!"the aggregate has an unexpected symbol `{name}`"
    let bytes := m.bytes
    let t ← get s!".text.{name}"
    need ((← nat s ["Binding", "RawValue"]) == 1) s!"`{name}` is not STB_GLOBAL in the aggregate"
    need (ty == 2) s!"`{name}` is not STT_FUNC in the aggregate"
    need ((← symOther s) == 2) s!"`{name}` is not STV_HIDDEN in the aggregate"
    need ((← nat s ["Section", "RawValue"]) == t.index) s!"`{name}` is not in `{t.name}`"
    need ((← nat s ["Value"]) == 0 && (← nat s ["Size"]) == bytes.size)
      s!"`{name}` does not cover `{t.name}` in the aggregate"
  for m in members do
    need (seen.contains m.symbol) s!"the aggregate does not define `{m.symbol}`"
    if let some (fb, _) := m.fallback then
      need (seen.contains fb) s!"the aggregate has no symbol `{fb}`"
    if let some (g, _) := m.gate then
      need (seen.contains g) s!"the aggregate has no symbol `{g}`"

end AsmExtern.ObjCheck
