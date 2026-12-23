/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Init.Data.ByteArray
public import Init.Data.Array.Basic

/-!
# A reader for linked ELF64 images

The image check reads the final executable or shared library from its raw bytes, without LLVM or
binutils: the ELF header, the program headers, the section headers, the static (`.symtab`) and
dynamic (`.dynsym`) symbol tables, the dynamic section (through `PT_DYNAMIC`, not by section name),
the dynamic relocations it names (`DT_RELA`, `DT_JMPREL`), and the GNU property notes. Every read
is bounds-checked: a truncated or malformed file is an error, never a default value.

Only what the image check needs is decoded. Symbol names are materialized only when they start with
a given prefix (an image has hundreds of thousands of symbols).
-/

public section

namespace AsmExtern.ImageCheck.Elf

/-- A bounds-checked little-endian read of `n ≤ 8` bytes at `off`. -/
def le (b : ByteArray) (off n : Nat) : Except String Nat := do
  unless off + n ≤ b.size do throw s!"the file is truncated (a read at offset {off} of {n} bytes)"
  let mut v := 0
  for i in [0:n] do
    v := v + (b.get! (off + i)).toNat <<< (8 * i)
  return v

def u8 (b : ByteArray) (off : Nat) : Except String Nat := le b off 1
def u16 (b : ByteArray) (off : Nat) : Except String Nat := le b off 2
def u32 (b : ByteArray) (off : Nat) : Except String Nat := le b off 4
def u64 (b : ByteArray) (off : Nat) : Except String Nat := le b off 8

/-- The NUL-terminated string at `off`, as raw bytes. -/
def cstrBytes (b : ByteArray) (off : Nat) : Except String ByteArray := do
  unless off < b.size do throw s!"a string offset ({off}) is outside the file"
  let mut i := off
  while i < b.size && b.get! i != 0 do
    i := i + 1
  unless i < b.size do throw s!"the string at offset {off} is not terminated"
  return b.extract off i

def cstr (b : ByteArray) (off : Nat) : Except String String := do
  match String.fromUTF8? (← cstrBytes b off) with
  | some s => pure s
  | none => throw s!"the string at offset {off} is not UTF-8"

/-- Whether the NUL-terminated string at `off` starts with `pre`. -/
def startsWithAt (b : ByteArray) (off : Nat) (pre : ByteArray) : Bool := Id.run do
  for i in [0:pre.size] do
    if off + i ≥ b.size || b.get! (off + i) != pre.get! i then return false
  return true

structure Header where
  /-- `e_type`: 2 for `ET_EXEC`, 3 for `ET_DYN`. -/
  type : Nat
  phoff : Nat
  phnum : Nat
  shoff : Nat
  shnum : Nat
  shstrndx : Nat

structure Phdr where
  type : Nat
  flags : Nat
  offset : Nat
  vaddr : Nat
  filesz : Nat
  memsz : Nat

structure Shdr where
  index : Nat
  name : String
  type : Nat
  flags : Nat
  addr : Nat
  offset : Nat
  size : Nat
  link : Nat
  info : Nat
  entsize : Nat

/-- A symbol whose name has the prefix the reader was asked for. -/
structure Sym where
  index : Nat
  name : String
  value : Nat
  size : Nat
  /-- `STB_*` -/
  bind : Nat
  /-- `STT_*` -/
  type : Nat
  /-- `STV_*` (the low two bits of `st_other`) -/
  vis : Nat
  shndx : Nat

/-- A dynamic relocation (`Elf64_Rela`). -/
structure Rela where
  offset : Nat
  type : Nat
  sym : Nat
  /-- Which table it came from (`DT_RELA` or `DT_JMPREL`). -/
  table : String
  /-- The addend, as an unsigned 64-bit value. -/
  addend : Nat := 0

def PT_LOAD := 1
def PT_DYNAMIC := 2
def PT_NOTE := 4
def PT_GNU_PROPERTY := 0x6474e553
def PF_X := 1
def PF_W := 2
def PF_R := 4
def SHT_SYMTAB := 2
def SHT_DYNSYM := 11
def SHN_UNDEF := 0

/-- The ELF header of a linked x86-64 image: ELF64, little-endian, version 1, `EM_X86_64`,
`ET_EXEC` or `ET_DYN`, with 56-byte program headers and 64-byte section headers. -/
def header (b : ByteArray) : Except String Header := do
  unless b.size ≥ 64 do throw "the file is shorter than an ELF64 header"
  unless (← u32 b 0) == 0x464c457f do throw "the file is not an ELF file"
  unless (← u8 b 4) == 2 && (← u8 b 5) == 1 && (← u8 b 6) == 1 do
    throw "the file is not a little-endian ELF64 file, version 1"
  let type ← u16 b 16
  unless type == 2 || type == 3 do throw s!"the file is not an executable or shared library (e_type {type})"
  unless (← u16 b 18) == 62 do throw "the file is not EM_X86_64"
  unless (← u16 b 54) == 56 && (← u16 b 58) == 64 do
    throw "the program or section header entry sizes are not those of ELF64"
  return { type, phoff := (← u64 b 32), phnum := (← u16 b 56), shoff := (← u64 b 40),
           shnum := (← u16 b 60), shstrndx := (← u16 b 62) }

def phdrs (b : ByteArray) (h : Header) : Except String (Array Phdr) := do
  let mut out := #[]
  for i in [0:h.phnum] do
    let o := h.phoff + 56 * i
    out := out.push { type := (← u32 b o), flags := (← u32 b (o + 4)), offset := (← u64 b (o + 8)),
                      vaddr := (← u64 b (o + 16)), filesz := (← u64 b (o + 32)),
                      memsz := (← u64 b (o + 40)) }
  return out

def shdrs (b : ByteArray) (h : Header) : Except String (Array Shdr) := do
  if h.shnum == 0 then return #[]
  let raw (i : Nat) : Except String (Nat × Shdr) := do
    let o := h.shoff + 64 * i
    let sh : Shdr := {
      index := i, name := "", type := (← u32 b (o + 4)), flags := (← u64 b (o + 8)),
      addr := (← u64 b (o + 16)), offset := (← u64 b (o + 24)), size := (← u64 b (o + 32)),
      link := (← u32 b (o + 40)), info := (← u32 b (o + 44)), entsize := (← u64 b (o + 56)) }
    return (← u32 b o, sh)
  let some (_, strtab) := (← (List.range h.shnum).mapM raw).toArray[h.shstrndx]?
    | throw "the section-name string table index is out of range"
  let mut out := #[]
  for i in [0:h.shnum] do
    let (n, s) ← raw i
    out := out.push { s with name := (← cstr b (strtab.offset + n)) }
  return out

/-- The symbols of the symbol table section `sec` (linked to its string table) whose names start
with `pre`. -/
def symbolsWithPrefix (b : ByteArray) (secs : Array Shdr) (sec : Shdr) (pre : String) :
    Except String (Array Sym) := do
  unless sec.entsize == 24 do throw s!"`{sec.name}` does not have 24-byte entries"
  let some str := secs[sec.link]? | throw s!"`{sec.name}` links to no string table"
  unless sec.offset + sec.size ≤ b.size && str.offset + str.size ≤ b.size do
    throw s!"`{sec.name}` or its string table is outside the file"
  let preB := pre.toUTF8
  let mut out := #[]
  for i in [0:sec.size / 24] do
    let o := sec.offset + 24 * i
    let n ← u32 b o
    unless n < str.size do throw s!"symbol {i} of `{sec.name}` has a name outside its string table"
    if startsWithAt b (str.offset + n) preB then
      let info ← u8 b (o + 4)
      let sym : Sym := {
        index := i, name := (← cstr b (str.offset + n)), bind := info >>> 4, type := info % 16,
        vis := (← u8 b (o + 5)) % 4, shndx := (← u16 b (o + 6)), value := (← u64 b (o + 8)),
        size := (← u64 b (o + 16)) }
      out := out.push sym
  return out

/-- The symbols whose names start with `pre`, in every symbol table (`SHT_SYMTAB` and
`SHT_DYNSYM`) of an x86-64 ELF64 file of any type: a relocatable object (a link input or an
archive member), an executable or a shared library. -/
def fileSymbolsWithPrefix (b : ByteArray) (pre : String) : Except String (Array Sym) := do
  unless b.size ≥ 64 do throw "the file is shorter than an ELF64 header"
  unless (← u32 b 0) == 0x464c457f do throw "the file is not an ELF file"
  unless (← u8 b 4) == 2 && (← u8 b 5) == 1 && (← u8 b 6) == 1 do
    throw "the file is not a little-endian ELF64 file, version 1"
  let type ← u16 b 16
  unless type == 1 || type == 2 || type == 3 do throw s!"the file has the ELF type {type}"
  unless (← u16 b 18) == 62 do throw "the file is not EM_X86_64"
  let shnum ← u16 b 60
  unless shnum == 0 || (← u16 b 58) == 64 do throw "the section header entry size is not 64"
  if shnum == 0 && (← u64 b 40) != 0 then throw "extended section numbering is not supported"
  let h : Header := { type, phoff := (← u64 b 32), phnum := (← u16 b 56), shoff := (← u64 b 40),
                      shnum, shstrndx := (← u16 b 62) }
  let secs ← shdrs b h
  let mut out := #[]
  for sec in secs do
    if sec.type == SHT_SYMTAB || sec.type == SHT_DYNSYM then
      out := out ++ (← symbolsWithPrefix b secs sec pre)
  return out

/-- The name of symbol `i` of the symbol table section `sec`. -/
def symbolName (b : ByteArray) (secs : Array Shdr) (sec : Shdr) (i : Nat) : Except String String := do
  let some str := secs[sec.link]? | throw s!"`{sec.name}` links to no string table"
  unless 24 * i < sec.size do throw s!"symbol {i} is outside `{sec.name}`"
  cstr b (str.offset + (← u32 b (sec.offset + 24 * i)))

/-- The file offset of virtual address `a`, through the file-backed part of a `PT_LOAD` segment. -/
def fileOffset (ps : Array Phdr) (a : Nat) : Option Nat :=
  (ps.find? fun p => p.type == PT_LOAD && p.vaddr ≤ a && a < p.vaddr + p.filesz).map
    fun p => p.offset + (a - p.vaddr)

/-- The entries of the dynamic section, read through `PT_DYNAMIC`. -/
def dynamic (b : ByteArray) (ps : Array Phdr) : Except String (Array (Nat × Nat)) := do
  let ds := ps.filter (·.type == PT_DYNAMIC)
  match ds with
  | #[] => return #[]
  | #[d] =>
    let mut out := #[]
    for i in [0:d.filesz / 16] do
      let tag ← u64 b (d.offset + 16 * i)
      if tag == 0 then break
      out := out.push (tag, ← u64 b (d.offset + 16 * i + 8))
    return out
  | _ => throw "the image has more than one PT_DYNAMIC segment"

/-- The `Elf64_Rela` entries of a table at virtual address `addr` of `size` bytes. -/
def relaTable (b : ByteArray) (ps : Array Phdr) (addr size : Nat) (table : String) :
    Except String (Array Rela) := do
  if size == 0 then return #[]
  unless size % 24 == 0 do throw s!"the {table} table's size is not a multiple of 24"
  let some off := fileOffset ps addr | throw s!"the {table} table is not in a loaded segment"
  unless off + size ≤ b.size do throw s!"the {table} table is outside the file"
  let mut out := #[]
  for i in [0:size / 24] do
    let o := off + 24 * i
    let info ← u64 b (o + 8)
    out := out.push { offset := (← u64 b o), type := info % (2 ^ 32), sym := info >>> 32, table,
                      addend := (← u64 b (o + 16)) }
  return out

/-- The `GNU_PROPERTY_X86_FEATURE_1_AND` values of the GNU property notes in the image's
`PT_NOTE` and `PT_GNU_PROPERTY` segments (one per note found). -/
def x86Features (b : ByteArray) (ps : Array Phdr) : Except String (Array Nat) := do
  let mut out := #[]
  for p in ps do
    unless p.type == PT_NOTE || p.type == PT_GNU_PROPERTY do continue
    let mut o := p.offset
    let stop := p.offset + p.filesz
    while o + 12 ≤ stop do
      let namesz ← u32 b o
      let descsz ← u32 b (o + 4)
      let type ← u32 b (o + 8)
      let align (n : Nat) := (n + 3) / 4 * 4
      let nameOff := o + 12
      let descOff := nameOff + align namesz
      if type == 5 && namesz == 4 && (← u32 b nameOff) == 0x00554e47 then
        let mut q := descOff
        while q + 8 ≤ descOff + descsz do
          let prType ← u32 b q
          let prSize ← u32 b (q + 4)
          if prType == 0xc0000002 then
            unless prSize == 4 do throw "a GNU_PROPERTY_X86_FEATURE_1_AND property is not 4 bytes"
            out := out.push (← u32 b (q + 8))
          q := q + 8 + (prSize + 7) / 8 * 8
        -- In ELF64, a property note's descriptor is padded to 8 bytes.
        o := descOff + (descsz + 7) / 8 * 8
      else
        o := descOff + align descsz
  return out

end AsmExtern.ImageCheck.Elf
