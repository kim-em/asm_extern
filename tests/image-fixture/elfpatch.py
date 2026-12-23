# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""Constructed-ELF fixtures for the image check: each command
copies a linked image with one change that the check must reject.

  elfpatch.py flip     IN OUT SYM      flip one byte of SYM's code
  elfpatch.py reloc-to IN OUT SYM      move an R_X86_64_RELATIVE entry to SYM - 4
  elfpatch.py reloc-ty IN OUT TYPE     change the type of an R_X86_64_RELATIVE entry to TYPE
  elfpatch.py zero-load IN OUT SYM      turn PT_GNU_STACK into a zero-filled PT_LOAD over SYM
  elfpatch.py writable IN OUT SYM      make the PT_LOAD segment holding SYM writable
  elfpatch.py sym-size IN OUT SYM      add 1 to SYM's st_size in `.symtab`
  elfpatch.py sym-addr IN OUT SYM      add 1 to SYM's st_value in `.symtab`
  elfpatch.py sym-to IN OUT SYM:TGT    move SYM in `.symtab` to TGT (its st_value and st_shndx)
  elfpatch.py sym-type IN OUT SYM      make SYM STT_OBJECT in `.symtab`
  elfpatch.py sym-bind IN OUT SYM      make SYM STB_GLOBAL with default visibility in `.symtab`
  elfpatch.py dyn-tag  IN OUT TAG      change the DT_DEBUG entry of `.dynamic` to TAG
  elfpatch.py dyn-set  IN OUT TAG=VAL  set the value of TAG in `.dynamic` (replacing DT_DEBUG if absent)
  elfpatch.py sym-dup  IN OUT SYM      give another defined function of `.symtab` SYM's name
  elfpatch.py short-file IN OUT SYM    end the file-backed part of SYM's PT_LOAD segment at SYM
  elfpatch.py dyn-def  IN OUT SYM      rename a `.dynsym` entry that no relocation names to SYM,
                                       defined at SYM's address
  elfpatch.py dyn-undef IN OUT SYM     the same, left undefined
  elfpatch.py rel32 IN OUT SYM:OFF[:N] add N (16 by default) to the 32-bit value at SYM + OFF (a
                                       displacement)
  elfpatch.py byte  IN OUT SYM:OFF:HEX set the byte at SYM + OFF to HEX
  elfpatch.py init-array IN OUT SYM    add 1 to the addend of the R_X86_64_RELATIVE entry whose
                                       addend is SYM's address
  elfpatch.py jmp-to IN OUT SYM:OFF:TGT point the rel32 of the `jmp` at SYM + OFF (its `e9`) at TGT
"""
import struct
import sys


def u16(b, o): return struct.unpack_from("<H", b, o)[0]
def u32(b, o): return struct.unpack_from("<I", b, o)[0]
def u64(b, o): return struct.unpack_from("<Q", b, o)[0]


def sections(b):
    shoff, shentsize, shnum, shstrndx = u64(b, 0x28), u16(b, 0x3A), u16(b, 0x3C), u16(b, 0x3E)
    out = []
    for i in range(shnum):
        o = shoff + i * shentsize
        out.append(dict(name=u32(b, o), type=u32(b, o + 4), addr=u64(b, o + 16),
                        offset=u64(b, o + 24), size=u64(b, o + 32), link=u32(b, o + 40),
                        entsize=u64(b, o + 56)))
    strtab = out[shstrndx]
    for s in out:
        n = strtab["offset"] + s["name"]
        s["name"] = b[n:b.index(b"\0", n)].decode()
    return out


def phdrs(b):
    phoff, phentsize, phnum = u64(b, 0x20), u16(b, 0x36), u16(b, 0x38)
    return [(phoff + i * phentsize,
             dict(type=u32(b, phoff + i * phentsize), flags=u32(b, phoff + i * phentsize + 4),
                  offset=u64(b, phoff + i * phentsize + 8), vaddr=u64(b, phoff + i * phentsize + 16),
                  filesz=u64(b, phoff + i * phentsize + 32)))
            for i in range(phnum)]


def symbol_entry(b, name):
    """The file offset of SYM's entry in `.symtab`."""
    secs = sections(b)
    symtab = next(s for s in secs if s["type"] == 2)
    strtab = secs[symtab["link"]]
    for i in range(symtab["size"] // 24):
        o = symtab["offset"] + 24 * i
        n = strtab["offset"] + u32(b, o)
        if b[n:b.index(b"\0", n)].decode() == name:
            return o
    sys.exit(f"elfpatch: no symbol {name}")


def symbol(b, name):
    return u64(b, symbol_entry(b, name) + 8)


def file_offset(b, addr):
    for _, p in phdrs(b):
        if p["type"] == 1 and p["vaddr"] <= addr < p["vaddr"] + p["filesz"]:
            return p["offset"] + addr - p["vaddr"]
    sys.exit(f"elfpatch: {addr:#x} is not file-backed")


def relative_entry(b):
    """The file offset of the first R_X86_64_RELATIVE entry of `.rela.dyn`."""
    rela = next(s for s in sections(b) if s["name"] == ".rela.dyn")
    for i in range(rela["size"] // 24):
        o = rela["offset"] + 24 * i
        if u64(b, o + 8) & 0xFFFFFFFF == 8:
            return o
    sys.exit("elfpatch: no R_X86_64_RELATIVE entry")


def dyn_entry_without_reloc(b, length):
    """A `.dynsym` entry that no dynamic relocation names, whose name can be overwritten with
    LENGTH bytes and a terminator: its own name if long enough, else running over the strings
    after it in `.dynstr` (which only changes other names into non-reserved ones)."""
    secs = sections(b)
    dynsym = next(s for s in secs if s["type"] == 11)
    dynstr = secs[dynsym["link"]]
    named = set()
    for s in secs:
        if s["type"] == 4 and s["link"] == secs.index(dynsym):
            for i in range(s["size"] // 24):
                named.add(u64(b, s["offset"] + 24 * i + 8) >> 32)
    starts = [u32(b, dynsym["offset"] + 24 * i) for i in range(1, dynsym["size"] // 24)]
    for i in range(1, dynsym["size"] // 24):
        if i in named:
            continue
        o = dynsym["offset"] + 24 * i
        if u32(b, o) == 0 or starts.count(u32(b, o)) > 1:
            continue
        n = dynstr["offset"] + u32(b, o)
        if n + length + 1 <= dynstr["offset"] + dynstr["size"]:
            return o, n
    sys.exit("elfpatch: no suitable `.dynsym` entry")


def main():
    cmd, src, dst, arg = sys.argv[1:5]
    b = bytearray(open(src, "rb").read())
    if cmd == "flip":
        b[file_offset(b, symbol(b, arg))] ^= 0x01
    elif cmd == "reloc-to":
        struct.pack_into("<Q", b, relative_entry(b), symbol(b, arg) - 4)
    elif cmd == "reloc-ty":
        o = relative_entry(b)
        struct.pack_into("<Q", b, o + 8, (u64(b, o + 8) & ~0xFFFFFFFF) | int(arg))
    elif cmd == "zero-load":
        s = symbol(b, arg)
        o, _ = next((o, p) for o, p in phdrs(b) if p["type"] == 0x6474E551)
        off = file_offset(b, s)
        # PT_LOAD, R+W, with no file-backed part: a zero-filled page over SYM.
        struct.pack_into("<IIQQQQQQ", b, o, 1, 6, off & ~0xFFF, s & ~0xFFF, s & ~0xFFF,
                         0, 0x1000, 0x1000)
    elif cmd == "writable":
        s = symbol(b, arg)
        o, _ = next((o, p) for o, p in phdrs(b)
                    if p["type"] == 1 and p["vaddr"] <= s < p["vaddr"] + p["filesz"])
        struct.pack_into("<I", b, o + 4, u32(b, o + 4) | 2)
    elif cmd == "sym-size":
        o = symbol_entry(b, arg)
        struct.pack_into("<Q", b, o + 16, u64(b, o + 16) + 1)
    elif cmd == "sym-addr":
        o = symbol_entry(b, arg)
        struct.pack_into("<Q", b, o + 8, u64(b, o + 8) + 1)
    elif cmd == "sym-to":
        name, tgt = arg.split(":")
        o, t = symbol_entry(b, name), symbol_entry(b, tgt)
        struct.pack_into("<H", b, o + 6, u16(b, t + 6))
        struct.pack_into("<Q", b, o + 8, u64(b, t + 8))
    elif cmd == "sym-type":
        o = symbol_entry(b, arg)
        b[o + 4] = (b[o + 4] & 0xF0) | 1
    elif cmd == "sym-bind":
        o = symbol_entry(b, arg)
        b[o + 4] = (1 << 4) | (b[o + 4] & 0x0F)
        b[o + 5] = 0
    elif cmd == "dyn-tag":
        dyn = next(s for s in sections(b) if s["type"] == 6)
        o = next(dyn["offset"] + 16 * i for i in range(dyn["size"] // 16)
                 if u64(b, dyn["offset"] + 16 * i) == 21)
        struct.pack_into("<Q", b, o, int(arg))
    elif cmd == "dyn-set":
        tag, val = (int(x) for x in arg.split("="))
        dyn = next(s for s in sections(b) if s["type"] == 6)
        entries = [dyn["offset"] + 16 * i for i in range(dyn["size"] // 16)]
        o = next((e for e in entries if u64(b, e) == tag), None)
        if o is None:
            o = next(e for e in entries if u64(b, e) == 21)
        struct.pack_into("<QQ", b, o, tag, val)
    elif cmd == "sym-dup":
        secs = sections(b)
        symtab = next(s for s in secs if s["type"] == 2)
        target = symbol_entry(b, arg)
        for i in range(1, symtab["size"] // 24):
            o = symtab["offset"] + 24 * i
            if o != target and b[o + 4] & 0xF == 2 and u16(b, o + 6) != 0:
                struct.pack_into("<I", b, o, u32(b, target))
                break
        else:
            sys.exit("elfpatch: no other function")
    elif cmd == "short-file":
        s = symbol(b, arg)
        o, p = next((o, p) for o, p in phdrs(b)
                    if p["type"] == 1 and p["vaddr"] <= s < p["vaddr"] + p["filesz"])
        struct.pack_into("<Q", b, o + 32, s - p["vaddr"])
    elif cmd in ("dyn-def", "dyn-undef"):
        name = arg.encode()
        o, n = dyn_entry_without_reloc(b, len(name))
        b[n:n + len(name) + 1] = name + b"\0"
        if cmd == "dyn-def":
            text = next(i for i, s in enumerate(sections(b)) if s["name"] == ".text")
            b[o + 4] = (1 << 4) | 2
            struct.pack_into("<H", b, o + 6, text)
            struct.pack_into("<Q", b, o + 8, symbol(b, arg))
        else:
            struct.pack_into("<H", b, o + 6, 0)
    elif cmd == "byte":
        name, off, val = arg.split(":")
        b[file_offset(b, symbol(b, name) + int(off))] = int(val, 16)
    elif cmd == "init-array":
        # The R_X86_64_RELATIVE entry of `.rela.dyn` whose addend is SYM's address (an
        # `.init_array` slot), pointed one byte further.
        rela = next(x for x in sections(b) if x["name"] == ".rela.dyn")
        at = symbol(b, arg)
        for i in range(rela["size"] // 24):
            o = rela["offset"] + 24 * i
            if u64(b, o + 8) & 0xFFFFFFFF == 8 and u64(b, o + 16) == at:
                struct.pack_into("<Q", b, o + 16, at + 1)
                break
        else:
            sys.exit(f"elfpatch: no R_X86_64_RELATIVE entry with the addend {at:#x}")
    elif cmd == "rel32":
        name, off, *n = arg.split(":")
        o = file_offset(b, symbol(b, name) + int(off))
        struct.pack_into("<I", b, o, (u32(b, o) + (int(n[0]) if n else 16)) % 2**32)
    elif cmd == "jmp-to":
        name, off, tgt = arg.split(":")
        at = symbol(b, name) + int(off)
        o = file_offset(b, at)
        if b[o] != 0xE9:
            sys.exit(f"elfpatch: no `jmp rel32` at {name}+{off}")
        struct.pack_into("<i", b, o + 1, symbol(b, tgt) - (at + 5))
    else:
        sys.exit(f"elfpatch: unknown command {cmd}")
    open(dst, "wb").write(b)


main()
