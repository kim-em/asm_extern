/*
 * Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 * Authors: Kim Morrison
 */

#include <stddef.h>
#include <stdint.h>
#include <string.h>

/* Whether a Lean `ByteArray` starts with the identification of a little-endian ELF64 object
   for x86-64. `obj` is the object: its size is at offset 8 and its bytes start at offset 24. */
_Bool is_elf64(const uint8_t *obj) {
  size_t n;
  memcpy(&n, obj + 8, 8);
  const uint8_t *d = obj + 24;
  if (n < 20) return 0;
  uint32_t magic;
  memcpy(&magic, d, 4);
  uint16_t machine;
  memcpy(&machine, d + 18, 2);
  return magic == 0x464c457f && d[4] == 2 && d[5] == 1 && machine == 62;
}
