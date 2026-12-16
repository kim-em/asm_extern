#!/bin/sh
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Kim Morrison
#
# Regenerates is_elf64.s from is_elf64.c, with the flags of examples/SipHash/regenerate.sh. The
# committed file was produced by clang 15.0.7.
set -eu
cd "$(dirname "$0")"
${CLANG:-clang} -O2 -fno-asynchronous-unwind-tables -fno-addrsig -fno-ident -S is_elf64.c -o is_elf64.s
