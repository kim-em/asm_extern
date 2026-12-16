/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import AsmExternTests.Access
import AsmExternTests.Aligned
import AsmExternTests.AllBelow
import AsmExternTests.AluMem
import AsmExternTests.Arrays
import AsmExternTests.BitScan
import AsmExternTests.Blocks
import AsmExternTests.Command
import AsmExternTests.ConstLoads
import AsmExternTests.ConstPool
import AsmExternTests.Double
import AsmExternTests.Emit
import AsmExternTests.Errors
import AsmExternTests.Eval
import AsmExternTests.EvalNoMeta
import AsmExternTests.Exec
import AsmExternTests.Float
import AsmExternTests.Float64
import AsmExternTests.FloatCanon
import AsmExternTests.FloatConvert
import AsmExternTests.FloatSubset
import AsmExternTests.FloatTable
import AsmExternTests.Frames
import AsmExternTests.Freeze
import AsmExternTests.FreezeHelper
import AsmExternTests.Inc
import AsmExternTests.Include
import AsmExternTests.Info
import AsmExternTests.IsElf64
import AsmExternTests.IsZero
import AsmExternTests.Manifest
import AsmExternTests.Max
import AsmExternTests.ObjCheck
import AsmExternTests.Objects
import AsmExternTests.RoundTrip
import AsmExternTests.SignBits
import AsmExternTests.Signatures
import AsmExternTests.Stack
import AsmExternTests.StackMem
import AsmExternTests.Subset
import AsmExternTests.TypeArgs
import AsmExternTests.USizeRoutines
import SipHash
import FNV1a
import Mismatch
import Utf8Hash
import AsmExternDifftest.Generate

/-! # `lake exe asm_extern_difftest`

The differential test of this repository's routines: those of the test modules
(`tests/AsmExternTests`, all but the test executable's root) and of the examples
(`examples/`). Each is called through the trampoline and compared with its compiled prototype
(`AsmExternDifftest.Runtime`). -/

asm_extern_difftest_main
