/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public meta import AsmExternalTests.Objects

/-! # `#eval` and `#reduce` of `@[asm_extern]` declarations

They warn that the verified assembly is not run, and use the prototype. A term that calls an
`@[asm_extern]` declaration through another definition is refused, since the interpreter has no
code for it. -/

open AsmExternalTests.Objects

namespace AsmExternalTests.Eval

-- The package builds with `warningAsError`; the warning is the behaviour under test.
set_option warningAsError false

/--
warning: `byteSize` is implemented by verified assembly, which `#eval` does not run: it uses the Lean prototype. Only compiled executables run the assembly.
---
info: 8
-/
#guard_msgs in
#eval byteSize "L∃∀N"

/--
warning: `byteSize`, `sizeSum` are implemented by verified assembly, which `#eval` does not run: it uses the Lean prototype. Only compiled executables run the assembly.
---
info: 4
---
info: 3
-/
#guard_msgs in
#eval do IO.println (byteSize "abcd"); return sizeSum ⟨#[1, 2]⟩ ⟨#[3]⟩

/--
warning: `byteSize` is implemented by verified assembly, which `#eval!` does not run: it uses the Lean prototype. Only compiled executables run the assembly.
---
info: true
-/
#guard_msgs in
#eval! byteSize "a" = 1

/--
warning: `byteSize` is implemented by verified assembly, which `#reduce` does not run: it reduces the Lean definition. Only compiled executables run the assembly.
---
info: byteSize "abc"
-/
#guard_msgs in
#reduce byteSize "abc"

meta def viaByteSize (s : String) : UInt64 := byteSize s + 1

/--
error: cannot evaluate: `viaByteSize` calls `byteSize`, which is implemented by verified assembly that the interpreter cannot run. Evaluate the prototype instead, or run the definition in a compiled executable.
-/
#guard_msgs in
#eval viaByteSize "ab"

/-- info: 3 -/
#guard_msgs in
#eval (1 : Nat) + 2

end AsmExternalTests.Eval
