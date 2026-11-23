/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import SQIR.Syntax.Frontend

/-! # Checked external input regressions -/

namespace SQIRTests.Frontend

open SQIR

example : (RawCircuit.check 3 [.h 0, .cx 0 2, .z 1]).isSome = true := by decide

example : RawCircuit.check 3 [.h 0, .cx 0 3, .z 1] = none := by decide

example : RawCircuit.check 3 [.h 0, .cx 2 2, .z 1] = none := by decide

example : RawCircuit.check 0 [] = some [] := rfl

example : RawCircuit.check 0 [.x 0] = none := by decide

example (n : Nat) (c : Circuit n) : RawCircuit.check n c.erase = some c :=
  c.check_erase

example {n : Nat} {raw : RawCircuit} {c : Circuit n}
    (h : RawCircuit.check n raw = some c) : c.erase = raw ∧ c.length = raw.length :=
  ⟨RawCircuit.erase_of_check h, RawCircuit.length_of_check h⟩

end SQIRTests.Frontend
