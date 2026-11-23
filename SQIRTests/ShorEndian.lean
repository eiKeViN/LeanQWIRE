/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import SQIR.Shor.Arithmetic.Endian
import SQIR.Shor.ReversibleSymbolic
public meta import SQIR.Shor.Arithmetic.Endian
public meta import SQIR.Shor.ReversibleSymbolic

/-! # Data-only endian relabeling keeps scratch and native gate count unchanged -/
namespace SQIRTests.ShorEndian
open SQIR hiding Circuit
open SQIR.Shor.Reversible SQIR.Shor.Arithmetic.Modular
set_option backward.isDefEq.respectTransparency false

#guard endianMap 4 (dataWire 4 0) == dataWire 4 3
#guard endianMap 4 (dataWire 4 1) == dataWire 4 2
#guard endianMap 4 (carryWire 4) == carryWire 4
#guard endianMap 4 (flagWire 4) == flagWire 4
#guard endianMap 4 (accumulatorWire 4 ⟨2, by decide⟩) == accumulatorWire 4 ⟨2, by decide⟩

def leToggle : Circuit (total 4) := .x (dataWire 4 0)
def beToggle : Circuit (total 4) := leToggle.map (endianMap 4)

theorem beToggle_valid : beToggle.Valid := by decide

/-- The LE least-significant-bit toggle becomes the actual BE least-significant wire. -/
theorem beToggle_clean :
    beToggle.eval (Shor.Orbit.cleanEncoding 4 (workspace 4) 0) =
      Shor.Orbit.cleanEncoding 4 (workspace 4) 1 :=
  eval_endianMap leToggle (by decide)

#guard (beToggle.compileSymbolic beToggle_valid).length == 1

/-- Native amplitude semantics uses the same clean-state bit order after extraction. -/
example :
    (beToggle.compileSymbolic beToggle_valid).realize.matrix.val.mulVec
      (Pi.single (Shor.Orbit.cleanEncoding 4 (workspace 4) 0) 1) =
        Pi.single (Shor.Orbit.cleanEncoding 4 (workspace 4) 1) 1 := by
  rw [Circuit.compileSymbolic_basis, beToggle_clean]

example (n x : Nat) :
    Shor.Orbit.cleanEncoding n (workspace n) x ∘ endianMap n = halfState n x 0 :=
  cleanEncoding_comp_endianMap n x

end SQIRTests.ShorEndian
