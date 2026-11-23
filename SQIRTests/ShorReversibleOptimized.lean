/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import SQIR.Shor.ReversibleOptimized
public meta import SQIR.Shor.ReversibleOptimized

/-! # Actual native CNOT/Toffoli peepholes and coherent outer controls -/
namespace SQIRTests.ShorReversibleOptimized
open SQIR hiding Circuit
open SQIR.Shor.Reversible
set_option backward.isDefEq.respectTransparency false

def cx : Circuit 4 := Circuit.cnot 0 1
def ccx : Circuit 4 := Circuit.toffoli 0 1 2
def cccx : Circuit 4 := .controlled 3 ccx
def conjunctionFlag : Circuit 4 := .seq ccx (.seq (Circuit.cnot 2 3) ccx.inverse)

theorem cx_valid : cx.Valid := by decide
theorem ccx_valid : ccx.Valid := by decide
theorem cccx_valid : cccx.Valid := by decide
theorem conjunctionFlag_valid : conjunctionFlag.Valid := by decide

#guard (cx.compileSymbolicOptimized cx_valid).length == 1
#guard (ccx.compileSymbolicOptimized ccx_valid).length == 15
#guard (cccx.compileSymbolicOptimized cccx_valid).length == 144
#guard (conjunctionFlag.compileSymbolicOptimized conjunctionFlag_valid).length == 31

/-- The optimized implementation still emits the exact expected complex basis amplitude. -/
example :
    (conjunctionFlag.compileSymbolicOptimized conjunctionFlag_valid).realize.matrix.val.mulVec
      (Pi.single (![true,true,false,false] : Register 4) 1) =
        Pi.single (![true,true,false,true] : Register 4) 1 := by
  rw [Circuit.compileSymbolicOptimized_basis]
  congr 1
  decide

/-- Coherent outer control also preserves the complete exact matrix, not only its truth table. -/
example : (cccx.compileSymbolicOptimized cccx_valid).realize.matrix =
    (cccx.compile cccx_valid).matrix :=
  Circuit.realize_compileSymbolicOptimized_matrix cccx cccx_valid

example : (conjunctionFlag.compileSymbolicOptimized conjunctionFlag_valid).length ≤
    conjunctionFlag.nativeBound :=
  Circuit.compileSymbolicOptimized_length_le conjunctionFlag conjunctionFlag_valid

end SQIRTests.ShorReversibleOptimized
