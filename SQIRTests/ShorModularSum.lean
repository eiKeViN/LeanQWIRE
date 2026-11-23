/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import SQIR.Shor.Arithmetic.ModularSum
import SQIR.Shor.ReversibleSymbolic

/-! # Actual modular-summer native circuits with complete workspace cleanup -/
namespace SQIRTests.ShorModularSum
open SQIR SQIR.Shor SQIR.Shor.Arithmetic.Modular
set_option backward.isDefEq.respectTransparency false

/-- A two-bit input controls actual additions of reduced weights, giving 2*2 mod3=1. -/
example : (modularSummer 2 3 2).eval (halfState 2 2 0)=halfState 2 2 1 := by
  exact eval_modularSummer (by decide) (by decide) (by decide)

/-- Full emitted U3/CNOT amplitudes, including every zero arithmetic workspace bit. -/
example : ((modularSummer 2 3 2).compileSymbolic (valid_modularSummer 2 3 2)).realize.matrix.val.mulVec
    (Pi.single (halfState 2 2 0) 1)=Pi.single (halfState 2 2 1) 1 := by
  rw [Reversible.Circuit.compileSymbolic_basis]
  exact congrArg (fun y : Register (total 2)=>Pi.single y (1:ℂ))
    (eval_modularSummer (by decide) (by decide) (by decide))

/-- Constants need not already be reduced; each weight is reduced during construction. -/
example : ((modularSummer 3 5 7).compileSymbolic (valid_modularSummer 3 5 7)).realize.matrix.val.mulVec
    (Pi.single (halfState 3 4 0) 1)=Pi.single (halfState 3 4 3) 1 := by
  rw [Reversible.Circuit.compileSymbolic_basis]
  exact congrArg (fun y : Register (total 3)=>Pi.single y (1:ℂ))
    (eval_modularSummer (by decide) (by decide) (by decide))

/-- Zero input and unit modulus have no special-case arithmetic assumption. -/
example : (modularSummer 2 3 2).eval (halfState 2 0 0)=halfState 2 0 0 := by
  exact eval_modularSummer (by decide) (by decide) (by decide)
example : (modularSummer 1 1 9).eval (halfState 1 1 0)=halfState 1 1 0 := by
  exact eval_modularSummer (by decide) (by decide) (by decide)

end SQIRTests.ShorModularSum
