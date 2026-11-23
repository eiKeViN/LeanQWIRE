/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import SQIR.Examples.QPE.Reversal

/-! # Actual Fourier cascade, normalization, bit significance and inverse regressions -/

namespace SQIRTests.QFT
open SQIR SQIR.Examples.QFT

/-- Two actual Hadamards and the five-instruction controlled phase. -/
example : (circuit 2).lower.length = 7 := by rfl

/-- Three Hadamards and three controlled-phase decompositions. -/
example : (circuit 3).lower.length = 18 := by rfl

example : value (![true,false,false] : Register 3) = 4 := by decide
example : reverseValue (![true,false,false] : Register 3) = 1 := by decide
example : reverseBits (![true,false,false] : Register 3) = ![false,false,true] := by decide

/-- The all-zero column is genuinely normalized uniform amplitude. -/
example (y : Register 3) : (fourier 3).lower.matrix.val y (fun _ => false) = root^3 := by
  rw [native_fourier_entry]
  simp [value]

/-- The midpoint output acquires precisely the required minus sign. -/
example : (fourier 2).matrix.val (![true,false] : Register 2)
    (![false,true] : Register 2) = -(root^2) := by
  rw [fourier_entry]
  norm_num [value, turn_half]

/-- Arbitrary complex amplitudes, including imaginary coherences, pass through inverse QFT. -/
example (v : Register 4 → ℂ) :
    (inverse 4).lower.matrix.val.mulVec ((fourier 4).lower.matrix.val.mulVec v) = v := by
  simp only [UnitaryProgram.lower_correct]
  exact inverse_correct 4 v

/-- The intrinsic empty register is covered. -/
example (x y : Register 0) : (fourier 0).matrix.val y x = 1 := by
  rw [fourier_entry]
  simp [value]

/-- Reversal operands are determined by finite computation, rather than Classical.choose. -/
private def operands {n : Nat} : NativeGate n → List Nat
  | .single q _ _ _ => [q.val]
  | .cnot c t _ => [c.val,t.val]

example : (List.map operands (reversal 3).lower) = [[0,2],[2,0],[0,2]] := by decide
example : (List.map operands (reversal 4).lower) =
    [[1,2],[2,1],[1,2],[0,3],[3,0],[0,3]] := by decide

end SQIRTests.QFT
