/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import SQIR.Examples.ThreeQubitCode.Basic

/-! # Source circuit, syndrome and correction-boundary regressions -/

namespace SQIRTests.ThreeQubitCode
open SQIR SQIR.Examples.ThreeQubitCode

/-- The exact native recovery word includes two 17-gate zero-controls and one 15-gate CCX. -/
example : BitFlip.recover.length = 54 := by decide
example : (BitFlip.circuit .none).length = 58 := by decide
example : (BitFlip.circuit .q0).length = 59 := by decide
example : (BitFlip.encode.map Gate.erase) = [.cx 0 1, .cx 0 2] := by decide
example : (BitFlip.recover.map Gate.erase).take 5 =
    [.cx 0 4, .cx 1 4, .cx 1 3, .cx 2 3, .cx 3 4] := by decide

/-- All four source syndromes distinguish the supported error classes. -/
example : syndrome .none = (false, false) := rfl
example : syndrome .q0 = (false, true) := rfl
example : syndrome .q1 = (true, false) := rfl
example : syndrome .q2 = (true, true) := rfl

/-- An imaginary relative amplitude is retained exactly after an error on the middle qubit. -/
example : (BitFlip.circuit .q1).matrix.val.mulVec
    (ket (inputBasis false) + Complex.I • ket (inputBasis true)) =
      ket (outputBasis .q1 false) + Complex.I • ket (outputBasis .q1 true) := by
  simpa using BitFlip.correct .q1 1 Complex.I

/-- Two data flips exceed the promised error model: they produce a logical flip. -/
theorem double_flip_logical_error (b : Bool) :
    (BitFlip.encode ++ [Gate.x (0 : Fin 5), Gate.x 1] ++ BitFlip.recover ++ BitFlip.decode).matrix.val.mulVec
      (ket (inputBasis b)) = ket (outputBasis .q2 (!b)) := by
  simp only [Circuit.matrix_append, BitFlip.decode, BitFlip.encode_matrix,
    BitFlip.recover_matrix, Circuit.matrix_cons, Circuit.matrix_nil, one_mul,
    show (Gate.x (0 : Fin 5)).matrix = Matrix.unitaryPerm (Measurement.flipPerm 0) from
      Measurement.flip_matrix 0,
    show (Gate.x (1 : Fin 5)).matrix = Matrix.unitaryPerm (Measurement.flipPerm 1) from
      Measurement.flip_matrix 1, ← Matrix.unitaryPerm_mul]
  rw [permutation_ket]
  congr 1
  cases b <;> decide

end SQIRTests.ThreeQubitCode
