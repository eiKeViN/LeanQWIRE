/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import SQIR.Examples.Deutsch

/-! # Deutsch regressions: literal oracles, global signs, and a rejected oracle promise -/

namespace SQIRTests.Deutsch
open SQIR SQIR.Examples.Deutsch

example : oracle (fun _ => false) = [] := rfl
example : oracle (fun _ => true) = [.x 1] := rfl
example : oracle id = [.cx 0 1 (by decide)] := rfl
example : oracle not = [.cx 0 1 (by decide), .x 1] := rfl

/-- The constant-one oracle contributes a negative global sign, retained by exact amplitudes. -/
example : (circuit (oracle (fun _ => true))).matrix.val.mulVec input
    (fun _ => false) = -root := by
  rw [correct _ _ (oracle_correct _)]
  simp [output]

/-- The negation oracle is balanced and its accepted answer has the opposite sign. -/
example : (circuit (oracle not)).matrix.val.mulVec input
    (fun q => q == 0) = -root := by
  rw [correct _ _ (oracle_correct _)]
  simp [output]

/-- A balanced oracle has zero amplitude on the constant-function answer. -/
example : (NativeCircuit.matrix (circuit (oracle id)).toProgram.lower).val.mulVec input
    (fun _ => false) = 0 := by
  rw [native_correct _ _ (oracle_correct _)]
  simp [output]

/-- Supplying skip for a balanced function violates the semantic promise. -/
example : ¬ OracleContract [] id := by
  intro h
  have h' := h (fun a => if a 1 then (1 : ℂ) else 0) (fun _ => true)
  norm_num [Circuit.matrix, Function.update] at h'

end SQIRTests.Deutsch
