/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
import SQIR.Examples.Grover.Padded

/-! # Physical padded Grover regressions with an actual Boolean CCX oracle -/

namespace SQIRTests.GroverPadded
open SQIR SQIR.Examples.Grover SQIR.Examples.Grover.Padded
set_option backward.isDefEq.respectTransparency false

def marked (x : Register 2) : Bool := x 0 && x 1

noncomputable def booleanAnd : UnitaryProgram (2+(0+1)) :=
  .CCX 0 1 2 (by decide) (by decide) (by decide)

private theorem pack_three (x : Register 2) (b : Bool) :
    pack (s:=0) x b = ![x 0, x 1, b] := by
  ext q
  fin_cases q <;> rfl

theorem booleanAnd_spec : Padded.BooleanOracle booleanAnd marked := by
  apply Padded.BooleanOracle.of_permutation _ _
    (Register.toffoli 0 1 2 (by decide) (by decide) (by decide))
  · exact UnitaryProgram.CCX_matrix _ _ _ _ _ _
  · intro x b
    rw [pack_three, pack_three]
    ext q
    fin_cases q <;> simp [Register.toffoli, marked]

/-- All iterations preserve the target/scratch state and realize the exact rotation. -/
example (i : Nat) : (Padded.circuit booleanAnd i).lower.matrix.val.mulVec
    (Pi.single (fun _ => false) 1) =
      Padded.lift 0 ((stepLinear 1 marked)^[i] (uniform 2)) :=
  Padded.native_correct booleanAnd_spec i

/-- The physical marked-data marginal follows the closed sine-squared law. -/
example (i : Nat) : Padded.markedProbability 0 marked
    ((Padded.circuit booleanAnd i).lower.matrix.val.mulVec (Pi.single (fun _ => false) 1)) =
      Real.sin ((((2*i+1 : Nat) : ℝ) * angle ((2:ℝ)^2) (goodCount marked)))^2 := by
  apply Padded.success_probability booleanAnd_spec
  · norm_num [goodCount, marked, Finset.sum_filter]; decide
  · norm_num [goodCount, marked, Finset.sum_filter]; decide

/-- Padding adds a real spectator coordinate, retained by the lifted state. -/
example (v : Register 2 → ℂ) :
    Padded.lift 1 v ((Register.splitAdd 2 2).symm
      (![true, true], ![false, true])) = 0 := by
  simp [Padded.lift, auxiliary, funext_iff]

end SQIRTests.GroverPadded
