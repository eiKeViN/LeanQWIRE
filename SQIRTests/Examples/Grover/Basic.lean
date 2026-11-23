/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SQIR.Examples.Grover.Search

/-! # Physical Grover reflection and exact single-query search regressions -/
@[expose] public section
namespace SQIRTests.Grover
open SQIR SQIR.Examples.Grover
set_option backward.isDefEq.respectTransparency false

def marked (x : Register 2) : Bool := x 0 && x 1

/-- A native controlled-Z tree discharges the actual oracle promise. -/
theorem marked_oracle : PhaseOracle (phaseAll 1) marked := by
  intro x
  funext y
  simp only [Matrix.mulVec_single_one, Matrix.col, Matrix.transpose_apply, phaseAll_matrix]
  by_cases he : y = x
  · subst y
    simp [marked, Fin.forall_fin_two]
  · simp [he]

theorem marked_count : goodCount marked = 1 := by
  change ((Finset.univ.filter (fun x : Register 2 => marked x)).card : ℝ) = 1
  norm_cast

/-- One satisfying assignment out of four has the canonical Grover angle π/6. -/
theorem marked_angle : angle ((2 : ℝ)^2) (goodCount marked) = Real.pi/6 := by
  rw [marked_count]
  have hs : Real.sqrt (4 : ℝ) = 2 := by
    convert Real.sqrt_sq (show (0 : ℝ) ≤ 2 by norm_num) using 1; norm_num
  have ha := Real.arcsin_sin (show -(Real.pi/2) ≤ Real.pi/6 by linarith [Real.pi_pos])
    (show Real.pi/6 ≤ Real.pi/2 by linarith [Real.pi_pos])
  rw [Real.sin_pi_div_six] at ha
  simpa [angle, Real.sqrt_div, hs] using ha

private theorem good_marked : goodState marked = Pi.single (fun _ => true) 1 := by
  funext x
  simp only [goodState, marked_count, Real.sqrt_one, inv_one, Complex.ofReal_one]
  have h : marked x = true ↔ x = fun _ => true := by
    simp [marked, funext_iff, Fin.forall_fin_two]
  simp [h, Pi.single_apply]

/-- The exact native result retains the minus sign induced by the source diffusion convention. -/
theorem one_query_exact :
    (circuit (phaseAll 1) 1).matrix.val.mulVec (Pi.single (fun _ => false) 1) =
      -Pi.single (fun _ => true) 1 := by
  rw [circuit_correct marked_oracle (by rw [marked_count]; norm_num)
    (by rw [marked_count]; norm_num)]
  rw [marked_angle]
  norm_num [rotationState, good_marked, show (3 : ℝ)*(Real.pi/6) = Real.pi/2 by ring]

/-- The same exact search theorem holds after generating the U3/CNOT instruction list. -/
theorem one_query_native :
    (circuit (phaseAll 1) 1).lower.matrix.val.mulVec (Pi.single (fun _ => false) 1) =
      -Pi.single (fun _ => true) 1 := by
  rw [UnitaryProgram.lower_correct, one_query_exact]

/-- The physical source reflection has a negative uniform eigenvector. -/
theorem reflection_uniform_entry (x : Register 2) :
    (diffusion 1).matrix.val.mulVec (uniform 2) x = -(1/2 : ℂ) := by
  rw [diffusion_action]
  simp_rw [uniform_const]
  have hs : Real.sqrt (4 : ℝ) = 2 := by
    convert Real.sqrt_sq (show (0 : ℝ) ≤ 2 by norm_num) using 1; norm_num
  norm_num [Finset.sum_const, Fintype.card_fun, hs]

end SQIRTests.Grover
