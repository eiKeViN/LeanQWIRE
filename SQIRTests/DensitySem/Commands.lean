/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.DensitySem.Program

/-! # Control-flow regressions: finite fuel and sequential repetition -/

@[expose] public section
namespace SQIRTests.Program
open SQIR

/-- The zero-fuel loop leaves a crossing coherence untouched. -/
theorem zero_fuel_preserves_coherence :
    (Program.boundedWhile 0 (0 : Fin 1) .skip).denote
      (Matrix.single (fun _ => true) (fun _ => false) Complex.I)
      (fun _ => true) (fun _ => false) = Complex.I := by
  simp

/-- One loop test destroys the crossing coherence even when its body does nothing. -/
theorem positive_fuel_tests_condition :
    (Program.boundedWhile 1 (0 : Fin 1) .skip).denote
      (Matrix.single (fun _ => true) (fun _ => false) Complex.I)
      (fun _ => true) (fun _ => false) = 0 := by
  rw [Program.denote_boundedWhile_skip 0]
  simp

/-- The actual one-iteration program with an X body resets a weighted true input to zero. -/
theorem bounded_X_loop_resets :
    (Program.boundedWhile 1 (0 : Fin 1) (Program.X 0)).denote
      (Matrix.single (fun _ => true) (fun _ => true) (3 : ℂ))
      (fun _ => false) (fun _ => false) = 3 := by
  rw [Program.denote_boundedWhile_one_X, Program.denote_reset0_apply]
  have hu : Function.update (fun _ : Fin 1 => false) 0 true = (fun _ => true) := by
    funext q; fin_cases q; rfl
  have hne : (fun _ : Fin 1 => true) ≠ (fun _ : Fin 1 => false) := by
    intro he
    cases congrFun he (0 : Fin 1)
  simp [hu, Matrix.single, hne]

/-- Two sequential repetitions of X restore every input matrix, including all coherences. -/
theorem repeat_X_twice {n} (q : Fin n) :
    (Program.repeat 2 (Program.X q)).denote = LinearMap.id := by
  rw [Program.denote_repeat, pow_two]
  change (Program.X q).denote.comp (Program.X q).denote = LinearMap.id
  rw [Program.denote_X, MatrixMap.conj_comp]
  have hx : (Matrix.unitaryAt q (qubitUnitary Qubit.X)).val *
      (Matrix.unitaryAt q (qubitUnitary Qubit.X)).val = 1 := by
    exact congrArg Subtype.val (Gate.matrix_mul_self (Gate.x q) rfl)
  rw [hx]
  exact MatrixMap.congruence_one_eq_id

/-- The general command language has an ordinary identity channel even on the empty register. -/
example (ρ : Matrix (Register 0) (Register 0) ℂ) :
    (Program.skip : Program 0).denote ρ = ρ := rfl

end SQIRTests.Program
