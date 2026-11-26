/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HeisenbergLogic.Stabilizer.Dimension
public meta import HeisenbergLogic.Stabilizer.Binary

/-! # Stabilizer dimension and its independence/commutation premises -/

@[expose] public section

namespace HeisenbergLogicTests.Dimension

open HeisenbergLogic HeisenbergLogic.Stabilizer

def bell : List (PhasedPauli 2) := [⟨0, ![.x, .x]⟩, ⟨0, ![.z, .z]⟩]

theorem bell_independent : Binary.checkIndependent bell.get = true := by decide +kernel

theorem bell_commuting : Binary.checkCommuting bell.get = true := by decide +kernel

/-- The two Bell constraints determine exactly a one-dimensional complex space. -/
theorem bell_dimension : Module.finrank ℂ (fixedSpace bell) = 1 := by
  apply finrank_fixedSpace_of_checks bell bell_independent bell_commuting
  · intro r hr
    simp only [bell, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> simp [RealPhase]
  · decide

def oneGenerator : List (PhasedPauli 2) := [⟨0, ![.x, .i]⟩]

/-- One independent constraint on two qubits leaves one logical qubit, dimension two. -/
theorem one_generator_dimension : Module.finrank ℂ (fixedSpace oneGenerator) = 2 := by
  apply finrank_fixedSpace_of_checks oneGenerator (by decide +kernel) (by decide +kernel)
  · intro r hr
    simp only [oneGenerator, List.mem_singleton] at hr
    subst r
    simp [RealPhase]
  · decide

/-- An empty generator family retains the entire three-qubit space. -/
theorem empty_dimension : Module.finrank ℂ (fixedSpace ([] : List (PhasedPauli 3))) = 8 := by
  apply finrank_fixedSpace_of_checks [] (by decide +kernel) (by decide +kernel)
  · simp
  · decide

/-- Negative identity is a scalar contradiction and fails binary independence. -/
theorem scalar_contradiction_rejected :
    Binary.checkIndependent ([⟨2, ![.i]⟩] : List (PhasedPauli 1)).get = false := by
  decide +kernel

/-- Independent words can still fail the indispensable commutation premise. -/
theorem noncommuting_independent :
    let rows : List (PhasedPauli 1) := [⟨0, ![.x]⟩, ⟨0, ![.z]⟩]
    Binary.checkIndependent rows.get = true ∧ Binary.checkCommuting rows.get = false := by
  decide +kernel

/-- Imaginary phases are not real-sign stabilizer generators. -/
theorem imaginary_phase_rejected : ¬ RealPhase (⟨1, ![.x]⟩ : PhasedPauli 1) := by
  norm_num [RealPhase]

/-- An independent imaginary-signed word has zero fixed space, so real phases are essential. -/
theorem imaginary_phase_dimension_zero :
    Module.finrank ℂ (fixedSpace ([⟨1, ![.z]⟩] : List (PhasedPauli 1))) = 0 := by
  have he : fixedSpace ([⟨1, ![.z]⟩] : List (PhasedPauli 1)) = ⊥ := by
    apply le_antisymm
    · intro ψ hψ
      change ψ = 0
      have hr := hψ (⟨1, ![.z]⟩ : PhasedPauli 1) (by simp)
      have hh := hr.mul hr
      have hm : (⟨1, ![.z]⟩ : PhasedPauli 1).matrix *
          (⟨1, ![.z]⟩ : PhasedPauli 1).matrix = -1 := by
        simp [PhasedPauli.matrix, smul_smul]
      rw [hm] at hh
      unfold Satisfies at hh
      simp only [Matrix.neg_mulVec, Matrix.one_mulVec] at hh
      funext x
      have hx := congrFun hh x
      change -(ψ x) = ψ x at hx
      have htwo : (2 : ℂ) * ψ x = 0 := by linear_combination -hx
      exact (mul_eq_zero.mp htwo).resolve_left (by norm_num)
    · exact bot_le
  rw [he, finrank_bot]

end HeisenbergLogicTests.Dimension
