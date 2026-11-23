/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.DensitySem.Measurement
public import Tests.SQIR.UnitarySem.Basic

/-! # Measurement and reset regressions with correlated register inputs -/

@[expose] public section

namespace SQIRTests.Measurement

open SQIR SQIR.Measurement
open scoped ComplexOrder

/-- A branch preserves coherences between different spectator assignments. -/
theorem retained_spectator_coherence :
    branch (1 : Fin 3) true
      (Matrix.single (bits false true false) (bits true true true) Complex.I)
      (bits false true false) (bits true true true) = Complex.I := by
  simp [bits]

/-- Only coherences crossing the selected coordinate are removed by unread measurement. -/
theorem rejected_cross_outcome_coherence :
    measure (1 : Fin 3)
      (Matrix.single (bits false false false) (bits false true false) Complex.I)
      (bits false false false) (bits false true false) = 0 := by
  simp [bits]

/-- The impossible pure-state branch is exactly zero, rather than a normalized replacement. -/
theorem impossible_basis_branch :
    (projector (1 : Fin 3) false).mulVec (Pi.single (bits false true false) (1 : ℂ)) = 0 := by
  rw [projector_basis]
  simp [bits]

theorem possible_basis_branch :
    (projector (1 : Fin 3) true).mulVec (Pi.single (bits false true false) (1 : ℂ)) =
      Pi.single (bits false true false) 1 := by
  rw [projector_basis]
  simp [bits]

private theorem branch_single {n : Nat} (q : Fin n) (outcome : Bool)
    (i j : Register n) (z : ℂ) :
    branch q outcome (Matrix.single i j z) =
      if i q = outcome ∧ j q = outcome then Matrix.single i j z else 0 := by
  by_cases ho : i q = outcome ∧ j q = outcome
  all_goals simp only [ho, ↓reduceIte]
  all_goals ext a b
  all_goals simp only [branch_apply, Matrix.single_apply, Matrix.zero_apply]
  all_goals by_cases hi : i = a <;> by_cases hj : j = b <;> simp_all

def zero : Register 2 := fun _ => false
def one : Register 2 := fun _ => true

/-- The usual Bell density matrix, including its two coherent off-diagonal entries. -/
noncomputable def bellDensity : Matrix (Register 2) (Register 2) ℂ :=
  (1 / 2 : ℂ) • (Matrix.single zero zero 1 + Matrix.single zero one 1 +
    Matrix.single one zero 1 + Matrix.single one one 1)

private theorem zero_ne_one : zero ≠ one := by
  intro h
  have he := congrFun h (0 : Fin 2)
  cases he

theorem bell_trace : bellDensity.trace = 1 := by
  simp only [bellDensity, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_single_eq_same,
    Matrix.trace_single_eq_of_ne zero one (1 : ℂ) zero_ne_one,
    Matrix.trace_single_eq_of_ne one zero (1 : ℂ) zero_ne_one.symm]
  norm_num

private def bellVector : Register 2 → ℂ := Pi.single zero 1 + Pi.single one 1

private theorem bell_outer :
    bellDensity = (1/2 : ℂ) • Matrix.vecMulVec bellVector (star bellVector) := by
  have hs (x : Register 2) : star (Pi.single x (1 : ℂ) : Register 2 → ℂ) =
      (Pi.single x 1 : Register 2 → ℂ) := by
    funext y
    simp [Pi.single_apply]
  simp only [bellDensity, bellVector, star_add, hs, Matrix.add_vecMulVec,
    Matrix.vecMulVec_add, ← Matrix.single_eq_single_vecMulVec_single, add_assoc]
  congr 1
  abel

/-- The correlated test matrix is positive, rather than merely an arbitrary linear input. -/
theorem bell_posSemidef : bellDensity.PosSemidef := by
  rw [bell_outer]
  exact (Matrix.posSemidef_vecMulVec_self_star bellVector).smul
    (by rw [Complex.nonneg_iff]; norm_num : (0 : ℂ) ≤ 1/2)

/-- Each unnormalized Bell branch has weight one half. -/
theorem bell_branch_weights :
    (branch (0 : Fin 2) false bellDensity).trace = (1/2 : ℂ) ∧
      (branch (0 : Fin 2) true bellDensity).trace = (1/2 : ℂ) := by
  simp [bellDensity, map_add, branch_single, zero, one]

/-- Observing one Bell qubit removes the inter-outcome coherence, without changing the weights. -/
theorem bell_unread_measurement :
    measure (0 : Fin 2) bellDensity =
      (1/2 : ℂ) • (Matrix.single zero zero 1 + Matrix.single one one 1) := by
  simp [SQIR.Measurement.measure, bellDensity, map_add, branch_single, zero, one, smul_add]

/-- Resetting a correlated qubit transports the whole unnormalized spectator block. -/
theorem reset_retains_spectator_coherence :
    reset (1 : Fin 3) false
      (Matrix.single (bits false true false) (bits true true true) Complex.I)
      (bits false false false) (bits true false true) = Complex.I := by
  have hleft : Function.update (bits false false false) (1 : Fin 3) true =
      bits false true false := by funext q; fin_cases q <;> simp [bits]
  have hright : Function.update (bits true false true) (1 : Fin 3) true =
      bits true true true := by funext q; fin_cases q <;> simp [bits]
  have hleft0 : bits false true false ≠
      Function.update (bits false false false) (1 : Fin 3) false := by
    intro h
    have he := congrFun h (1 : Fin 3)
    simp [bits] at he
  simp [reset_apply, hleft0, hleft, hright, bits]

/-- The chosen reset coordinate has no remaining amplitude weight in the wrong outcome. -/
theorem reset_wrong_outcome_zero (ρ : Matrix (Register 3) (Register 3) ℂ) :
    reset (1 : Fin 3) true ρ (bits false false false) (bits true false true) = 0 := by
  simp [bits]

end SQIRTests.Measurement
