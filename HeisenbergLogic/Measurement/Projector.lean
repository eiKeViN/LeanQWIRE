/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HeisenbergLogic.Stabilizer.Row
public import HeisenbergLogic.Logic
public import SQIR.UnitaryOps.Projectors

/-! # Measurement projectors and phase-aware Pauli constraints

The source logic records `true` for the +Z outcome and `false` for the -Z outcome.
SQIR labels the computational-basis bit instead, so this interface uses the projector
at the complemented Boolean. Vectors remain unnormalized, including impossible branches.
Rows with I/Z at the selected wire commute with its projector and keep their fixed-space
assertion after projection. No commutation premise between the other rows is needed.
-/

@[expose] public section

namespace HeisenbergLogic.Measurement

open HeisenbergLogic.Stabilizer

variable {n : Nat}

/-- The signed local Z row supplied by a source-Boolean measurement result. -/
def resultRow (q : Fin n) (outcome : Bool) : PhasedPauli n :=
  ⟨if outcome then 0 else 2, PauliString.single q .z⟩

/-- Select the actual SQIR amplitude branch; source `true` is computational bit zero. -/
def project (q : Fin n) (outcome : Bool) (ψ : SQIR.Register n → ℂ) :
    SQIR.Register n → ℂ :=
  (SQIR.Measurement.projector q (!outcome)).mulVec ψ

/-- Measurement outcome rows retain their exact sign rather than a phase quotient. -/
theorem resultRow_matrix (q : Fin n) (outcome : Bool) :
    (resultRow q outcome).matrix =
      if outcome then (Pauli.at q .z).val else -(Pauli.at q .z).val := by
  cases outcome <;> simp [resultRow, PhasedPauli.matrix, pow_succ]

/-- The projector is the exact spectral projector of its signed local Pauli assertion. -/
theorem projector_eq_resultRow (q : Fin n) (outcome : Bool) :
    SQIR.Measurement.projector q (!outcome) =
      (1 / 2 : ℂ) • (1 + (resultRow q outcome).matrix) := by
  rw [resultRow_matrix, Pauli.at_z_val]
  ext x y
  cases outcome <;> by_cases hxy : x = y
  · subst y
    cases hx : x q <;> norm_num [SQIR.Measurement.projector, hx]
  · simp [SQIR.Measurement.projector, hxy]
  · subst y
    cases hx : x q <;> norm_num [SQIR.Measurement.projector, hx]
  · simp [SQIR.Measurement.projector, hxy]

/-- Every selected amplitude vector satisfies the exact signed local-Z result. -/
theorem resultRow_satisfies (q : Fin n) (outcome : Bool)
    (ψ : SQIR.Register n → ℂ) :
    Satisfies (resultRow q outcome).matrix (project q outcome ψ) := by
  unfold Satisfies
  rw [resultRow_matrix, Pauli.at_z_val]
  cases outcome <;> funext x
  · simp only [Bool.false_eq_true, ↓reduceIte, Matrix.neg_mulVec, Matrix.mulVec_diagonal,
      Pi.neg_apply, project, SQIR.Measurement.projector_mulVec]
    cases x q <;> simp
  · simp only [↓reduceIte, Matrix.mulVec_diagonal, project,
      SQIR.Measurement.projector_mulVec]
    cases x q <;> simp

/-- A word with identity or Z at the measured wire commutes with the local Z operator. -/
theorem word_commute_z (word : PauliString n) (q : Fin n)
    (h : word q = .i ∨ word q = .z) :
    Commute word.matrix (Pauli.at q .z).val := by
  have hu : Commute (PauliString.unitary word) (Pauli.at q .z) := by
    apply Commute.list_prod_left
    intro U hU
    rcases List.mem_ofFn.mp hU with ⟨j, rfl⟩
    by_cases hj : j = q
    · subst j
      rcases h with hi | hz
      · simp [hi]
      · rw [hz]
        exact Commute.refl _
    · exact Pauli.at_commute hj _ _
  exact congrArg (fun U : Matrix.unitaryGroup (SQIR.Register n) ℂ => U.val) hu.eq

/-- A phase-aware row with no X component commutes with the selected computational projector. -/
theorem row_commute_projector (row : PhasedPauli n) (q : Fin n) (outcome : Bool)
    (h : row.isXY q = false) :
    Commute row.matrix (SQIR.Measurement.projector q (!outcome)) := by
  have hw : row.word q = .i ∨ row.word q = .z := by
    cases he : row.word q <;> simp_all [PhasedPauli.isXY, PhasedPauli.hasX]
  have hz : Commute row.matrix (Pauli.at q .z).val := by
    change (Complex.I ^ row.phase.val • row.word.matrix) * (Pauli.at q .z).val =
      (Pauli.at q .z).val * (Complex.I ^ row.phase.val • row.word.matrix)
    simp only [smul_mul_assoc, mul_smul_comm, (word_commute_z row.word q hw).eq]
  have hr : Commute row.matrix (resultRow q outcome).matrix := by
    rw [resultRow_matrix]
    cases outcome
    · change row.matrix * (-(Pauli.at q .z).val) =
        (-(Pauli.at q .z).val) * row.matrix
      simp only [mul_neg, neg_mul, hz.eq]
    · exact hz
  change row.matrix * SQIR.Measurement.projector q (!outcome) =
    SQIR.Measurement.projector q (!outcome) * row.matrix
  rw [projector_eq_resultRow]
  simp only [mul_smul_comm, smul_mul_assoc, mul_add, add_mul, mul_one, one_mul, hr.eq]

/-- A commuting row constraint survives either unnormalized measurement branch. -/
theorem satisfies_project (row : PhasedPauli n) (q : Fin n) (outcome : Bool)
    (ψ : SQIR.Register n → ℂ) (h : row.isXY q = false)
    (hψ : Satisfies row.matrix ψ) : Satisfies row.matrix (project q outcome ψ) := by
  unfold Satisfies project at *
  rw [Matrix.mulVec_mulVec, (row_commute_projector row q outcome h).eq,
    ← Matrix.mulVec_mulVec, hψ]

/-- The actual X circuit exchanges the two signed measurement-result assertions. -/
theorem resultRow_x_intertwines (q : Fin n) (outcome : Bool) :
    Intertwines [SQIR.Gate.x q] (resultRow q outcome).matrix
      (resultRow q (!outcome)).matrix := by
  rw [intertwines_singleton]
  change (Pauli.at q .x).val * (resultRow q outcome).matrix =
    (resultRow q (!outcome)).matrix * (Pauli.at q .x).val
  cases outcome <;> simp [resultRow_matrix, mul_neg, neg_mul, Pauli.at_z_mul_x_val]

/-- Conditional X on the -Z branch supplies the +Z assertion used by zero-reset clients. -/
theorem reset_zero_satisfies (q : Fin n) (ψ : SQIR.Register n → ℂ) :
    Satisfies (resultRow q true).matrix
      ((SQIR.Circuit.matrix [SQIR.Gate.x q]).val.mulVec (project q false ψ)) := by
  have h := (resultRow_x_intertwines q false).sound
  exact h _ (resultRow_satisfies q false ψ)

@[simp] theorem project_zero (q : Fin n) (outcome : Bool) :
    project q outcome (0 : SQIR.Register n → ℂ) = 0 := by simp [project]

/-- Repeating the same selected outcome keeps the already selected amplitude vector. -/
@[simp] theorem project_project (q : Fin n) (outcome : Bool)
    (ψ : SQIR.Register n → ℂ) :
    project q outcome (project q outcome ψ) = project q outcome ψ := by
  simp only [project, Matrix.mulVec_mulVec, SQIR.Measurement.projector_idempotent]

/-- The other result after one selected result is the exact zero branch. -/
theorem project_opposite (q : Fin n) (outcome : Bool)
    (ψ : SQIR.Register n → ℂ) : project q (!outcome) (project q outcome ψ) = 0 := by
  simp only [project, Bool.not_not, Matrix.mulVec_mulVec]
  rw [SQIR.Measurement.projector_orthogonal q outcome (!outcome)
    (by cases outcome <;> decide), Matrix.zero_mulVec]

end HeisenbergLogic.Measurement
