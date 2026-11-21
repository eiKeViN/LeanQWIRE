/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuantumInfo.Channels.Unbundled

/-! # Preparation and basis effects for matrix maps

Upstream destination: `QuantumInfo/Channels/MatrixMap.lean` (or a child module).
These operations act on unnormalized matrices; no branch is renormalized.
-/

@[expose] public section

namespace MatrixMap

variable {A : Type*} [Fintype A] [DecidableEq A]

omit [DecidableEq A] in
/-- Conjugation respects sequential matrix multiplication. -/
theorem conj_comp {B C : Type*} [Fintype B] [Fintype C]
    (M : Matrix B A ℂ) (N : Matrix C B ℂ) :
    (conj N).comp (conj M) = conj (N * M) := by
  ext ρ i j
  simp [conj, Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- Prepare a basis projector, scaled by the input scalar. -/
noncomputable def prepareBasis (b : A) : MatrixMap Unit A ℂ where
  toFun ρ := ρ () () • Matrix.single b b 1
  map_add' ρ σ := by simp [add_smul]
  map_smul' z ρ := by simp

/-- Discard a system by taking its trace into the one-dimensional system. -/
noncomputable def traceToUnit : MatrixMap A Unit ℂ where
  toFun ρ := fun _ _ => Matrix.trace ρ
  map_add' ρ σ := by
    ext i j
    change (ρ + σ).trace = ρ.trace + σ.trace
    exact Matrix.trace_add ρ σ
  map_smul' z ρ := by
    ext i j
    change (z • ρ).trace = z • ρ.trace
    exact Matrix.trace_smul z ρ

/-- Measurement with its classical outcome retained as a diagonal matrix. -/
noncomputable def measureBasis : MatrixMap A A ℂ :=
  ∑ b : A, (prepareBasis b).comp (submatrix ℂ (fun _ : Unit => b))

omit [Fintype A] in
@[simp]
theorem prepareBasis_apply (b : A) (ρ : Matrix Unit Unit ℂ) (i j : A) :
    prepareBasis b ρ i j = if i = b ∧ j = b then ρ () () else 0 := by
  simp [prepareBasis, Matrix.single, eq_comm]

omit [DecidableEq A] in
@[simp]
theorem traceToUnit_apply (ρ : Matrix A A ℂ) (i j : Unit) :
    traceToUnit ρ i j = Matrix.trace ρ := rfl

omit [Fintype A] in
@[simp]
theorem select_prepareBasis (b c : A) :
    (submatrix ℂ (fun _ : Unit => b)).comp (prepareBasis c) =
      if b = c then LinearMap.id else 0 := by
  ext ρ i j
  cases i
  cases j
  by_cases h : b = c <;> simp [submatrix, h]

@[simp]
theorem traceToUnit_prepareBasis (b : A) :
    traceToUnit.comp (prepareBasis b) = LinearMap.id := by
  ext ρ i j
  cases i
  cases j
  change (∑ a : A, prepareBasis b ρ a a) = ρ () ()
  simp only [prepareBasis_apply, and_self, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

omit [DecidableEq A] in
/-- Discarding sums all measurement outcomes, rather than selecting one. -/
theorem traceToUnit_eq_sum_select :
    (traceToUnit : MatrixMap A Unit ℂ) =
      ∑ b : A, submatrix ℂ (fun _ : Unit => b) := by
  ext ρ i j
  change (∑ a : A, ρ a a) = (∑ b : A, submatrix ℂ (fun _ : Unit => b)) ρ i j
  simp [submatrix]

/-- Basis measurement deletes precisely the off-diagonal entries. -/
@[simp]
theorem measureBasis_apply (ρ : Matrix A A ℂ) (i j : A) :
    measureBasis ρ i j = if i = j then ρ i i else 0 := by
  by_cases h : i = j
  · subst j
    simp [measureBasis, submatrix]
  · simp [measureBasis, submatrix, h, show ∀ b, ¬ (i = b ∧ j = b) from
      fun _ hb => h (hb.1.trans hb.2.symm)]

/-- Repeating an unread projective measurement changes nothing. -/
theorem measureBasis_comp_self :
    (measureBasis : MatrixMap A A ℂ).comp measureBasis = measureBasis := by
  ext ρ i j
  simp only [LinearMap.comp_apply, measureBasis_apply]
  split_ifs <;> rfl

/-- Measurement followed by discarding equals direct discarding. -/
theorem traceToUnit_comp_measureBasis :
    (traceToUnit : MatrixMap A Unit ℂ).comp measureBasis = traceToUnit := by
  ext ρ i j
  simp [Matrix.trace]

end MatrixMap
