/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ForPhyslib.QuantumInfo.Channels.MatrixMap

/-! # Discarding a preserved basis register agrees with selecting its prepared value -/

@[expose] public section

namespace MatrixMap

variable {S T : Type*} [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]

theorem prepareBasis_kron_id_apply (b : S) (ρ : Matrix (Unit × T) (Unit × T) ℂ)
    (s u : S) (i j : T) :
    ((prepareBasis b).kron (LinearMap.id : MatrixMap T T ℂ)) ρ (s, i) (u, j) =
      if s = b ∧ u = b then ρ ((), i) ((), j) else 0 := by
  rw [kron_def]
  simp [Matrix.single, ite_and]

theorem traceToUnit_kron_id_apply (ρ : Matrix (S × T) (S × T) ℂ) (i j : T) :
    ((traceToUnit : MatrixMap S Unit ℂ).kron (LinearMap.id : MatrixMap T T ℂ))
      ρ ((), i) ((), j) = ∑ s : S, ρ (s, i) (s, j) := by
  rw [kron_def]
  simp [Matrix.single, Matrix.trace, ite_and]

theorem id_kron_prepareBasis_apply (b : S) (ρ : Matrix (T × Unit) (T × Unit) ℂ)
    (s u : S) (i j : T) :
    (MatrixMap.kron (LinearMap.id : MatrixMap T T ℂ) (prepareBasis b)) ρ (i, s) (j, u) =
      if s = b ∧ u = b then ρ (i, ()) (j, ()) else 0 := by
  rw [kron_def]
  simp [Matrix.single, ite_and]

theorem id_kron_traceToUnit_apply (ρ : Matrix (T × S) (T × S) ℂ) (i j : T) :
    (MatrixMap.kron (LinearMap.id : MatrixMap T T ℂ) (traceToUnit : MatrixMap S Unit ℂ))
      ρ (i, ()) (j, ()) = ∑ s : S, ρ (i, s) (j, s) := by
  rw [kron_def]
  simp [Matrix.single, Matrix.trace, ite_and]

/-- Exact action of a reversible computation after preparing and clearing right-hand scratch. -/
theorem prepare_permute_cleanup_right (e : Equiv.Perm (T × S)) (b : S)
    (f : Equiv.Perm T) (he : ∀ t, e (t, b) = (f t, b)) :
    (MatrixMap.kron (LinearMap.id : MatrixMap T T ℂ) (traceToUnit : MatrixMap S Unit ℂ)).comp
      ((submatrix ℂ e.symm).comp (MatrixMap.kron (LinearMap.id : MatrixMap T T ℂ) (prepareBasis b))) =
      submatrix ℂ (fun p : T × Unit => (f.symm p.1, ())) ∧
    (MatrixMap.kron (LinearMap.id : MatrixMap T T ℂ) (submatrix ℂ (fun _ : Unit => b))).comp
      ((submatrix ℂ e.symm).comp (MatrixMap.kron (LinearMap.id : MatrixMap T T ℂ) (prepareBasis b))) =
      submatrix ℂ (fun p : T × Unit => (f.symm p.1, ())) := by
  have hi (t : T) : e.symm (t, b) = (f.symm t, b) := by
    apply e.injective
    simp only [Equiv.apply_symm_apply, he, Equiv.apply_symm_apply]
  constructor
  · ext ρ ⟨i, ⟨⟩⟩ ⟨j, ⟨⟩⟩
    simp only [LinearMap.comp_apply, id_kron_traceToUnit_apply, submatrix_apply,
      Matrix.submatrix_apply]
    rw [Finset.sum_eq_single b]
    · rw [hi, hi, id_kron_prepareBasis_apply]
      simp
    · intro s _ hsb
      have hne : (e.symm (i, s)).2 ≠ b := by
        intro h
        have hs := he (e.symm (i, s)).1
        rw [← h] at hs
        simp only [Prod.mk.eta, Equiv.apply_symm_apply] at hs
        exact hsb ((congrArg Prod.snd hs).trans h)
      change (MatrixMap.kron (LinearMap.id : MatrixMap T T ℂ) (prepareBasis b)) ρ
        ((e.symm (i, s)).1, (e.symm (i, s)).2)
        ((e.symm (j, s)).1, (e.symm (j, s)).2) = 0
      rw [id_kron_prepareBasis_apply]
      simp [hne]
    · simp
  · ext ρ ⟨i, ⟨⟩⟩ ⟨j, ⟨⟩⟩
    simp only [id_kron_submatrix, LinearMap.comp_apply, submatrix_apply,
      Matrix.submatrix_apply, Prod.map_apply, id_eq, hi]
    rw [id_kron_prepareBasis_apply]
    simp

/-- Preservation is required only on the prepared subspace, not on arbitrary scratch states. -/
theorem discard_eq_select_of_prepared_preserving (e : Equiv.Perm (S × T)) (b : S)
    (he : ∀ t, (e (b, t)).1 = b) :
    ((traceToUnit : MatrixMap S Unit ℂ).kron (LinearMap.id : MatrixMap T T ℂ)).comp
      ((submatrix ℂ e.symm).comp ((prepareBasis b).kron (LinearMap.id : MatrixMap T T ℂ))) =
    ((submatrix ℂ (fun _ : Unit => b)).kron (LinearMap.id : MatrixMap T T ℂ)).comp
      ((submatrix ℂ e.symm).comp ((prepareBasis b).kron (LinearMap.id : MatrixMap T T ℂ))) := by
  ext ρ ⟨⟨⟩, i⟩ ⟨⟨⟩, j⟩
  simp only [LinearMap.comp_apply, traceToUnit_kron_id_apply,
    submatrix_kron_id, submatrix_apply, Matrix.submatrix_apply, Prod.map_apply, id_eq]
  apply Finset.sum_eq_single b
  · intro s _ hsb
    have hne : (e.symm (s, i)).1 ≠ b := by
      intro h
      have hs := he (e.symm (s, i)).2
      rw [← h] at hs
      simp only [Prod.mk.eta, Equiv.apply_symm_apply] at hs
      exact hsb (hs.trans h)
    change ((prepareBasis b).kron (LinearMap.id : MatrixMap T T ℂ)) ρ
      ((e.symm (s, i)).1, (e.symm (s, i)).2)
      ((e.symm (s, j)).1, (e.symm (s, j)).2) = 0
    rw [prepareBasis_kron_id_apply]
    simp [hne]
  · simp

/-- A reversible basis operation that preserves a source register permits its exact cleanup. -/
theorem discard_eq_select_of_source_preserving (e : Equiv.Perm (S × T))
    (he : ∀ s t, (e (s, t)).1 = s) (b : S) :
    ((traceToUnit : MatrixMap S Unit ℂ).kron (LinearMap.id : MatrixMap T T ℂ)).comp
      ((submatrix ℂ e.symm).comp ((prepareBasis b).kron (LinearMap.id : MatrixMap T T ℂ))) =
    ((submatrix ℂ (fun _ : Unit => b)).kron (LinearMap.id : MatrixMap T T ℂ)).comp
      ((submatrix ℂ e.symm).comp ((prepareBasis b).kron (LinearMap.id : MatrixMap T T ℂ))) := by
  have hi (s : S) (t : T) : (e.symm (s, t)).1 = s := by
    have h := he (e.symm (s, t)).1 (e.symm (s, t)).2
    simpa only [Prod.mk.eta, Equiv.apply_symm_apply] using h.symm
  ext ρ ⟨⟨⟩, i⟩ ⟨⟨⟩, j⟩
  simp only [LinearMap.comp_apply, traceToUnit_kron_id_apply,
    submatrix_kron_id, submatrix_apply, Matrix.submatrix_apply, Prod.map_apply, id_eq]
  have hp (s u : S) :
      ((prepareBasis b).kron (LinearMap.id : MatrixMap T T ℂ)) ρ
        (e.symm (s, i)) (e.symm (u, j)) =
      if s = b ∧ u = b then
        ρ ((), (e.symm (s, i)).2) ((), (e.symm (u, j)).2) else 0 := by
    change ((prepareBasis b).kron (LinearMap.id : MatrixMap T T ℂ)) ρ
      ((e.symm (s, i)).1, (e.symm (s, i)).2)
      ((e.symm (u, j)).1, (e.symm (u, j)).2) = _
    rw [prepareBasis_kron_id_apply, hi, hi]
  simp_rw [hp]
  simp

end MatrixMap
