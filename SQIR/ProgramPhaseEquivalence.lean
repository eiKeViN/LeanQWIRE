/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.UnitaryOps.ProjectorEquations

/-! # Explicit global phases and arbitrary-real unitary-program equations

Exact equality remains distinct from phase equivalence. Only the latter forgets a witnessed
unit-modulus scalar, and its channel bridge quantifies over arbitrary input matrices.
-/

@[expose] public section
namespace SQIR
set_option backward.isDefEq.respectTransparency false

/-- Arbitrary real-angle programs differ by an explicitly witnessed unit-modulus global scalar. -/
def UnitaryProgram.PhaseEquivalent {n} (p q : UnitaryProgram n) : Prop :=
  ∃ z : ℂ, z * star z = 1 ∧ p.matrix.val = z • q.matrix.val

private theorem unitPhase_mul {z w : ℂ} (hz : z * star z = 1) (hw : w * star w = 1) :
    (z * w) * star (z * w) = 1 := by
  calc
    _ = (z * star z) * (w * star w) := by simp only [star_mul]; ring
    _ = 1 := by rw [hz, hw, one_mul]

namespace UnitaryProgram.PhaseEquivalent
@[refl] theorem refl {n} (p : UnitaryProgram n) : p.PhaseEquivalent p :=
  ⟨1, by simp, by simp⟩

@[symm] theorem symm {n} {p q : UnitaryProgram n} (h : p.PhaseEquivalent q) :
    q.PhaseEquivalent p := by
  rcases h with ⟨z, hz, he⟩
  refine ⟨star z, ?_, ?_⟩
  · simpa only [star_star, mul_comm] using hz
  · rw [he, smul_smul]
    have hi : star z * z = 1 := by simpa only [mul_comm] using hz
    rw [hi, one_smul]

@[trans] theorem trans {n} {p q r : UnitaryProgram n} (h : p.PhaseEquivalent q)
    (k : q.PhaseEquivalent r) : p.PhaseEquivalent r := by
  rcases h with ⟨z, hz, he⟩
  rcases k with ⟨w, hw, hf⟩
  exact ⟨z*w, unitPhase_mul hz hw, by rw [he, hf, smul_smul]⟩

theorem of_matrix_eq {n} {p q : UnitaryProgram n} (h : p.matrix = q.matrix) :
    p.PhaseEquivalent q := by
  refine ⟨1, by simp, ?_⟩
  rw [h, one_smul]

/-- Sequential composition multiplies the two global phase witnesses. -/
theorem seq {n} {p p' q q' : UnitaryProgram n} (hp : p.PhaseEquivalent p')
    (hq : q.PhaseEquivalent q') : (p.seq q).PhaseEquivalent (p'.seq q') := by
  rcases hp with ⟨z, hz, he⟩
  rcases hq with ⟨w, hw, hf⟩
  refine ⟨w*z, unitPhase_mul hw hz, ?_⟩
  simp only [UnitaryProgram.matrix, Matrix.UnitaryGroup.mul_val, he, hf,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [mul_comm z w]

theorem context {n} {p q : UnitaryProgram n} (h : p.PhaseEquivalent q)
    (pre post : UnitaryProgram n) :
    ((pre.seq p).seq post).PhaseEquivalent ((pre.seq q).seq post) :=
  ((refl pre).seq h).seq (refl post)

/-- The explicit global scalar cancels in the complete density channel. -/
theorem channel_eq {n} {p q : UnitaryProgram n} (h : p.PhaseEquivalent q) :
    p.channel = q.channel := by
  rcases h with ⟨z, hz, he⟩
  unfold UnitaryProgram.channel
  rw [he]
  ext1 ρ
  change (z • q.matrix.val) * ρ * (z • q.matrix.val).conjTranspose =
    q.matrix.val * ρ * q.matrix.val.conjTranspose
  simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hi : star z * z = 1 := by simpa only [mul_comm] using hz
  rw [hi, one_smul]
end UnitaryProgram.PhaseEquivalent

theorem UnitaryProgram.phaseEquivalent_equivalence (n : Nat) :
    Equivalence (PhaseEquivalent (n := n)) :=
  ⟨PhaseEquivalent.refl, fun {_ _} h => h.symm, fun {_ _ _} h k => h.trans k⟩

noncomputable def UnitaryProgram.phaseScalar (θ : ℝ) : ℂ := Complex.exp ((θ : ℂ) * Complex.I)

theorem UnitaryProgram.phaseScalar_unit (θ : ℝ) : phaseScalar θ * star (phaseScalar θ) = 1 := by
  change phaseScalar θ * (starRingEnd ℂ) (phaseScalar θ) = 1
  unfold phaseScalar
  rw [← Complex.exp_conj, ← Complex.exp_add]
  simp

/-- The source Rz convention adds real angles exactly, without a scalar quotient. -/
theorem UnitaryProgram.Rz_add {n} (q : Fin n) (θ φ : ℝ) :
    (Rz q (θ+φ)).matrix = (Rz q θ).matrix * (Rz q φ).matrix := by
  simp only [Rz, U1, matrix, Qubit.U3_phase, Qubit.phase_add, qubitUnitary_mul,
    Matrix.unitaryAt_mul]

@[simp] theorem UnitaryProgram.Rz_zero {n} (q : Fin n) : (Rz q 0).matrix = 1 := by
  simp [Rz, U1, matrix]

@[simp] theorem UnitaryProgram.Rz_neg {n} (q : Fin n) (θ : ℝ) :
    (Rz q (-θ)).matrix = (Rz q θ).matrix⁻¹ := by
  apply eq_inv_iff_mul_eq_one.mpr
  rw [← Rz_add, neg_add_cancel, Rz_zero]

/-- Real X–Rz–X has an exact scalar phase which cannot be silently omitted. -/
theorem UnitaryProgram.x_Rz_x_matrix {n} (θ : ℝ) (q : Fin n) :
    ((X q).seq ((Rz q θ).seq (X q))).matrix.val =
      phaseScalar θ • (Rz q (-θ)).matrix.val := by
  have hsmall : (Qubit.X * Qubit.phase θ * Qubit.X).val =
      phaseScalar θ • (Qubit.phase (-θ)).val := by
    have h := congrArg Subtype.val (Qubit.X_phase_X θ)
    simpa only [Matrix.UnitaryGroup.mul_val, Qubit.globalPhase_val, Matrix.smul_mul,
      Matrix.one_mul, phaseScalar] using h
  have hb : (qubitUnitary (Qubit.X * Qubit.phase θ * Qubit.X)).val =
      phaseScalar θ • (qubitUnitary (Qubit.phase (-θ))).val := by
    ext i j
    simpa only [qubitUnitary, Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul] using
      congrArg (fun M => M (finTwoEquiv.symm i) (finTwoEquiv.symm j)) hsmall
  simp only [matrix, X, Rz, U1, Qubit.U3_X, Qubit.U3_phase,
    ← Matrix.unitaryAt_mul, ← qubitUnitary_mul]
  ext x y
  simp only [Matrix.unitaryAt_apply, hb, Matrix.smul_apply, smul_eq_mul]
  ring

theorem UnitaryProgram.x_Rz_x_phaseEquivalent {n} (θ : ℝ) (q : Fin n) :
    ((X q).seq ((Rz q θ).seq (X q))).PhaseEquivalent (Rz q (-θ)) :=
  ⟨phaseScalar θ, phaseScalar_unit θ, x_Rz_x_matrix θ q⟩

/-- Arbitrary real phases commute through CNOT's control coordinate. -/
theorem UnitaryProgram.phase_control_commute {n} (θ : ℝ) (c t : Fin n) (hct : c ≠ t) :
    Commute (Rz c θ).matrix (UnitaryProgram.cnot c t hct).matrix := by
  have hd : (qubitUnitary (Qubit.phase θ)).val = Matrix.diagonal (fun b : Bool =>
      if b then phaseScalar θ else 1) := by
    ext a b
    cases a <;> cases b <;> simp [qubitUnitary, Qubit.phase, phaseScalar, finTwoEquiv]
  simp only [Rz, U1, matrix, Qubit.U3_phase]
  exact Matrix.unitaryAt_diagonal_permutation_commute c _ _ hd
    (Register.cnot c t hct) (fun a => Register.cnot_other c t c hct hct a)

/-- H–CNOT–H is diagonal, so every real target phase commutes with it. -/
theorem UnitaryProgram.phase_hch_commute {n} (θ : ℝ) (c t : Fin n) (hct : c ≠ t) :
    Commute (Rz t θ).matrix (UnitaryProgram.CZ c t hct).matrix := by
  apply Subtype.ext
  change (Rz t θ).matrix.val * (CZ c t hct).matrix.val =
    (CZ c t hct).matrix.val * (Rz t θ).matrix.val
  rw [CoreEquivalences.phase_matrix_diagonal, CZ_matrix]
  exact (Matrix.commute_diagonal _ _).eq

/-- CNOT conjugation of a phase is diagonal on the complete register. -/
theorem UnitaryProgram.cnot_phase_cnot_diagonal {n} (φ : ℝ) (c t : Fin n) (hct : c ≠ t) :
    ((UnitaryProgram.cnot c t hct).matrix * (Rz t φ).matrix *
      (UnitaryProgram.cnot c t hct).matrix).val =
      Matrix.diagonal (fun x : Register n => if (Register.cnot c t hct).symm x t then
        phaseScalar φ else 1) := by
  change (UnitaryProgram.cnot c t hct).matrix.val * (Rz t φ).matrix.val *
    (UnitaryProgram.cnot c t hct).matrix.val = _
  rw [CoreEquivalences.phase_matrix_diagonal]
  have hi : (Register.cnot c t hct)⁻¹ = Register.cnot c t hct :=
    inv_eq_of_mul_eq_one_left (Register.cnot_self c t hct)
  simpa only [hi, phaseScalar, UnitaryProgram.matrix] using
    Matrix.unitaryPerm_conj_diagonal (Register.cnot c t hct)
      (fun x : Register n => if x t then phaseScalar φ else 1)

/-- Every real target phase commutes through CNOT–phase–CNOT. -/
theorem UnitaryProgram.phase_cpc_commute {n} (θ φ : ℝ) (c t : Fin n) (hct : c ≠ t) :
    Commute (Rz t θ).matrix
      ((UnitaryProgram.cnot c t hct).matrix * (Rz t φ).matrix *
        (UnitaryProgram.cnot c t hct).matrix) := by
  apply Subtype.ext
  change (Rz t θ).matrix.val * _ = _ * (Rz t θ).matrix.val
  rw [CoreEquivalences.phase_matrix_diagonal, cnot_phase_cnot_diagonal]
  exact (Matrix.commute_diagonal _ _).eq

end SQIR
