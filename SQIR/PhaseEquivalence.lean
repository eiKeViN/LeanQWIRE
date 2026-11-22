/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.Semantics
public import ForPhyslib.QuantumInfo.States.Pure.Rotations

/-! # Circuit equivalence up to an explicit global phase

Exact matrix equality remains the default circuit contract. This separate relation records
the unit-modulus scalar relating two amplitude operators and proves that it disappears under
density-matrix conjugation. It is not an equality of the amplitude operators themselves.
-/

@[expose] public section

namespace SQIR

private theorem unitPhase_mul {z w : ℂ} (hz : z * star z = 1) (hw : w * star w = 1) :
    (z * w) * star (z * w) = 1 := by
  calc
    _ = (z * star z) * (w * star w) := by simp only [star_mul]; ring
    _ = 1 := by rw [hz, hw, one_mul]

/-- Amplitude operators differ by one explicitly witnessed unit-modulus complex scalar. -/
def Circuit.PhaseEquivalent {n : Nat} (c d : Circuit n) : Prop :=
  ∃ z : ℂ, z * star z = 1 ∧ c.matrix.val = z • d.matrix.val

namespace Circuit.PhaseEquivalent

@[refl] theorem refl {n : Nat} (c : Circuit n) : c.PhaseEquivalent c :=
  ⟨1, by simp, by simp⟩

@[symm] theorem symm {n : Nat} {c d : Circuit n} (h : c.PhaseEquivalent d) :
    d.PhaseEquivalent c := by
  rcases h with ⟨z, hz, he⟩
  refine ⟨star z, ?_, ?_⟩
  · simpa only [star_star, mul_comm] using hz
  · rw [he, smul_smul]
    have hstar : star z * z = 1 := by simpa only [mul_comm] using hz
    rw [hstar, one_smul]

@[trans] theorem trans {n : Nat} {c d e : Circuit n}
    (h : c.PhaseEquivalent d) (k : d.PhaseEquivalent e) : c.PhaseEquivalent e := by
  rcases h with ⟨z, hz, he⟩
  rcases k with ⟨w, hw, hf⟩
  exact ⟨z * w, unitPhase_mul hz hw, by rw [he, hf, smul_smul]⟩

/-- Exact matrix equality is a special case with phase one. -/
theorem of_matrix_eq {n : Nat} {c d : Circuit n} (h : c.matrix = d.matrix) :
    c.PhaseEquivalent d := by
  refine ⟨1, by simp, ?_⟩
  rw [h, one_smul]

/-- Sequential composition multiplies the explicit phase witnesses. -/
theorem append {n : Nat} {a b c d : Circuit n}
    (h : a.PhaseEquivalent b) (k : c.PhaseEquivalent d) :
    (a ++ c).PhaseEquivalent (b ++ d) := by
  rcases h with ⟨z, hz, he⟩
  rcases k with ⟨w, hw, hf⟩
  refine ⟨w * z, unitPhase_mul hw hz, ?_⟩
  simp only [Circuit.matrix_append, Matrix.UnitaryGroup.mul_val, he, hf,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [mul_comm z w]

/-- Global-phase equivalence is preserved inside arbitrary sequential circuit contexts. -/
theorem context {n : Nat} {c d : Circuit n} (h : c.PhaseEquivalent d)
    (pre post : Circuit n) :
    (pre ++ c ++ post).PhaseEquivalent (pre ++ d ++ post) :=
  ((refl pre).append h).append (refl post)

/-- Unit-modulus scalar phases cancel on every density-matrix entry, without normalization. -/
theorem channel_eq {n : Nat} {c d : Circuit n} (h : c.PhaseEquivalent d) :
    c.channel = d.channel := by
  rcases h with ⟨z, hz, he⟩
  unfold Circuit.channel
  rw [he]
  ext1 ρ
  change (z • d.matrix.val) * ρ * (z • d.matrix.val).conjTranspose =
    d.matrix.val * ρ * d.matrix.val.conjTranspose
  simp only [Matrix.conjTranspose_smul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul]
  have hstar : star z * z = 1 := by simpa only [mul_comm] using hz
  rw [hstar, one_smul]

end Circuit.PhaseEquivalent

theorem Circuit.phaseEquivalent_equivalence (n : Nat) :
    Equivalence (PhaseEquivalent (n := n)) :=
  ⟨PhaseEquivalent.refl, fun {_ _} h => h.symm, fun {_ _ _} h k => h.trans k⟩

/-- The scalar attached to a rational phase measured in multiples of π. -/
noncomputable def phaseScalar (a : ℚ) : ℂ :=
  Complex.exp ((((a : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I)

theorem phaseScalar_unit (a : ℚ) : phaseScalar a * star (phaseScalar a) = 1 := by
  change phaseScalar a * (starRingEnd ℂ) (phaseScalar a) = 1
  unfold phaseScalar
  rw [← Complex.exp_conj, ← Complex.exp_add]
  simp

/-- Conjugating a phase by X negates its parameter and retains its full scalar phase. -/
theorem Circuit.x_phase_x_matrix {n : Nat} (a : ℚ) (q : Fin n) :
    (matrix [.x q, .phase a q, .x q]).val =
      phaseScalar a • (matrix [.phase (-a) q]).val := by
  have hsmall : (Qubit.X * Qubit.phaseQ a * Qubit.X).val =
      phaseScalar a • (Qubit.phaseQ (-a)).val := by
    have h := congrArg Subtype.val (Qubit.X_phase_X ((a : ℝ) * Real.pi))
    simpa only [Qubit.phaseQ, Rat.cast_neg, neg_mul, Matrix.UnitaryGroup.mul_val,
      Qubit.globalPhase_val, Matrix.smul_mul, Matrix.one_mul, phaseScalar] using h
  have hb : (qubitUnitary (Qubit.X * Qubit.phaseQ a * Qubit.X)).val =
      phaseScalar a • (qubitUnitary (Qubit.phaseQ (-a))).val := by
    ext i j
    simpa only [qubitUnitary, Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul] using
      congrArg (fun M => M (finTwoEquiv.symm i) (finTwoEquiv.symm j)) hsmall
  simp only [matrix_cons, matrix_nil, one_mul, Gate.matrix,
    ← Matrix.unitaryAt_mul, ← qubitUnitary_mul]
  ext r s
  simp only [Matrix.unitaryAt_apply, hb, Matrix.smul_apply, smul_eq_mul]
  ring

/-- The scalar-correct exact equation yields the source's phase-insensitive equivalence. -/
theorem Circuit.x_phase_x_phaseEquivalent {n : Nat} (a : ℚ) (q : Fin n) :
    PhaseEquivalent [.x q, .phase a q, .x q] [.phase (-a) q] :=
  ⟨phaseScalar a, phaseScalar_unit a, x_phase_x_matrix a q⟩

end SQIR
