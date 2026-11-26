/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HeisenbergLogic.Logic
public import HeisenbergLogic.Pauli.Trace
public import HeisenbergLogic.Symbolic.Assertion
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.Complex.Order

/-! # Well-formed observable assertions and reverse Heisenberg semantics

The source's well-formed assertions denote traceless Hermitian involutions. These semantic
properties justify recovering an operator intertwiner from its +1-eigenspace Hoare triple.
The recovery proof uses equal traces and the vanishing Frobenius norm of an operator difference.
It does not infer operator equality from arbitrary fixed spaces.
-/

@[expose] public section

namespace HeisenbergLogic

open scoped ComplexOrder

variable {n : Nat}

/-- A traceless Hermitian observable whose only possible eigenvalues are ±1. -/
structure WellFormed (A : Operator n) : Prop where
  hermitian : A.IsHermitian
  square : A * A = 1
  trace_zero : Matrix.trace A = 0

namespace WellFormed

/-- Every nonidentity Pauli word is a well-formed observable at its intrinsic width. -/
theorem pauli (w : PauliString n) (hw : w ≠ PauliString.identity n) :
    WellFormed w.matrix :=
  ⟨w.matrix_conjTranspose, w.matrix_sq, w.trace_matrix_eq_zero hw⟩

/-- A nonidentity Pauli at one actual coordinate is well formed, with identity spectators. -/
theorem atom (q : Fin n) (p : Pauli) (hp : p ≠ .i) :
    WellFormed (Pauli.at q p).val := by
  have hw : PauliString.single q p ≠ PauliString.identity n := by
    intro heq
    exact hp (by simpa [PauliString.single, PauliString.identity] using congrFun heq q)
  simpa only [PauliString.matrix_single] using pauli (PauliString.single q p) hw

/-- A sign change preserves all well-formed observable properties. -/
theorem neg {A : Operator n} (hA : WellFormed A) : WellFormed (-A) := by
  refine ⟨hA.hermitian.neg, ?_, ?_⟩
  · simpa only [neg_mul_neg] using hA.square
  · simp only [Matrix.trace_neg, hA.trace_zero, neg_zero]

/-- The normalized sum used by the source's restricted additive assertion constructor. -/
noncomputable def normalizedSum (A B : Operator n) : Operator n :=
  Symbolic.Coeff.eval Symbolic.Coeff.invSqrt2 • (A + B)

/-- Anticommutation makes the normalized sum of two well-formed observables well formed. -/
theorem normalizedSum_wellFormed {A B : Operator n} (hA : WellFormed A)
    (hB : WellFormed B) (hanti : A * B = -(B * A)) :
    WellFormed (normalizedSum A B) := by
  let c := Symbolic.Coeff.eval Symbolic.Coeff.invSqrt2
  have hc : IsSelfAdjoint c := by simp [c, Symbolic.Coeff.eval_invSqrt2, IsSelfAdjoint]
  have hcc : c * c = (1 / 2 : ℂ) := by
    dsimp only [c]
    rw [← map_mul, Symbolic.Coeff.invSqrt2_sq, Symbolic.Coeff.eval_ofRat]
    norm_num
  have hab : (A + B) * (A + B) = 1 + 1 := by
    rw [add_mul, mul_add, mul_add, hA.square, hB.square, hanti]
    abel
  refine ⟨(hA.hermitian.add hB.hermitian).smul hc, ?_, ?_⟩
  · change (c • (A + B)) * (c • (A + B)) = 1
    rw [smul_mul_smul_comm, hab, hcc, smul_add]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  · simp [normalizedSum, Matrix.trace_add, hA.trace_zero, hB.trace_zero]

/-- A circuit's exact conjugation preserves well-formedness. -/
theorem conjugate {A : Operator n} (hA : WellFormed A) (c : SQIR.Circuit n) :
    WellFormed (c.matrix.val * A * c.matrix.val.conjTranspose) := by
  let U := c.matrix.val
  have hleft : U.conjTranspose * U = 1 := c.matrix.2.1
  have hright : U * U.conjTranspose = 1 := c.matrix.2.2
  refine ⟨Matrix.isHermitian_mul_mul_conjTranspose U hA.hermitian, ?_, ?_⟩
  · change (U * A * U.conjTranspose) * (U * A * U.conjTranspose) = 1
    calc
      _ = U * (A * (U.conjTranspose * U) * A) * U.conjTranspose := by
        simp only [mul_assoc]
      _ = 1 := by rw [hleft, mul_one, hA.square, mul_one, hright]
  · change Matrix.trace (U * A * U.conjTranspose) = 0
    rw [Matrix.trace_mul_cycle, hleft, one_mul]
    exact hA.trace_zero

/-- Exact symbolic propagation preserves the semantic well-formedness contract. -/
theorem of_intertwines {c : SQIR.Circuit n} {A B : Operator n}
    (hA : WellFormed A) (h : Intertwines c A B) : WellFormed B := by
  rw [← (Intertwines.iff_conjugation c A B).mp h]
  exact hA.conjugate c

/-- Restricted additive syntax can use the existing executable assertion arithmetic directly. -/
theorem assertion_normalizedSum {a b : Symbolic.Assertion n}
    (ha : WellFormed a.denote) (hb : WellFormed b.denote)
    (hab : a.denote * b.denote = -(b.denote * a.denote)) :
    WellFormed ((Symbolic.Assertion.scale Symbolic.Coeff.invSqrt2 (a ++ b)).denote) := by
  simpa only [Symbolic.Assertion.denote_scale, Symbolic.Assertion.denote_append,
    normalizedSum] using ha.normalizedSum_wellFormed hb hab

/-- Hermitian involutions are unitary, so this record also implies the source unitary premise. -/
theorem unitary {A : Operator n} (h : WellFormed A) :
    A ∈ Matrix.unitaryGroup (SQIR.Register n) ℂ := by
  change A.conjTranspose * A = 1 ∧ A * A.conjTranspose = 1
  simp only [h.hermitian.eq, h.square, and_self]

private theorem same_trace_involutions_eq {A C : Operator n}
    (hA : A.IsHermitian) (hC : C.IsHermitian)
    (hAA : A * A = 1) (hCC : C * C = 1)
    (htrace : Matrix.trace C = Matrix.trace A)
    (hfix : C * (A + 1) = A + 1) : C = A := by
  have hCA : C * A = A + 1 - C := by
    apply eq_sub_iff_add_eq.mpr
    simpa only [mul_add, mul_one] using hfix
  have hAC : Matrix.trace (A * C) = Matrix.trace (A + 1 - C) := by
    rw [Matrix.trace_mul_comm, hCA]
  have hz : Matrix.trace ((C - A).conjTranspose * (C - A)) = 0 := by
    rw [Matrix.conjTranspose_sub, hC.eq, hA.eq]
    calc
      Matrix.trace ((C - A) * (C - A)) =
          Matrix.trace (C * C - C * A - A * C + A * A) := by
            congr 1
            noncomm_ring
      _ = 0 := by
        rw [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, hCC, hAA, hCA, hAC]
        simp only [Matrix.trace_sub, Matrix.trace_add]
        rw [htrace]
        ring
  exact sub_eq_zero.mp (Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp hz)

/-- Equal-trace Hermitian involutions are determined by a one-way fixed-space Hoare rule
under an actual unitary circuit. The equal-trace premise excludes proper fixed-space inclusion. -/
theorem intertwines_of_triple_of_trace_eq {c : SQIR.Circuit n} {A B : Operator n}
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hAA : A * A = 1) (hBB : B * B = 1)
    (htrace : Matrix.trace B = Matrix.trace A) (h : Triple c A B) :
    Intertwines c A B := by
  let U := c.matrix.val
  have hleft : U.conjTranspose * U = 1 := c.matrix.2.1
  have hright : U * U.conjTranspose = 1 := c.matrix.2.2
  let C := U.conjTranspose * B * U
  have hC : C.IsHermitian := Matrix.isHermitian_conjTranspose_mul_mul U hB
  have hCC : C * C = 1 := by
    dsimp [C]
    calc
      _ = U.conjTranspose * (B * (U * U.conjTranspose) * B) * U := by
        simp only [mul_assoc]
      _ = 1 := by rw [hright, mul_one, hBB, mul_one, hleft]
  have htrC : Matrix.trace C = Matrix.trace A := by
    dsimp [C]
    rw [Matrix.trace_mul_cycle, hright, one_mul]
    exact htrace
  have hfix : C * (A + 1) = A + 1 := by
    apply Matrix.ext_iff_mulVec.mpr
    intro ψ
    have hAψ : Satisfies A ((A + 1).mulVec ψ) := by
      unfold Satisfies
      rw [Matrix.mulVec_mulVec]
      have hm : A * (A + 1) = A + 1 := by rw [mul_add, hAA, mul_one, add_comm]
      rw [hm]
    have hb := h _ hAψ
    unfold Satisfies at hb
    change B.mulVec (U.mulVec ((A + 1).mulVec ψ)) = U.mulVec ((A + 1).mulVec ψ) at hb
    dsimp [C]
    simp only [← Matrix.mulVec_mulVec]
    rw [hb,
      Matrix.mulVec_mulVec, hleft, Matrix.one_mulVec]
  have hCA := same_trace_involutions_eq hA hC hAA hCC htrC hfix
  unfold Intertwines
  change U * A = B * U
  rw [← hCA]
  dsimp [C]
  rw [← mul_assoc, ← mul_assoc, hright, one_mul]

/-- The reverse source correspondence is valid for well-formed input and output observables. -/
theorem intertwines_of_triple {c : SQIR.Circuit n} {A B : Operator n}
    (hA : WellFormed A) (hB : WellFormed B) (h : Triple c A B) :
    Intertwines c A B :=
  intertwines_of_triple_of_trace_eq hA.hermitian hB.hermitian hA.square hB.square
    (hB.trace_zero.trans hA.trace_zero.symm) h

/-- On well-formed observables the source Hoare and Heisenberg interpretations agree. -/
theorem triple_iff_intertwines {c : SQIR.Circuit n} {A B : Operator n}
    (hA : WellFormed A) (hB : WellFormed B) :
    Triple c A B ↔ Intertwines c A B :=
  ⟨hA.intertwines_of_triple hB, Intertwines.sound⟩

end WellFormed
end HeisenbergLogic
