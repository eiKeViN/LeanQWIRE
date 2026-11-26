/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HeisenbergLogic.WellFormed
public import HeisenbergLogic.Conjugation

/-! # Restricted reverse-semantics and well-formed observable regressions

The positive tests include the source's restricted normalized addition and exact circuit
conjugation. The counterexamples isolate equal trace and involutivity as essential premises
of the reverse fixed-space-to-operator theorem.
-/

@[expose] public section

namespace HeisenbergLogicTests.WellFormed

open HeisenbergLogic

theorem x_wellFormed (q : Fin n) : WellFormed (Pauli.at q .x).val :=
  WellFormed.atom q .x (by decide)

theorem negative_y_wellFormed (q : Fin n) : WellFormed (-(Pauli.at q .y).val) :=
  (WellFormed.atom q .y (by decide)).neg

/-- The normalized anticommuting sum denotes another balanced two-outcome observable. -/
theorem normalized_xz_wellFormed (q : Fin n) :
    WellFormed (WellFormed.normalizedSum (Pauli.at q .x).val (Pauli.at q .z).val) := by
  apply (x_wellFormed q).normalizedSum_wellFormed (WellFormed.atom q .z (by decide))
  simpa only [neg_neg] using (congrArg Neg.neg (Pauli.at_z_mul_x_val q)).symm

/-- The same constructor operates on the existing executable assertion representation. -/
theorem normalized_assertion_wellFormed (q : Fin n) :
    WellFormed ((Symbolic.Assertion.scale Symbolic.Coeff.invSqrt2
      (Symbolic.Assertion.atom q .x ++ Symbolic.Assertion.atom q .z)).denote) := by
  apply WellFormed.assertion_normalizedSum
  · simpa using x_wellFormed q
  · simpa using WellFormed.atom q .z (by decide)
  · simpa only [Symbolic.Assertion.denote_atom, neg_neg] using
      (congrArg Neg.neg (Pauli.at_z_mul_x_val q)).symm

/-- The genuine T output inherits well-formedness from the actual circuit transport. -/
theorem t_x_output_wellFormed (q : Fin n) :
    WellFormed (((1 / (Real.sqrt 2 : ℂ)) •
      ((Pauli.at q .x).val + (Pauli.at q .y).val))) := by
  apply (x_wellFormed q).of_intertwines (c := [SQIR.Gate.T q])
  simpa only [intertwines_singleton] using Conjugation.t_x q

/-- The reverse equivalence applies to a concrete gate rule, not only identity circuits. -/
theorem h_xz_reverse_equivalence (q : Fin n) :
    Triple [SQIR.Gate.h q] (Pauli.at q .x).val (Pauli.at q .z).val ↔
      Intertwines [SQIR.Gate.h q] (Pauli.at q .x).val (Pauli.at q .z).val :=
  (x_wellFormed q).triple_iff_intertwines (WellFormed.atom q .z (by decide))

/-- Arbitrary circuits preserve the semantic well-formedness contract by exact conjugation. -/
theorem conjugate_word_wellFormed (w : PauliString n) (hw : w ≠ PauliString.identity n)
    (c : SQIR.Circuit n) :
    WellFormed (c.matrix.val * w.matrix * c.matrix.val.conjTranspose) :=
  (WellFormed.pauli w hw).conjugate c

/-- Identity has an unbalanced eigenspace and is not a source well-formed observable. -/
theorem identity_not_wellFormed (n : Nat) : ¬ WellFormed (1 : Operator n) := by
  intro h
  have ht := h.trace_zero
  simp only [Matrix.trace_one, Nat.cast_eq_zero] at ht
  exact Fintype.card_ne_zero ht

/-- Equal trace cannot be dropped: Z's nonzero fixed space is properly contained in I's. -/
theorem trace_premise_is_essential :
    Triple ([] : SQIR.Circuit 1) (Pauli.at 0 .z).val 1 ∧
      ¬ Intertwines ([] : SQIR.Circuit 1) (Pauli.at 0 .z).val 1 := by
  constructor
  · intro ψ _
    exact satisfies_one _
  · intro h
    have heq : (Pauli.at (0 : Fin 1) .z).val = 1 := by simpa [Intertwines] using h
    have ht := congrArg Matrix.trace heq
    rw [(WellFormed.atom (0 : Fin 1) .z (by decide)).trace_zero,
      Matrix.trace_one] at ht
    norm_num [SQIR.Register] at ht

private theorem scale_two_fixed_only_zero {A : Operator n} (hA : A * A = 1)
    {ψ : SQIR.Register n → ℂ} (hψ : Satisfies ((2 : ℂ) • A) ψ) : ψ = 0 := by
  have hp := hψ.mul hψ
  rw [smul_mul_smul_comm, hA] at hp
  unfold Satisfies at hp
  rw [Matrix.smul_mulVec, Matrix.one_mulVec] at hp
  funext x
  have hx := congrFun hp x
  change (2 : ℂ) * 2 * ψ x = ψ x at hx
  change ψ x = 0
  linear_combination (1 / 3 : ℂ) * hx

/-- Hermiticity and zero trace alone do not suffice: 2Z has no nonzero +1 eigenvector. -/
theorem involution_premise_is_essential :
    Triple ([] : SQIR.Circuit 1) ((2 : ℂ) • (Pauli.at 0 .z).val) (Pauli.at 0 .z).val ∧
      ¬ Intertwines ([] : SQIR.Circuit 1)
        ((2 : ℂ) • (Pauli.at 0 .z).val) (Pauli.at 0 .z).val := by
  have hsq : (Pauli.at (0 : Fin 1) .z).val * (Pauli.at 0 .z).val = 1 :=
    congrArg Subtype.val (Pauli.at_sq 0 .z)
  constructor
  · intro ψ hψ
    have hz := scale_two_fixed_only_zero hsq hψ
    subst ψ
    simp [Satisfies]
  · intro h
    have heq : (2 : ℂ) • (Pauli.at (0 : Fin 1) .z).val = (Pauli.at 0 .z).val := by
      simpa [Intertwines] using h
    have hm := congrArg (fun M : Operator 1 => M * (Pauli.at (0 : Fin 1) .z).val) heq
    rw [smul_mul_assoc, hsq] at hm
    have hv := congrArg (fun M : Operator 1 => M (fun _ => false) (fun _ => false)) hm
    norm_num at hv

end HeisenbergLogicTests.WellFormed
