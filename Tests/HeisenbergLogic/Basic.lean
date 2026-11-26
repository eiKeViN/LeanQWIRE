/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HeisenbergLogic.Logic
public import HeisenbergLogic.Pauli.Interpretation
public import HeisenbergLogic.Conjugation

/-! # Phase-sensitive Heisenberg logic and semantic-boundary regressions

The semantic counterexample records why operator algebra belongs to `Intertwines`,
rather than arbitrary +1-eigenspace Hoare triples. A nonzero constant vector witnesses
the failed triple at every width, including positive widths admitted by the source.
-/

@[expose] public section

namespace HeisenbergLogicTests

open HeisenbergLogic

/-- The empty Pauli string acts as one on the nonzero vacuum vector. -/
theorem vacuum_string_action (p : PauliString 0) :
    p.matrix.mulVec (fun _ => (1 : ℂ)) = (fun _ => (1 : ℂ)) := by
  simp

/-- Reversing Pauli factors changes the exact imaginary scalar, not just the basis action. -/
theorem xy_yx_phase (n : Nat) (q : Fin n) :
    (Pauli.at q .x).val * (Pauli.at q .y).val =
        Complex.I • (Pauli.at q .z).val ∧
      (Pauli.at q .y).val * (Pauli.at q .x).val =
        (-Complex.I) • (Pauli.at q .z).val := by
  have hxx : (Pauli.at q .x).val * (Pauli.at q .x).val = 1 :=
    congrArg Subtype.val (Pauli.at_sq q .x)
  constructor
  · rw [Pauli.at_y_val, mul_smul_comm, ← mul_assoc, hxx, one_mul]
  · rw [Pauli.at_y_val, smul_mul_assoc, mul_assoc, Pauli.at_z_mul_x_val,
      mul_neg, ← mul_assoc, hxx, one_mul]
    simp

/-- H followed by S transports Z to Y; this checks actual execution order. -/
theorem h_then_s_z_to_y (n : Nat) (q : Fin n) :
    Intertwines [SQIR.Gate.h q, SQIR.Gate.S q]
      (Pauli.at q .z).val (Pauli.at q .y).val := by
  have hH : Intertwines [SQIR.Gate.h q] (Pauli.at q .z).val (Pauli.at q .x).val := by
    simpa [Intertwines] using Conjugation.h_z q
  have hS : Intertwines [SQIR.Gate.S q] (Pauli.at q .x).val (Pauli.at q .y).val := by
    simpa [Intertwines] using Conjugation.s_x q
  exact hH.seq hS

/-- Two negative Y rules cancel under actual H-then-S execution. -/
theorem h_then_s_y_to_x (n : Nat) (q : Fin n) :
    Intertwines [SQIR.Gate.h q, SQIR.Gate.S q]
      (Pauli.at q .y).val (Pauli.at q .x).val := by
  have hH : Intertwines [SQIR.Gate.h q] (Pauli.at q .y).val (-(Pauli.at q .y).val) := by
    simpa [Intertwines] using Conjugation.h_y q
  have hS : Intertwines [SQIR.Gate.S q] (Pauli.at q .y).val (-(Pauli.at q .x).val) := by
    simpa [Intertwines] using Conjugation.s_y q
  exact hH.seq (by simpa only [neg_neg] using hS.neg)

/-- A reversed nonadjacent CNOT acts on its control and leaves a middle Y spectator intact. -/
theorem reversed_nonadjacent_cnot :
    Intertwines [SQIR.Gate.cx (3 : Fin 4) 0 (by decide)]
      ((Pauli.at (3 : Fin 4) .x).val * (Pauli.at (1 : Fin 4) .y).val)
      (((Pauli.at (3 : Fin 4) .x).val * (Pauli.at (0 : Fin 4) .x).val) *
        (Pauli.at (1 : Fin 4) .y).val) := by
  have hc : Intertwines [SQIR.Gate.cx (3 : Fin 4) 0 (by decide)]
      (Pauli.at (3 : Fin 4) .x).val
      ((Pauli.at (3 : Fin 4) .x).val * (Pauli.at (0 : Fin 4) .x).val) := by
    simpa [Intertwines] using Conjugation.cnot_x_control (3 : Fin 4) 0 (by decide)
  have hs : Intertwines [SQIR.Gate.cx (3 : Fin 4) 0 (by decide)]
      (Pauli.at (1 : Fin 4) .y).val (Pauli.at (1 : Fin 4) .y).val := by
    simpa [Intertwines] using
      Conjugation.cnot_spectator (3 : Fin 4) 0 1 (by decide) (by decide) (by decide) .y
  exact hc.mul hs

/-- The two T rules cancel Y in the transported combination X-Y. -/
theorem t_difference (n : Nat) (q : Fin n) :
    Intertwines [SQIR.Gate.T q]
      ((Pauli.at q .x).val - (Pauli.at q .y).val)
      ((2 / (Real.sqrt 2 : ℂ)) • (Pauli.at q .x).val) := by
  have hx : Intertwines [SQIR.Gate.T q] (Pauli.at q .x).val
      ((1 / (Real.sqrt 2 : ℂ)) •
        ((Pauli.at q .x).val + (Pauli.at q .y).val)) := by
    simpa [Intertwines] using Conjugation.t_x q
  have hy : Intertwines [SQIR.Gate.T q] (Pauli.at q .y).val
      ((1 / (Real.sqrt 2 : ℂ)) •
        ((Pauli.at q .y).val - (Pauli.at q .x).val)) := by
    simpa [Intertwines] using Conjugation.t_y q
  convert hx.sub hy using 1
  ext a b
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Every operator assertion accepts the zero vector, as in the source semantics. -/
theorem zero_satisfies_all (n : Nat) (As : List (Operator n)) : SatisfiesAll As 0 := by
  intro A _
  exact satisfies_zero_vector A

/-- Weakening a postcondition to identity gives a valid semantic triple. -/
theorem semantic_identity_post (n : Nat) (A : Operator n) : Triple [] A 1 := by
  intro ψ _
  exact satisfies_one _

/-- The constant nonzero vector does not satisfy negative identity at any width. -/
theorem constant_not_negative_identity (n : Nat) :
    ¬ Satisfies (-1 : Operator n) (fun _ => (1 : ℂ)) := by
  intro h
  have hv := congrFun h (fun _ : Fin n => false)
  norm_num [Satisfies, Matrix.neg_mulVec] at hv

/-- Scaling both sides of a semantic triple by -1 need not preserve validity.

`semantic_identity_post n (-1)` supplies the original triple, while its scaled
precondition is identity and its scaled postcondition is negative identity.
-/
theorem semantic_scaling_counterexample (n : Nat) :
    Triple ([] : SQIR.Circuit n) (-1) 1 ∧
      ¬ Triple ([] : SQIR.Circuit n) 1 (-1) := by
  constructor
  · exact semantic_identity_post n (-1)
  · intro h
    have hv := h (fun _ => (1 : ℂ)) (satisfies_one _)
    apply constant_not_negative_identity n
    change Satisfies (-1 : Operator n) ((1 : Operator n).mulVec (fun _ => (1 : ℂ))) at hv
    simpa only [Matrix.one_mulVec] using hv

/-- Semantic validity does not imply equality of the transported operators. -/
theorem semantic_triple_not_intertwining (n : Nat) :
    Triple ([] : SQIR.Circuit n) (-1) 1 ∧
      ¬ Intertwines ([] : SQIR.Circuit n) (-1) 1 := by
  constructor
  · exact semantic_identity_post n (-1)
  · intro h
    have hm : (-1 : Operator n) = 1 := by simpa [Intertwines] using h
    have hv := congrArg
      (fun M : Operator n => M (fun _ => false) (fun _ => false)) hm
    norm_num at hv

end HeisenbergLogicTests
