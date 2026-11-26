/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HeisenbergLogic.Symbolic.Equality
public meta import HeisenbergLogic.Symbolic.Equality
public meta import HeisenbergLogic.Symbolic.Assertion
public meta import HeisenbergLogic.Symbolic.Propagation

/-! # Exact order-independent assertion comparison regressions

Generic permutation invariance certifies reordered input terms. Closed arithmetic cases
exercise duplicate collection, cancellation and phase-sensitive rejection. The T case checks
the actual forward output against an expected assertion written in reverse term order.
-/

@[expose] public section

namespace HeisenbergLogicTests.Equality

open HeisenbergLogic HeisenbergLogic.Symbolic

abbrev word1 (p : Pauli) : PauliString 1 := fun _ => p

/-- Reordering an arbitrary assertion is accepted, rather than only preserving denotation. -/
theorem every_permutation_is_accepted {n : Nat} {a b : Assertion n} (h : a.Perm b) :
    Equality.check a b = true := Equality.check_of_perm h

/-- The actual two-term swap follows from the proved general sorting guarantee. -/
theorem reordered_two_terms :
    Equality.check [(1, word1 .x), (2, word1 .z)]
      [(2, word1 .z), (1, word1 .x)] = true :=
  Equality.check_of_perm (List.Perm.swap _ _ [])

/-- Distinct syntactic coefficient splittings collect to the same exact sum. -/
theorem duplicate_coefficients_merge :
    Equality.check [(1, word1 .x), (2, word1 .x)] [(3, word1 .x)] = true := by
  unfold Equality.check
  decide +kernel

/-- Zero and opposite terms do not survive collection. -/
theorem cancellation_and_zero :
    Equality.check [(1, word1 .x), (0, word1 .z), (-1, word1 .x)] [] = true := by
  unfold Equality.check
  decide +kernel

/-- Imaginary coefficients cancel exactly, with no phase quotient. -/
theorem imaginary_cancellation :
    Equality.check [(Coeff.i, word1 .y), (-Coeff.i, word1 .y)] [] = true := by
  unfold Equality.check
  decide +kernel

/-- Opposite signs remain distinguishable after both collection and sorting. -/
theorem wrong_sign_rejected :
    Equality.check [(1, word1 .x)] [(-1, word1 .x)] = false := by
  unfold Equality.check
  simp only [Equality.canonical_singleton]
  decide +kernel

/-- Different Pauli words remain distinguishable. -/
theorem wrong_word_rejected :
    Equality.check [(1, word1 .x)] [(1, word1 .z)] = false := by
  unfold Equality.check
  simp only [Equality.canonical_singleton]
  decide +kernel

/-- The reference view supplies actual kernel evaluation for a nontrivial sorted comparison. -/
theorem reference_reordered_computation :
    Equality.check [(1, word1 .x), (2, word1 .z)]
      [(2, word1 .z), (1, word1 .x)] = true := by
  rw [Equality.check_eq_reference]
  unfold Equality.canonicalReference Equality.sortTermsReference
  decide +kernel

/-- The actual T computation is accepted with its two output terms reversed. -/
theorem t_reordered_output :
    Equality.checkForward [SQIR.Gate.T (0 : Fin 1)] (Assertion.atom 0 .x)
      [(Coeff.invSqrt2, word1 .y), (Coeff.invSqrt2, word1 .x)] = true := by
  have hf : forward [SQIR.Gate.T (0 : Fin 1)] (Assertion.atom 0 .x) =
      some [(Coeff.invSqrt2, word1 .x), (Coeff.invSqrt2, word1 .y)] := by decide +kernel
  simp only [Equality.checkForward, hf]
  exact Equality.check_of_perm (List.Perm.swap _ _ [])

/-- The accepted reordered output yields the actual circuit's matrix intertwiner. -/
theorem t_reordered_output_sound :
    Intertwines [SQIR.Gate.T (0 : Fin 1)] (Assertion.atom 0 .x).denote
      (Assertion.denote [(Coeff.invSqrt2, word1 .y), (Coeff.invSqrt2, word1 .x)]) :=
  Equality.checkForward_sound t_reordered_output

/-- info: true -/
#guard_msgs in
#eval Equality.check [(1, word1 .x), (2, word1 .z)]
  [(2, word1 .z), (1, word1 .x)]

/-- info: false -/
#guard_msgs in
#eval Equality.check [(Coeff.i, word1 .x)] [(-Coeff.i, word1 .x)]

/-- info: true -/
#guard_msgs in
#eval Equality.checkForward [SQIR.Gate.T (0 : Fin 1)] (Assertion.atom 0 .x)
  [(Coeff.invSqrt2, word1 .y), (Coeff.invSqrt2, word1 .x)]

end HeisenbergLogicTests.Equality
