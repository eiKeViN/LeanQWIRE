/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HeisenbergLogic.Symbolic.Propagation
public meta import HeisenbergLogic.Pauli.Basic
public meta import HeisenbergLogic.Symbolic.Coefficient
public meta import HeisenbergLogic.Symbolic.Assertion
public meta import HeisenbergLogic.Symbolic.Propagation

/-! # Exact executable Pauli assertion regressions

Kernel reduction checks the actual symbolic operations, including complex Pauli phases,
irrational T coefficients and explicit rejection of unsupported gates. Runtime checks
also ensure that these operations do not rely on noncomputable function equality.
-/

@[expose] public section

namespace HeisenbergLogicTests.Symbolic

open HeisenbergLogic HeisenbergLogic.Symbolic

/-- One explicitly labelled qubit, without matrix evaluation in the executable layer. -/
def oneQubit (p : Pauli) : PauliString 1 := fun _ => p

def twoQubits (p q : Pauli) : PauliString 2 := ![p, q]

def fourQubits (p q r s : Pauli) : PauliString 4 := ![p, q, r, s]

def oneTerm {n : Nat} (p : PauliString n) : Assertion n := [(1, p)]

def minusTerm {n : Nat} (p : PauliString n) : Assertion n := [(-1, p)]

def repeatedT (k : Nat) : SQIR.Circuit 1 := List.replicate k (SQIR.Gate.T 0)

/-- Coefficient multiplication normalizes both i² and the square of 1/√2 exactly. -/
theorem exact_coefficient_products :
    Coeff.i * Coeff.i = -1 ∧
      Coeff.invSqrt2 * Coeff.invSqrt2 = Coeff.ofRat (1 / 2) := by
  decide +kernel

/-- The exact eighth-root phase squares to i, without floating-point trigonometry. -/
theorem exact_phase_square :
    Coeff.parts ((Coeff.invSqrt2 + Coeff.i * Coeff.invSqrt2) ^ 2) = (0, 0, 1, 0) := by
  decide +kernel

/-- Symbolic multiplication retains the positive imaginary XY phase. -/
theorem xy_phase :
    Assertion.collectTerms (Assertion.mul (oneTerm (oneQubit .x)) (oneTerm (oneQubit .y))) =
      [(Coeff.i, oneQubit .z)] := by
  decide +kernel

/-- Reversing the factors gives the opposite imaginary phase. -/
theorem yx_phase :
    Assertion.collectTerms (Assertion.mul (oneTerm (oneQubit .y)) (oneTerm (oneQubit .x))) =
      [(-Coeff.i, oneQubit .z)] := by
  decide +kernel

/-- Duplicate terms with exact coefficients cancel completely. -/
theorem duplicate_cancellation :
    Assertion.collectTerms
      [(Coeff.ofRat (1 / 2), oneQubit .x), (Coeff.ofRat (3 / 2), oneQubit .x),
        (Coeff.ofRat (-2), oneQubit .x)] = [] := by
  decide +kernel

/-- Zero coefficients disappear even when their Pauli word differs from the survivor. -/
theorem zero_term_elimination :
    Assertion.collectTerms [(0, oneQubit .y), (1, oneQubit .x), (0, oneQubit .z)] =
      oneTerm (oneQubit .x) := by
  decide +kernel

/-- Executable addition and scaling combine two irrational halves into unit X. -/
theorem scale_add_collect :
    Assertion.collectTerms
      (Assertion.scale Coeff.invSqrt2
        (Assertion.add [(Coeff.invSqrt2, oneQubit .x)]
          [(Coeff.invSqrt2, oneQubit .x)])) = oneTerm (oneQubit .x) := by
  decide +kernel

/-- Collection retains the first-occurrence order and stabilizes a two-word certificate. -/
theorem collector_two_word_idempotence :
    let a : Assertion 1 :=
      [(1, oneQubit .x), (1, oneQubit .y), (2, oneQubit .x),
        (-2, oneQubit .x), (0, oneQubit .z)]
    Assertion.collectTerms a = [(1, oneQubit .x), (1, oneQubit .y)] ∧
      Assertion.collectTerms (Assertion.collectTerms a) = Assertion.collectTerms a := by
  decide +kernel

/-- Hadamard reverses the Y sign. -/
theorem h_y_negative :
    forward [SQIR.Gate.h (0 : Fin 1)] (oneTerm (oneQubit .y)) =
      some (minusTerm (oneQubit .y)) := by
  decide +kernel

/-- S² acts as Z and reverses X. -/
theorem s_twice_x :
    forward [SQIR.Gate.S (0 : Fin 1), SQIR.Gate.S 0] (oneTerm (oneQubit .x)) =
      some (minusTerm (oneQubit .x)) := by
  decide +kernel

/-- The literal rational π-phase branch changes both X and Y signs. -/
theorem literal_phase_one_signs :
    forward [SQIR.Gate.phase 1 (0 : Fin 1)] (oneTerm (oneQubit .x)) =
        some (minusTerm (oneQubit .x)) ∧
      forward [SQIR.Gate.phase 1 (0 : Fin 1)] (oneTerm (oneQubit .y)) =
        some (minusTerm (oneQubit .y)) := by
  decide +kernel

/-- The literal zero phase acts as identity, retaining a nontrivial spectator word. -/
theorem literal_phase_zero_identity :
    forward [SQIR.Gate.phase 0 (0 : Fin 2)] (oneTerm (twoQubits .y .z)) =
      some (oneTerm (twoQubits .y .z)) := by
  decide +kernel

/-- The two T expansions collect to exactly Y. -/
theorem t_twice_x :
    forward (repeatedT 2) (oneTerm (oneQubit .x)) = some (oneTerm (oneQubit .y)) := by
  decide +kernel

/-- Four T gates retain the negative X phase. -/
theorem t_four_x :
    forward (repeatedT 4) (oneTerm (oneQubit .x)) = some (minusTerm (oneQubit .x)) := by
  decide +kernel

/-- Eight T gates return the complete X observable. -/
theorem t_eight_x :
    forward (repeatedT 8) (oneTerm (oneQubit .x)) = some (oneTerm (oneQubit .x)) := by
  decide +kernel

/-- Joint CNOT propagation must retain the negative phase in X⊗Z ↦ -Y⊗Y. -/
theorem cnot_xz_negative_yy :
    forward [SQIR.Gate.cx (0 : Fin 2) 1 (by decide)] (oneTerm (twoQubits .x .z)) =
      some (minusTerm (twoQubits .y .y)) := by
  decide +kernel

/-- The inverse joint propagation also retains its negative phase. -/
theorem cnot_yy_negative_xz :
    forward [SQIR.Gate.cx (0 : Fin 2) 1 (by decide)] (oneTerm (twoQubits .y .y)) =
      some (minusTerm (twoQubits .x .z)) := by
  decide +kernel

/-- A reversed nonadjacent CNOT preserves the middle spectator while propagating both endpoints. -/
theorem reversed_nonadjacent_spectator :
    forward [SQIR.Gate.cx (3 : Fin 4) 0 (by decide)]
      (oneTerm (fourQubits .z .y .i .x)) =
        some (minusTerm (fourQubits .y .y .i .y)) := by
  decide +kernel

/-- Width-zero tensor multiplication remains the identity word with unit coefficient. -/
theorem empty_word_product :
    Assertion.collectTerms
      (Assertion.mul (oneTerm (PauliString.identity 0)) (oneTerm (PauliString.identity 0))) =
        oneTerm (PauliString.identity 0) := by
  decide +kernel

/-- The empty circuit also propagates the vacuum word through the public executable API. -/
theorem empty_circuit_empty_word :
    forward ([] : SQIR.Circuit 0) (oneTerm (PauliString.identity 0)) =
      some (oneTerm (PauliString.identity 0)) := by
  decide +kernel

/-- Supported propagation preserves the empty sum without requiring a nonzero assertion. -/
theorem supported_zero_assertion :
    forward [SQIR.Gate.h (0 : Fin 2), SQIR.Gate.S 0, SQIR.Gate.T 1,
      SQIR.Gate.cx 1 0 (by decide)] [] = some [] := by
  decide +kernel

/-- A rational phase outside the supported Clifford+T interface is rejected. -/
theorem unsupported_phase :
    forward [SQIR.Gate.phase (1 / 3) (0 : Fin 1)] (oneTerm (oneQubit .x)) = none := by
  decide +kernel

/-- A valid prefix does not hide an unsupported trailing gate. -/
theorem unsupported_tail :
    forward [SQIR.Gate.h (0 : Fin 1), SQIR.Gate.phase (1 / 3) 0]
      (oneTerm (oneQubit .x)) = none := by
  decide +kernel

/-- Unsupported syntax is rejected on zero assertions, including after a supported prefix. -/
theorem unsupported_zero_assertion :
    forward [SQIR.Gate.phase (1 / 3) (0 : Fin 1)] [] = none ∧
      forward [SQIR.Gate.h (0 : Fin 1), SQIR.Gate.phase (1 / 3) 0] [] = none := by
  decide +kernel

/-- The checker accepts duplicate expected terms after exact collection. -/
theorem checker_collects_expected :
    check (repeatedT 2) (oneTerm (oneQubit .x))
      [(Coeff.ofRat (1 / 2), oneQubit .y), (Coeff.ofRat (1 / 2), oneQubit .y)] = true := by
  decide +kernel

/-- A computed true result certifies the exact actual-circuit operator judgment. -/
theorem checked_t_twice_sound :
    Intertwines (repeatedT 2) (oneTerm (oneQubit .x)).denote
      (oneTerm (oneQubit .y)).denote :=
  check_sound (by decide +kernel)

/-- Dropping the joint CNOT sign is a concrete false checker result. -/
theorem checker_rejects_mutated_output :
    check [SQIR.Gate.cx (0 : Fin 2) 1 (by decide)]
      (oneTerm (twoQubits .x .z)) (oneTerm (twoQubits .y .y)) = false := by
  decide +kernel

/-- Even equal zero assertions cannot certify unsupported syntax. -/
theorem checker_rejects_unsupported_zero :
    check [SQIR.Gate.phase (1 / 3) (0 : Fin 1)] [] [] = false := by
  decide +kernel

/-- Exact structural comparison deliberately rejects a reordered two-term expectation. -/
theorem checker_order_sensitive :
    check ([] : SQIR.Circuit 1)
      (Assertion.add (Assertion.atom 0 .x) (Assertion.atom 0 .z))
      (Assertion.add (Assertion.atom 0 .z) (Assertion.atom 0 .x)) = false := by
  decide +kernel

/-- The reordered certificate still denotes the same operator: checker success is sufficient. -/
theorem reordered_expectation_same_denotation :
    (Assertion.add (Assertion.atom (0 : Fin 1) .x) (Assertion.atom 0 .z)).denote =
      (Assertion.add (Assertion.atom (0 : Fin 1) .z) (Assertion.atom 0 .x)).denote := by
  simp only [Assertion.denote_add]
  exact add_comm _ _

/-- info: true -/
#guard_msgs in
#eval check (repeatedT 8) (oneTerm (oneQubit .x)) (oneTerm (oneQubit .x))

/-- info: false -/
#guard_msgs in
#eval check [SQIR.Gate.phase (1 / 3) (0 : Fin 1)] [] []

end HeisenbergLogicTests.Symbolic
