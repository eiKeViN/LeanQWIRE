/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HeisenbergLogic.Stabilizer.Certificate
public import HeisenbergLogic.Stabilizer.Examples
public import HeisenbergLogic.Symbolic.Propagation
public import SQIR.Examples.GHZ
public meta import HeisenbergLogic.Pauli.Basic
public meta import HeisenbergLogic.Stabilizer.Row
public meta import HeisenbergLogic.Stabilizer.Tableau
public meta import HeisenbergLogic.Stabilizer.Normalization
public meta import HeisenbergLogic.Stabilizer.Certificate
public meta import HeisenbergLogic.Stabilizer.Examples
public meta import HeisenbergLogic.Symbolic.Propagation

/-! # Phase-preserving stabilizer normalization regressions

Exact computations check four-phase rows, checked row operations, source pivot order and
retention of signed identities. Semantic fixtures distinguish sufficient scalar contradiction
detection from consistency, and distinguish checked row replacement from its raw primitive.
-/

@[expose] public section

namespace HeisenbergLogicTests.Stabilizer

open HeisenbergLogic HeisenbergLogic.Symbolic HeisenbergLogic.Stabilizer

def word1 (p : Pauli) : PauliString 1 := fun _ => p

def word2 (p q : Pauli) : PauliString 2 := ![p, q]

def word3 (p q r : Pauli) : PauliString 3 := ![p, q, r]

def row {n : Nat} (p : Fin 4) (w : PauliString n) : PhasedPauli n := ⟨p, w⟩

/-- All sixteen phase pairs include the positive imaginary XY product. -/
theorem all_phase_xy_products : ∀ p q : Fin 4,
    (row p (word1 .x)).mul (row q (word1 .y)) = row (p + q + 1) (word1 .z) := by
  decide +kernel

/-- Reversing Pauli factors retains the opposite imaginary phase. -/
theorem yx_negative_imaginary :
    (row 0 (word1 .y)).mul (row 0 (word1 .x)) = row 3 (word1 .z) := by
  decide +kernel

/-- Inversion cancels all four scalar phases, rather than just signs. -/
theorem all_phase_inverse_products : ∀ p : Fin 4,
    (row p (word1 .y)).inverse.mul (row p (word1 .y)) = PhasedPauli.identity := by
  decide +kernel

/-- The row decoder recognizes every exact quarter-turn scalar. -/
theorem decoder_four_phases : ∀ p : Fin 4,
    PhasedPauli.ofAssertion? (row p (word1 .y)).toAssertion = some (row p (word1 .y)) := by
  decide +kernel

/-- General scalar coefficients are outside the phased-row representation. -/
theorem decoder_rejects_nonphase :
    PhasedPauli.ofAssertion? [(Coeff.ofRat 2, word1 .x)] = none := by
  decide +kernel

/-- T(X) is a genuine accepted additive assertion but cannot be decoded as one row. -/
theorem decoder_rejects_t_x :
    let a : Assertion 1 := [(Coeff.invSqrt2, word1 .x), (Coeff.invSqrt2, word1 .y)]
    forward [SQIR.Gate.T (0 : Fin 1)] (Assertion.atom 0 .x) = some a ∧
      PhasedPauli.ofAssertion? a = none := by
  decide +kernel

/-- The actual two-T computation collapses to Y and crosses the checked row boundary. -/
theorem decoder_accepts_computed_t_squared :
    (forward [SQIR.Gate.T (0 : Fin 1), SQIR.Gate.T 0] (Assertion.atom 0 .x)).bind
      PhasedPauli.ofAssertion? = some (PhasedPauli.atom 0 .y) := by
  have h : forward [SQIR.Gate.T (0 : Fin 1), SQIR.Gate.T 0] (Assertion.atom 0 .x) =
      some (Assertion.atom 0 .y) := by decide +kernel
  rw [h, Option.bind_some]
  simpa only [PhasedPauli.toAssertion_atom] using
    PhasedPauli.ofAssertion?_toAssertion (PhasedPauli.atom (0 : Fin 1) .y)

def bell : Tableau 2 3 :=
  ![row 0 (word2 .x .x), row 0 (word2 .z .z), row 2 (word2 .y .y)]

def wrongBell : Tableau 2 3 :=
  ![row 0 (word2 .x .x), row 0 (word2 .z .z), row 0 (word2 .y .y)]

def bellRows : List (PhasedPauli 2) :=
  [row 0 (word2 .x .x), row 0 (word2 .z .z), row 0 (word2 .i .i)]

def wrongBellRows : List (PhasedPauli 2) :=
  [row 0 (word2 .x .x), row 0 (word2 .z .z), row 2 (word2 .i .i)]

/-- A dependent Bell generator becomes +II and remains present. -/
theorem bell_retains_identity : (normalize bell).outputRows = bellRows := by
  have hn : (normalize bell).nonPivotIndices = [2] := by decide +kernel
  have hp : (normalize bell).pivots = [((0 : Fin 2), (0 : Fin 3)), (1, 1)] := by decide +kernel
  rw [Result.outputRows_of_nonPivot_singleton _ 2 hn, hp]
  apply PhasedPauli.rows_eq_of_codes_eq
  decide +kernel

/-- A wrong Bell sign becomes -II; normalization must retain the contradiction. -/
theorem bell_preserves_wrong_sign : (normalize wrongBell).outputRows = wrongBellRows := by
  have hn : (normalize wrongBell).nonPivotIndices = [2] := by decide +kernel
  have hp : (normalize wrongBell).pivots = [((0 : Fin 2), (0 : Fin 3)), (1, 1)] := by decide +kernel
  rw [Result.outputRows_of_nonPivot_singleton _ 2 hn, hp]
  apply PhasedPauli.rows_eq_of_codes_eq
  decide +kernel

/-- Normalization records two distinct pivots while retaining all three original rows. -/
theorem bell_pivots_and_arity :
    (normalize bell).pivots = [((0 : Fin 2), (0 : Fin 3)), (1, 1)] ∧
      ((normalize bell).pivots.map Prod.fst).Nodup ∧
      ((normalize bell).pivots.map Prod.snd).Nodup ∧
      (normalize bell).outputRows.length = 3 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  exact normalize_outputRows_length bell

def ghz3 : Tableau 3 3 :=
  ![row 0 (word3 .x .x .x), row 0 (word3 .z .z .i), row 0 (word3 .i .z .z)]

def ghz3StarRows : List (PhasedPauli 3) :=
  [row 0 (word3 .x .x .x), row 0 (word3 .z .z .i), row 0 (word3 .z .i .z)]

/-- Source left-pivot clearing converts adjacent GHZ Z pairs into a star. -/
theorem ghz3_adjacent_to_star : (normalize ghz3).outputRows = ghz3StarRows := by
  have hn : (normalize ghz3).nonPivotIndices = [] := by decide +kernel
  have hp : (normalize ghz3).pivots =
      [((0 : Fin 3), (0 : Fin 3)), (1, 1), (2, 2)] := by decide +kernel
  rw [Result.outputRows_of_nonPivot_nil _ hn, hp]
  apply PhasedPauli.rows_eq_of_codes_eq
  decide +kernel

def xyPriority : Tableau 1 2 := ![row 0 (word1 .z), row 0 (word1 .x)]

/-- Source pivot choice prioritizes the later X/Y candidate over an earlier Z candidate. -/
theorem xy_before_earlier_z :
    choosePivot xyPriority [] 0 = some ((1 : Fin 2), PivotKind.xy) ∧
      (normalize xyPriority).pivots = [((0 : Fin 1), (1 : Fin 2))] := by
  decide +kernel

def earlierPivot : Tableau 2 2 := ![row 0 (word2 .x .x), row 0 (word2 .x .i)]

/-- The second clearing pass modifies the old pivot too, producing XI and IX. -/
theorem later_wire_clears_earlier_pivot :
    (normalize earlierPivot).outputRows = [row 0 (word2 .x .i), row 0 (word2 .i .x)] := by
  have hn : (normalize earlierPivot).nonPivotIndices = [] := by decide +kernel
  have hp : (normalize earlierPivot).pivots =
      [((0 : Fin 2), (0 : Fin 2)), (1, 1)] := by decide +kernel
  rw [Result.outputRows_of_nonPivot_nil _ hn, hp]
  apply PhasedPauli.rows_eq_of_codes_eq
  decide +kernel

/-- The additive-assertion client executes the same Bell normalization. -/
theorem bell_assertion_pipeline :
    normalizeAssertions? ((Tableau.toList bell).map PhasedPauli.toAssertion) =
      some bellRows := by
  have hd : decodeAssertions? ((Tableau.toList bell).map PhasedPauli.toAssertion) =
      some (Tableau.toList bell) := by
    change decodeAssertions? [(bell 0).toAssertion, (bell 1).toAssertion,
      (bell 2).toAssertion] = some [bell 0, bell 1, bell 2]
    simp [decodeAssertions?]
  have ht : Tableau.ofList (Tableau.toList bell) = bell :=
    List.ofFn_injective (Tableau.toList_ofList (Tableau.toList bell))
  simp only [normalizeAssertions?, hd, Option.map_some, ht]
  exact congrArg some bell_retains_identity

/-- A successful computed pipeline transports the entire conjunction of assertions. -/
theorem bell_pipeline_sound (ψ : SQIR.Register 2 → ℂ) :
    SatisfiesAll (((Tableau.toList bell).map PhasedPauli.toAssertion).map Assertion.denote) ψ ↔
      SatisfiesAll (bellRows.map PhasedPauli.matrix) ψ :=
  normalizeAssertions_sound bell_assertion_pipeline ψ

def selfContradiction : Tableau 1 1 := ![row 2 (word1 .i)]

/-- The checked row operation rejects equal indices before changing the family. -/
theorem checked_self_replacement_rejected :
    Tableau.replaceMul? selfContradiction 0 0 = none := by
  decide +kernel

/-- The raw primitive is deliberately total: self multiplication erases the -I constraint. -/
theorem raw_self_replacement_becomes_identity :
    Tableau.replaceMul selfContradiction 0 0 = ![PhasedPauli.identity] := by
  decide +kernel

/-- The imaginary scalar identity has only the zero vector in its +1 eigenspace. -/
theorem scalar_i_force_zero (ψ : SQIR.Register 1 → ℂ) :
    Satisfies (row 1 (word1 .i)).matrix ψ ↔ ψ = 0 :=
  PhasedPauli.contradiction_satisfies_iff (by decide +kernel) ψ

/-- Negative identity has only the zero vector in its +1 eigenspace. -/
theorem scalar_minus_force_zero (ψ : SQIR.Register 1 → ℂ) :
    Satisfies (row 2 (word1 .i)).matrix ψ ↔ ψ = 0 :=
  PhasedPauli.contradiction_satisfies_iff (by decide +kernel) ψ

/-- The negative imaginary scalar identity is also contradictory. -/
theorem scalar_minus_i_force_zero (ψ : SQIR.Register 1 → ℂ) :
    Satisfies (row 3 (word1 .i)).matrix ψ ↔ ψ = 0 :=
  PhasedPauli.contradiction_satisfies_iff (by decide +kernel) ψ

/-- The distinct-index hypothesis cannot be dropped from row-operation equivalence. -/
theorem raw_self_replacement_not_equivalent :
    ¬ Tableau.Equivalent selfContradiction (Tableau.replaceMul selfContradiction 0 0) := by
  intro h
  have hi : Tableau.Holds (Tableau.replaceMul selfContradiction 0 0)
      (fun _ => (1 : ℂ)) := by
    rw [raw_self_replacement_becomes_identity]
    intro j
    fin_cases j
    simp
  have hz := (scalar_minus_force_zero (fun _ => (1 : ℂ))).mp ((h _).mpr hi 0)
  have hv := congrFun hz (fun _ => false)
  norm_num at hv

/-- Contradiction detection distinguishes the two Bell signs after actual normalization. -/
theorem bell_contradiction_detection :
    hasScalarContradiction (normalize bell).outputRows = false ∧
      hasScalarContradiction (normalize wrongBell).outputRows = true := by
  rw [bell_retains_identity, bell_preserves_wrong_sign]
  decide +kernel

/-- A detected wrong Bell sign rules out all nonzero simultaneous satisfying vectors. -/
theorem wrong_bell_only_zero (ψ : SQIR.Register 2 → ℂ)
    (h : SatisfiesAll (wrongBellRows.map PhasedPauli.matrix) ψ) : ψ = 0 :=
  hasScalarContradiction_sound (by decide +kernel) h

def anticommuting : Tableau 1 2 := ![PhasedPauli.atom 0 .x, PhasedPauli.atom 0 .z]

/-- Scalar detection is sufficient, not complete: X and Z need not produce a scalar row. -/
theorem anticommuting_no_scalar_flag :
    hasScalarContradiction (normalize anticommuting).outputRows = false := by
  have hn : (normalize anticommuting).nonPivotIndices = [1] := by decide +kernel
  simp only [Result.outputRows, Result.outputIndices, Result.sortedNonPivotIndices, hn,
    List.mergeSort_singleton, List.reverse_singleton]
  decide +kernel

/-- The unflagged X/Z family nevertheless has only the zero simultaneous fixed vector. -/
theorem anticommuting_only_zero (ψ : SQIR.Register 1 → ℂ)
    (h : Tableau.Holds anticommuting ψ) : ψ = 0 := by
  have hx : Satisfies (Pauli.at (0 : Fin 1) .x).val ψ := by
    simpa [anticommuting] using h 0
  have hz : Satisfies (Pauli.at (0 : Fin 1) .z).val ψ := by
    simpa [anticommuting] using h 1
  have hXZ := hx.mul hz
  have hZX := hz.mul hx
  unfold Satisfies at hXZ hZX
  rw [Pauli.at_z_mul_x_val, Matrix.neg_mulVec, hXZ] at hZX
  funext a
  have ha := congrFun hZX a
  change -(ψ a) = ψ a at ha
  have htwo : (2 : ℂ) * ψ a = 0 := by linear_combination -ha
  exact (mul_eq_zero.mp htwo).resolve_left (by norm_num)

def emptyFamily (n : Nat) : Tableau n 0 := fun j => Fin.elim0 j

/-- Zero wires and zero rows normalize without manufacturing a pivot or row. -/
theorem zero_width_empty_family :
    (normalize (emptyFamily 0)).pivots = [] ∧
      (normalize (emptyFamily 0)).outputRows = [] := by
  constructor
  · decide +kernel
  · have hn : (normalize (emptyFamily 0)).nonPivotIndices = [] := by decide +kernel
    have hp : (normalize (emptyFamily 0)).pivots = [] := by decide +kernel
    simp [Result.outputRows, Result.outputIndices, Result.sortedNonPivotIndices, hn, hp]

/-- An empty family on a nonempty register also remains empty. -/
theorem positive_width_empty_family : (normalize (emptyFamily 3)).outputRows = [] := by
  have hn : (normalize (emptyFamily 3)).nonPivotIndices = [] := by decide +kernel
  have hp : (normalize (emptyFamily 3)).pivots = [] := by decide +kernel
  simp [Result.outputRows, Result.outputIndices, Result.sortedNonPivotIndices, hn, hp]

/-- At width zero a retained identity row is still retained. -/
theorem zero_width_retained_row :
    (normalize (![PhasedPauli.identity] : Tableau 0 1)).outputRows =
      [PhasedPauli.identity] := by
  have hn : (normalize (![PhasedPauli.identity] : Tableau 0 1)).nonPivotIndices = [0] :=
    by decide +kernel
  simp only [Result.outputRows, Result.outputIndices, Result.sortedNonPivotIndices, hn,
    List.mergeSort_singleton, List.reverse_singleton]
  apply PhasedPauli.rows_eq_of_codes_eq
  decide +kernel

/-- The actual Bell result satisfies the separately checked first-wire form. -/
theorem bell_first_wire_certificate : checkFirstWire bell (normalize bell) = true := by
  decide +kernel

/-- A changed first pivot cannot certify the Bell result's source-selected first wire. -/
theorem wrong_head_pivot_rejected :
    checkFirstWire bell { normalize bell with
      pivots := [((1 : Fin 2), (1 : Fin 3)), (0, 0)] } = false := by
  decide +kernel

/-- Leaving an extra X-class entry on the first wire fails the clearing certificate. -/
theorem uncleared_first_wire_rejected :
    checkFirstWire bell { normalize bell with
      tableau := Function.update (normalize bell).tableau 2 (row 0 (word2 .x .i)) } = false := by
  decide +kernel

/-- The checked normalizer returns its actual Bell result with sound equivalence and shape. -/
theorem checked_bell_result : normalizeChecked bell = some (normalize bell) := by
  simp [normalizeChecked, bell_first_wire_certificate]

theorem checked_bell_sound :
    Tableau.Equivalent bell (normalize bell).tableau ∧ FirstWireForm bell (normalize bell) :=
  normalizeChecked_sound checked_bell_result

/-- No first-wire obligation is fabricated for the vacuum family. -/
theorem vacuum_first_wire_certificate :
    checkFirstWire (emptyFamily 0) (normalize (emptyFamily 0)) = true := by
  decide +kernel

/-- The public twelve-wire certificate covers actual circuit propagation and normalization. -/
theorem actual_ghz12_pipeline :
    HeisenbergLogic.Stabilizer.Examples.ghzPipeline? 12 =
      some (HeisenbergLogic.Stabilizer.Examples.ghzStarRows 12) :=
  HeisenbergLogic.Stabilizer.Examples.ghz12_normalized

/-- info: true -/
#guard_msgs in
#eval decide ((normalize bell).outputRows.map PhasedPauli.code = bellRows.map PhasedPauli.code)

/-- info: true -/
#guard_msgs in
#eval hasScalarContradiction (normalize wrongBell).outputRows

/-- info: true -/
#guard_msgs in
#eval decide
  ((HeisenbergLogic.Stabilizer.Examples.ghzPipeline? 12).map (List.map PhasedPauli.code) =
    some ((HeisenbergLogic.Stabilizer.Examples.ghzStarRows 12).map PhasedPauli.code))

end HeisenbergLogicTests.Stabilizer
