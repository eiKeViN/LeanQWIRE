/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HeisenbergLogic.Stabilizer.Certificate
public import HeisenbergLogic.Symbolic.Examples

/-! # Normalized Bell and GHZ assertion clients

The GHZ examples normalize actual outputs of the existing symbolic forward transformer.
The explicit Bell families keep redundant positive identities and contradictory negative identities.
The twelve-qubit client uses phase-aware words throughout, without constructing a dense matrix.
-/

@[expose] public section

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace HeisenbergLogic.Stabilizer.Examples

open SQIR

private theorem decode_rows (rows : List (PhasedPauli n)) :
    decodeAssertions? (rows.map PhasedPauli.toAssertion) = some rows := by
  induction rows with
  | nil => rfl
  | cons r rows ih =>
    simp only [List.map_cons, decodeAssertions?, PhasedPauli.ofAssertion?_toAssertion, ih]
    rfl

/-- Bell's XX and ZZ generators, together with their redundant product -YY. -/
def bellRedundant : Tableau 2 3 :=
  ![⟨0, ![.x, .x]⟩, ⟨0, ![.z, .z]⟩, ⟨2, ![.y, .y]⟩]

/-- Reversing the product row's sign makes the simultaneous assertions contradictory. -/
def bellContradiction : Tableau 2 3 :=
  ![⟨0, ![.x, .x]⟩, ⟨0, ![.z, .z]⟩, ⟨0, ![.y, .y]⟩]

/-- The source normalizer retains the redundant row as a positive identity. -/
theorem bell_redundant_normalized :
    (normalize bellRedundant).outputRows =
      [⟨0, ![.x, .x]⟩, ⟨0, ![.z, .z]⟩, ⟨0, ![.i, .i]⟩] := by
  have hs : (normalize bellRedundant).nonPivotIndices = [(2 : Fin 3)] := by decide +kernel
  rw [(normalize bellRedundant).outputRows_of_nonPivot_singleton 2 hs]
  apply PhasedPauli.rows_eq_of_codes_eq
  decide +kernel

/-- A contradictory Bell row becomes -II and is retained rather than discarded. -/
theorem bell_contradiction_normalized :
    (normalize bellContradiction).outputRows =
      [⟨0, ![.x, .x]⟩, ⟨0, ![.z, .z]⟩, ⟨2, ![.i, .i]⟩] := by
  have hs : (normalize bellContradiction).nonPivotIndices = [(2 : Fin 3)] := by decide +kernel
  rw [(normalize bellContradiction).outputRows_of_nonPivot_singleton 2 hs]
  apply PhasedPauli.rows_eq_of_codes_eq
  decide +kernel

/-- The retained scalar contradiction rules out every nonzero vector. -/
theorem bell_contradiction_iff_zero (ψ : Register 2 → ℂ) :
    Tableau.Holds bellContradiction ψ ↔ ψ = 0 := by
  rw [normalize_outputRows_holds, bell_contradiction_normalized]
  exact hasScalarContradiction_iff_zero (by decide +kernel) ψ

/-- Oppositely signed duplicate generators retain a contradictory identity too. -/
def duplicateOpposite : Tableau 1 2 := ![⟨0, ![.x]⟩, ⟨2, ![.x]⟩]

theorem duplicate_opposite_normalized :
    (normalize duplicateOpposite).outputRows = [⟨0, ![.x]⟩, ⟨2, ![.i]⟩] := by
  have hs : (normalize duplicateOpposite).nonPivotIndices = [(1 : Fin 2)] := by decide +kernel
  rw [(normalize duplicateOpposite).outputRows_of_nonPivot_singleton 1 hs]
  apply PhasedPauli.rows_eq_of_codes_eq
  decide +kernel

/-- This concrete Bell run passes the separately checked first-wire shape condition. -/
theorem bell_shape_checked : checkFirstWire bellRedundant (normalize bellRedundant) = true := by
  decide +kernel

theorem bell_checked_some :
    normalizeChecked bellRedundant = some (normalize bellRedundant) := by
  simp only [normalizeChecked, bell_shape_checked, ↓reduceIte]

/-- Accepted shape certificates carry both semantic equivalence and their checked shape. -/
theorem bell_checked_sound :
    Tableau.Equivalent bellRedundant (normalize bellRedundant).tableau ∧
      FirstWireForm bellRedundant (normalize bellRedundant) :=
  normalizeChecked_sound bell_checked_some

/-- Propagate all initial Z generators through the actual existing GHZ preparation circuit. -/
def ghzForward? (n : Nat) : Option (List (Symbolic.Assertion n)) :=
  (List.finRange n).mapM fun q =>
    Symbolic.forward (SQIR.Examples.GHZ.circuit n n (Nat.le_refl n)) (Symbolic.Assertion.atom q .z)

/-- Decode and normalize the actual symbolic GHZ outputs through the checked client boundary. -/
def ghzPipeline? (n : Nat) : Option (List (PhasedPauli n)) :=
  (ghzForward? n).bind normalizeAssertions?

/-- Source-normalized GHZ generators: global X followed by the Z0-Zq star. -/
def ghzStarRow {n : Nat} (q : Fin n) : PhasedPauli n :=
  ⟨0, if q.val = 0 then fun _ => .x else
    fun r => if r.val = 0 ∨ r = q then .z else .i⟩

/-- The complete star-generator row list, in source pivot order. -/
def ghzStarRows (n : Nat) : List (PhasedPauli n) := List.ofFn (fun q => ghzStarRow q)

/-- The phase-zero rows computed by the existing symbolic GHZ examples. -/
def ghzForwardRows (n : Nat) : List (PhasedPauli n) :=
  List.ofFn fun q => ⟨0, Symbolic.Examples.ghzGenerator q⟩

private theorem ghzForwardRows_toAssertions (n : Nat) :
    (ghzForwardRows n).map PhasedPauli.toAssertion =
      List.ofFn (fun q : Fin n => Symbolic.Assertion.singleWord (Symbolic.Examples.ghzGenerator q)) := by
  simp [ghzForwardRows, Function.comp_def, PhasedPauli.toAssertion, Symbolic.Assertion.singleWord]

private theorem ghz_decode (n : Nat) :
    decodeAssertions? (List.ofFn fun q : Fin n =>
      Symbolic.Assertion.singleWord (Symbolic.Examples.ghzGenerator q)) =
      some (ghzForwardRows n) := by
  rw [← ghzForwardRows_toAssertions]
  exact decode_rows _

/-- Existing checked three-qubit propagation supplies the normalizer's actual input. -/
theorem ghz3_forward :
    ghzForward? 3 = some (List.ofFn fun q : Fin 3 =>
      Symbolic.Assertion.singleWord (Symbolic.Examples.ghzGenerator q)) := by
  simp only [ghzForward?, Symbolic.Examples.ghz3_computed]
  simpa only [List.ofFn_eq_map, pure] using
    (List.mapM_pure (m := Option) (l := List.finRange 3)
      (f := fun q => Symbolic.Assertion.singleWord (Symbolic.Examples.ghzGenerator q)))

/-- Three-qubit source normalization changes the adjacent-Z basis into the Z0-Zq star. -/
theorem ghz3_rows_normalized :
    normalizeAssertions? (List.ofFn fun q : Fin 3 =>
      Symbolic.Assertion.singleWord (Symbolic.Examples.ghzGenerator q)) =
      some (ghzStarRows 3) := by
  unfold normalizeAssertions?
  rw [ghz_decode]
  simp only [Option.map_some, Option.some.injEq]
  have hs : (normalize (Tableau.ofList (ghzForwardRows 3))).nonPivotIndices = [] := by
    decide +kernel
  rw [(normalize (Tableau.ofList (ghzForwardRows 3))).outputRows_of_nonPivot_nil hs]
  apply PhasedPauli.rows_eq_of_codes_eq
  decide +kernel

/-- The complete actual three-qubit forward/decode/normalize pipeline. -/
theorem ghz3_normalized : ghzPipeline? 3 = some (ghzStarRows 3) := by
  rw [ghzPipeline?, ghz3_forward]
  exact ghz3_rows_normalized

/-- Reuse the existing kernel-checked twelve-qubit propagation before normalizing its rows. -/
theorem ghz12_forward :
    ghzForward? 12 = some (List.ofFn fun q : Fin 12 =>
      Symbolic.Assertion.singleWord (Symbolic.Examples.ghzGenerator q)) := by
  simp only [ghzForward?, Symbolic.Examples.ghz12_computed]
  simpa only [List.ofFn_eq_map, pure] using
    (List.mapM_pure (m := Option) (l := List.finRange 12)
      (f := fun q => Symbolic.Assertion.singleWord (Symbolic.Examples.ghzGenerator q)))

/-- All twelve phase-aware rows normalize exactly, without a dense matrix computation. -/
theorem ghz12_rows_normalized :
    normalizeAssertions? (List.ofFn fun q : Fin 12 =>
      Symbolic.Assertion.singleWord (Symbolic.Examples.ghzGenerator q)) =
      some (ghzStarRows 12) := by
  unfold normalizeAssertions?
  rw [ghz_decode]
  simp only [Option.map_some, Option.some.injEq]
  have hs : (normalize (Tableau.ofList (ghzForwardRows 12))).nonPivotIndices = [] := by
    decide +kernel
  rw [(normalize (Tableau.ofList (ghzForwardRows 12))).outputRows_of_nonPivot_nil hs]
  apply PhasedPauli.rows_eq_of_codes_eq
  decide +kernel

/-- The complete actual twelve-qubit forward/decode/normalize pipeline. -/
theorem ghz12_normalized : ghzPipeline? 12 = some (ghzStarRows 12) := by
  rw [ghzPipeline?, ghz12_forward]
  exact ghz12_rows_normalized

/-- The actual prepared GHZ vector satisfies every normalized star generator. -/
theorem ghz12_state_satisfies_all :
    SatisfiesAll ((ghzStarRows 12).map PhasedPauli.matrix) (SQIR.Examples.GHZ.state 12 12) := by
  apply (normalizeAssertions_sound ghz12_rows_normalized _).mp
  intro A hA
  rcases List.mem_map.mp hA with ⟨a, ha, rfl⟩
  rcases List.mem_ofFn.mp ha with ⟨q, rfl⟩
  simpa only [Symbolic.Assertion.denote_singleWord] using
    Symbolic.Examples.ghz12_state_satisfies q

/-- The T image of X is a genuine two-term assertion and is rejected by the row-only client. -/
theorem t_multiterm_boundary_rejected :
    (Symbolic.forward [Gate.T (0 : Fin 1)] (Symbolic.Assertion.atom 0 .x)).bind
      (fun a => normalizeAssertions? [a]) = none := by
  decide +kernel

/-- Two T gates produce a single Y row, accepted by the same checked client boundary. -/
theorem t_squared_boundary_accepted :
    (Symbolic.forward (Symbolic.Examples.tPower 2) (Symbolic.Assertion.atom 0 .x)).bind
      (fun a => normalizeAssertions? [a]) = some [⟨0, ![.y]⟩] := by
  rw [Symbolic.Examples.t_squared_computed]
  change normalizeAssertions? [Symbolic.Assertion.atom (0 : Fin 1) .y] = some [⟨0, ![.y]⟩]
  rw [← PhasedPauli.toAssertion_atom]
  unfold normalizeAssertions?
  rw [show decodeAssertions? [(PhasedPauli.atom (0 : Fin 1) .y).toAssertion] =
      some [PhasedPauli.atom 0 .y] from by
        simpa only [List.map_cons, List.map_nil] using
          decode_rows [PhasedPauli.atom (0 : Fin 1) .y]]
  simp only [Option.map_some, Option.some.injEq]
  have hs : (normalize (Tableau.ofList [PhasedPauli.atom (0 : Fin 1) .y])).nonPivotIndices = [] := by
    decide +kernel
  rw [(normalize (Tableau.ofList [PhasedPauli.atom (0 : Fin 1) .y])).outputRows_of_nonPivot_nil hs]
  apply PhasedPauli.rows_eq_of_codes_eq
  decide +kernel

end HeisenbergLogic.Stabilizer.Examples
