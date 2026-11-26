/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HeisenbergLogic.Measurement.Examples
public meta import HeisenbergLogic.Measurement.Classical
public meta import HeisenbergLogic.Measurement.Program
public meta import HeisenbergLogic.Measurement.Update
public meta import HeisenbergLogic.Measurement.Examples

/-! # Measured Heisenberg branch and classical-feedback regressions

The checks preserve the source's signed-result convention, absent-register semantics,
explicit impossible branches, retained generator constraints and one-way measurement guarantee.
-/

@[expose] public section

namespace HeisenbergLogicTests.Measurement

open HeisenbergLogic HeisenbergLogic.Measurement HeisenbergLogic.Stabilizer

/-- An absent register is not an observed false bit. -/
theorem absent_literals_are_both_false :
    (ClassicalPred.reg 0 true).eval Store.empty = false ∧
      (ClassicalPred.reg 0 false).eval Store.empty = false := by decide +kernel

/-- Negation of a missing equality differs from an equality to false. -/
theorem absent_negation_distinction :
    (ClassicalPred.neg (.reg 0 true)).eval Store.empty = true ∧
      (ClassicalPred.reg 0 false).eval Store.empty = false := by decide +kernel

/-- Writes preserve other absent and present registers. -/
theorem write_preserves_spectators :
    (Store.empty.write 2 false).write 0 true 0 = some true ∧
      (Store.empty.write 2 false).write 0 true 1 = none ∧
      (Store.empty.write 2 false).write 0 true 2 = some false := by decide +kernel

/-- Repeated writes replace the old classical result. -/
theorem overwrite_old_result : (Store.empty.write 0 false).write 0 true 0 = some true := by
  decide +kernel

/-- A freshness premise preserves the actual old classical condition. -/
theorem fresh_condition_preserved (s : Store) (outcome : Bool) :
    (ClassicalPred.reg 3 false).eval (s.write 0 outcome) =
      (ClassicalPred.reg 3 false).eval s :=
  ClassicalPred.eval_write_of_not_mem _ _ _ _ (by decide +kernel)

/-- The same preservation statement is false at an overwritten destination. -/
theorem overwrite_changes_old_condition :
    (ClassicalPred.reg 0 false).eval (Store.empty.write 0 false) = true ∧
      (ClassicalPred.reg 0 false).eval ((Store.empty.write 0 false).write 0 true) = false := by
  decide +kernel

/-- Source true and false record positive and negative Z respectively. -/
theorem measurement_result_signs :
    (resultRow (0 : Fin 1) true).code = (0, [.z]) ∧
      (resultRow (0 : Fin 1) false).code = (2, [.z]) := by decide +kernel

/-- Source true retains computational bit zero in the actual projector semantics. -/
theorem source_true_selects_zero (ψ : SQIR.Register 1 → ℂ) :
    project (0 : Fin 1) true ψ (fun _ => false) = ψ (fun _ => false) ∧
      project (0 : Fin 1) true ψ (fun _ => true) = 0 := by simp [project]

/-- Source false retains computational bit one. -/
theorem source_false_selects_one (ψ : SQIR.Register 1 → ℂ) :
    project (0 : Fin 1) false ψ (fun _ => false) = 0 ∧
      project (0 : Fin 1) false ψ (fun _ => true) = ψ (fun _ => true) := by simp [project]

/-- A zero quantum vector vacuously satisfies an individual false branch assertion. -/
theorem zero_satisfies_false_branch :
    (BranchAssertion.mk .falsity ([] : List (Operator 1))).Holds ⟨Store.empty, 0⟩ :=
  Or.inl rfl

/-- An empty disjunction has no branch witness, even for the zero vector. -/
theorem zero_does_not_satisfy_empty_assertion :
    ¬ Holds ([] : Assertion 1) ⟨Store.empty, 0⟩ := holds_nil _

/-- The actual execution retains both selected outcomes. -/
theorem measurement_trace_order :
    ((Program.measure (0 : Fin 1) 0).trace Store.empty).map
      (fun path => (path.store 0, path.operations.length)) =
      [(some true, 1), (some false, 1)] := by decide +kernel

/-- Measurement's trace records the source signs in the selected-projector operations. -/
theorem measurement_operation_order :
    ((Program.measure (0 : Fin 1) 0).trace Store.empty).map Path.operations =
      [[.project 0 true], [.project 0 false]] := rfl

/-- Repeated measurement retains all four paths, including the incompatible middle pair. -/
theorem repeated_trace_multiplicity :
    ((Examples.repeatedMeasurement 0).trace Store.empty).map
      (fun path => (path.store 0, path.operations.length)) =
      [(some true, 2), (some false, 2), (some true, 2), (some false, 2)] := by decide +kernel

/-- The incompatible second measurement is exactly zero, rather than an omitted path. -/
theorem repeated_opposite_is_zero (ψ : SQIR.Register 1 → ℂ) :
    project (0 : Fin 1) false (project 0 true ψ) = 0 :=
  project_opposite 0 true ψ

/-- The compatible second measurement preserves the unnormalized first branch. -/
theorem repeated_same_is_unchanged (ψ : SQIR.Register 1 → ℂ) :
    project (0 : Fin 1) true (project 0 true ψ) = project 0 true ψ :=
  project_project 0 true ψ

/-- Feedback applies X only to the negative-Z result, after recording that result. -/
theorem reset_operation_order :
    ((Examples.reset (0 : Fin 1) 0).trace Store.empty).map Path.operations =
      [[.project 0 true, .unitary []], [.project 0 false, .unitary [.x 0]]] := rfl

/-- An absent false literal selects the false circuit. -/
theorem absent_false_guard_selects_false_circuit :
    ((Program.ite (.reg 0 false) [.x (0 : Fin 1)] []).trace Store.empty).map Path.operations =
      [[.unitary []]] := rfl

/-- Negating an absent true literal selects the true circuit. -/
theorem absent_negated_guard_selects_true_circuit :
    ((Program.ite (.neg (.reg 0 true)) [.x (0 : Fin 1)] []).trace Store.empty).map
      Path.operations = [[.unitary [.x 0]]] := rfl

/-- Bell measurement keeps the correlated ZZ row and supplies the selected local sign. -/
theorem bell_update_both_signs : ∀ outcome : Bool,
    (update (0 : Fin 2) outcome Examples.bellRows).map PhasedPauli.code =
      [(if outcome then 0 else 2, [.z, .i]), (0, [.z, .z])] := by decide +kernel

/-- Empty generator families still acquire the observed local-Z constraint. -/
theorem empty_generator_update :
    (update (1 : Fin 3) false (Tableau.ofList [])).map PhasedPauli.code =
      [(2, [.i, .z, .i])] := by decide +kernel

/-- A Z pivot is retained; it is not discarded as if it anticommutes with measurement. -/
theorem z_pivot_retained :
    (update (0 : Fin 1) true (Tableau.ofList [⟨2, ![.z]⟩])).map PhasedPauli.code =
      [(0, [.z]), (2, [.z])] := by decide +kernel

/-- An X/Y pivot is removed after it clears every other X/Y row. -/
theorem xy_pivot_removed :
    (update (0 : Fin 1) true (Tableau.ofList [⟨0, ![.x]⟩, ⟨0, ![.y]⟩])).map
      PhasedPauli.code = [(0, [.z]), (1, [.z])] := by decide +kernel

/-- A noncommuting zero-only input may have a nonzero vector satisfying its output rows.
Measurement update guarantees projected satisfaction, not exact image characterization. -/
theorem noncommuting_update_loses_constraint :
    (update (0 : Fin 1) true (Tableau.ofList [⟨0, ![.x]⟩, ⟨0, ![.z]⟩])).map
      PhasedPauli.code = [(0, [.z]), (0, [.z])] := by decide +kernel

/-- Actual Bell branches with unequal results are exact retained zeros. -/
theorem bell_opposite_branches :
    (((CQState.mk Store.empty Examples.bellVector).measure (0 : Fin 2) 0 true).measure 1 1
      false).vector = 0 := Examples.bell_opposite_results_zero _ _ _ _ _ (by decide)

/-- The actual reset's closed universal Hoare judgment includes classical feedback. -/
theorem reset_closed_rule :
    MTriple (Examples.reset (0 : Fin 1) 0) [⟨.truth, []⟩]
      [⟨.truth, [(resultRow 0 true).matrix]⟩] := Examples.reset_rule 0 0

/-- Actual quantum-vector execution is the denotation of every computed ordered trace. -/
theorem actual_reset_trace_denotes (s : CQState 1) :
    (Examples.reset (0 : Fin 1) 0).runState s =
      ((Examples.reset (0 : Fin 1) 0).trace s.store).map (fun path => path.apply s.vector) :=
  Program.runState_eq_trace _ _

def anticommuting : Tableau 1 2 := ![PhasedPauli.atom 0 .x, PhasedPauli.atom 0 .z]

/-- X and Z have only the zero simultaneous fixed vector. -/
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

/-- The actual update drops X and leaves two positive-Z constraints. -/
theorem anticommuting_update_rows :
    update (0 : Fin 1) true anticommuting = [resultRow 0 true, resultRow 0 true] := by
  apply PhasedPauli.rows_eq_of_codes_eq
  decide +kernel

/-- Updated rows can admit a nonzero state outside the projected input space.
This witnesses why the general measurement theorem is a one-way implication. -/
theorem measurement_update_is_not_exact_image :
    ∃ φ : SQIR.Register 1 → ℂ, φ ≠ 0 ∧
      SatisfiesAll ((update (0 : Fin 1) true anticommuting).map PhasedPauli.matrix) φ ∧
      ¬ ∃ ψ, Tableau.Holds anticommuting ψ ∧ project 0 true ψ = φ := by
  let φ := project (0 : Fin 1) true (fun _ => (1 : ℂ))
  have hn : φ ≠ 0 := by
    intro hz
    have h := congrFun hz (fun _ => false)
    simp [φ, project] at h
  refine ⟨φ, hn, ?_, ?_⟩
  · rw [anticommuting_update_rows]
    simp only [List.map_cons, List.map_nil, satisfiesAll_cons, satisfiesAll_nil, and_true]
    exact ⟨resultRow_satisfies 0 true _, resultRow_satisfies 0 true _⟩
  · rintro ⟨ψ, hψ, he⟩
    rw [anticommuting_only_zero ψ hψ, project_zero] at he
    exact hn he.symm

def emptyTableau : Tableau 1 0 := fun r => Fin.elim0 r

/-- Dropping freshness makes the actual measurement Hoare judgment false. -/
theorem freshness_is_required :
    ¬ MTriple (.measure (0 : Fin 1) 0)
      [generatorAssertion (.reg 0 false) emptyTableau]
      (measurementPost (.reg 0 false) 0 0 emptyTableau) := by
  intro h
  let s : CQState 1 := ⟨Store.empty.write 0 false, fun _ => 1⟩
  have hpre : Holds [generatorAssertion (.reg 0 false) emptyTableau] s := by
    apply (holds_singleton _ _).mpr
    apply Or.inr
    constructor
    · simp [generatorAssertion, s]
    · have ht : Tableau.Holds emptyTableau s.vector := fun r => Fin.elim0 r
      exact (Tableau.holds_iff_satisfiesAll emptyTableau s.vector).mp ht
  have hout := h s hpre (s.measure 0 0 true) (by
    change s.measure 0 0 true ∈ [s.measure 0 0 true, s.measure 0 0 false]
    simp)
  have hn : (s.measure (0 : Fin 1) 0 true).vector ≠ 0 := by
    intro hz
    have hzero := congrFun hz (fun _ => false)
    simp [CQState.measure, s] at hzero
  have hbad : ∀ outcome, ¬ (measurementAssertion (.reg 0 false) 0 0 outcome emptyTableau).Holds
      (s.measure 0 0 true) := by
    intro outcome hs
    rcases hs with hz | ⟨hc, _⟩
    · exact hn hz
    · simp [measurementAssertion, ClassicalPred.eval] at hc
  obtain ⟨a, ha, hs⟩ := hout
  simp only [measurementPost, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · exact hbad true hs
  · exact hbad false hs

/-- info: true -/
#guard_msgs in
#eval decide
  (((Examples.repeatedMeasurement 0).trace Store.empty).map
    (fun path => (path.store 0, path.operations.length)) =
      [(some true, 2), (some false, 2), (some true, 2), (some false, 2)])

/-- info: true -/
#guard_msgs in
#eval decide
  ((update (0 : Fin 2) false Examples.bellRows).map PhasedPauli.code =
    [(2, [.z, .i]), (0, [.z, .z])])

end HeisenbergLogicTests.Measurement
