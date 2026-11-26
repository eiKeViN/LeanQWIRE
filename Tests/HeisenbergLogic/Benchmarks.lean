/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HeisenbergLogic.Applications.Benchmarks
public meta import HeisenbergLogic.Applications.Benchmarks
public meta import HeisenbergLogic.Applications.GraphStates
public meta import HeisenbergLogic.Applications.Basic
public meta import HeisenbergLogic.Automation.Generators
public meta import HeisenbergLogic.Symbolic.Propagation
public meta import HeisenbergLogic.Symbolic.Assertion
public meta import HeisenbergLogic.Symbolic.Examples
public meta import HeisenbergLogic.Stabilizer.Row

/-! # Benchmark checkers and exact collector compatibility

Small closed cases exercise the actual executable checkers. Large source-sized cases are
executed by the separate runner, with the same universal certificate-soundness theorem.
-/

@[expose] public section

namespace HeisenbergLogicTests.Benchmarks

open HeisenbergLogic HeisenbergLogic.Symbolic HeisenbergLogic.Applications.Benchmarks

/-- Cache materialization retains the full exact coefficient and word. -/
theorem materialized_term_exact (c : Coeff) (w : PauliString 12) :
    Assertion.materializeTermFast (c, w) = (c, w) := Assertion.materializeTermFast_eq _

/-- Duplicate words still cancel and are removed by the original collection rule. -/
theorem cached_collector_cancellation :
    Assertion.collectFastImpl ([(1, fun _ : Fin 1 => Pauli.x),
      (-1, fun _ : Fin 1 => Pauli.x)] : Assertion 1) = [] := by
  rw [Assertion.collectFastImpl_eq_collectTerms]
  decide +kernel

/-- Cancelling and later reinserting a word retains the original surviving-first order. -/
theorem cached_collector_reinsertion :
    assertionCodes (Assertion.collectFastImpl ([(1, fun _ : Fin 1 => Pauli.x),
      (-1, fun _ : Fin 1 => Pauli.x), (1, fun _ : Fin 1 => Pauli.y),
      (1, fun _ : Fin 1 => Pauli.x)] : Assertion 1)) =
      [(1, [.y]), (1, [.x])] := by
  rw [Assertion.collectFastImpl_eq_collectTerms]
  decide +kernel

theorem small_ghz_benchmark : ghzCheck 3 = true := by
  have h : HeisenbergLogic.Automation.forwardRows (ghzCircuit 3) (ghzInput 3) =
      some (ghzOutput 3) := by
    apply HeisenbergLogic.Applications.forwardRows_eq_of_forall₂
    repeat' first | apply List.Forall₂.cons | exact List.Forall₂.nil
    all_goals rw [forward_eq_reference]; decide +kernel
  simp only [ghzCheck, rowsCheck, h, Option.map_some, decide_true]
theorem repeated_t_benchmark : repeatedTCheck 2 = true := by
  simp only [repeatedTCheck, assertionCheck, forward_eq_reference]
  decide +kernel
theorem parallel_t_benchmark : parallelTCheck 2 = true := by
  simp only [parallelTCheck, assertionCheck, forward_eq_reference]
  decide +kernel
theorem small_graph_benchmark : graphCheck 3 3 = true := by
  have h : HeisenbergLogic.Automation.forwardRows
      (HeisenbergLogic.Applications.graphCircuit (completeEdges 3 3))
      (HeisenbergLogic.Applications.graphInitialRows 3) =
      some (HeisenbergLogic.Applications.graphRows (completeEdges 3 3)) := by
    apply HeisenbergLogic.Applications.forwardRows_eq_of_forall₂
    repeat' first | apply List.Forall₂.cons | exact List.Forall₂.nil
    all_goals rw [forward_eq_reference]; decide +kernel
  simp only [graphCheck, rowsCheck, h, Option.map_some, decide_true]

/-- The runtime corpus includes every fixed benchmark size in the five upstream files. -/
theorem source_case_counts :
    ghzWidths.length = 6 ∧ repeatedTCounts.length = 7 ∧ parallelTCounts.length = 6 ∧
      graphVertexCounts.length = 6 ∧ graphRegisterWidths.length = 6 := by decide +kernel

theorem benchmark_certificate_operator_sound {c : SQIR.Circuit n} {a b : Assertion n}
    (h : assertionCheck c a b = true) : Intertwines c a.denote b.denote :=
  assertionCheck_sound h

/-- Source maximum GHZ width has a closed actual-output existence certificate. -/
theorem ghz_thirty_computed :
    ∃ bs, List.Forall₂ (fun a b => forward (ghzCircuit 30) a = some b)
      ((ghzInput 30).map HeisenbergLogic.Stabilizer.PhasedPauli.toAssertion) bs ∧
      TripleAll (ghzCircuit 30)
        ((ghzInput 30).map HeisenbergLogic.Stabilizer.PhasedPauli.matrix)
        (bs.map Assertion.denote) := ghz_computed_exists 30

/-- Source maximum repeated-T count has an actual computed postcondition and matrix proof. -/
theorem repeated_t_350_computed :
    ∃ b, forward (Examples.tPower 350) (Assertion.atom 0 .x) = some b ∧
      Intertwines (Examples.tPower 350) (Assertion.atom 0 .x).denote b.denote :=
  repeatedT_computed_exists 350

/-- All twelve T gates get a closed placeholder certificate without a 4096-term reduction. -/
theorem parallel_t_twelve_computed :
    ∃ b, forward (parallelTCircuit 12) parallelTInput = some b ∧
      Intertwines (parallelTCircuit 12) parallelTInput.denote b.denote :=
  parallelT_computed_exists 12

/-- info: true -/
#guard_msgs in
#eval ghzCheck 5

/-- info: true -/
#guard_msgs in
#eval parallelTCheck 7

end HeisenbergLogicTests.Benchmarks
