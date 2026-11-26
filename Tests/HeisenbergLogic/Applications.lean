/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HeisenbergLogic.Applications.GraphStates
public import HeisenbergLogic.Applications.Encoders
public import HeisenbergLogic.Applications.CodeSpecifications
public import HeisenbergLogic.Applications.SourceShor
public import HeisenbergLogic.Applications.Toffoli
public meta import HeisenbergLogic.Applications.EncodingCircuits
public meta import HeisenbergLogic.Applications.GraphStates
public meta import HeisenbergLogic.Applications.Toffoli

/-! # Source graph, non-Clifford and code-encoder regressions

The closed production certificates exercise the actual symbolic transformer. This suite
adds source-sign, spectator, alias and interface regressions without reevaluating large
certificates wholesale in every downstream module.
-/

@[expose] public section

namespace HeisenbergLogicTests.Applications

open HeisenbergLogic HeisenbergLogic.Applications HeisenbergLogic.Stabilizer

/-- CZ's YX image retains its negative sign rather than quotienting Pauli phases. -/
theorem controlledZ_yx_sign :
    (controlledZImage .y .x).code = (2, [.x, .y]) := by decide +kernel

/-- The entire controlled-Z table is certified by the actual forward computation. -/
theorem all_controlledZ_inputs (p q : Pauli) :
    Automation.forwardRows (controlledZ (0 : Fin 2) 1 (by decide))
      [⟨0, ![p, q]⟩] = some [controlledZImage p q] := controlledZ_computed p q

/-- The path's central vertex sees both neighboring Z factors. -/
theorem path_middle_generator : (graphGenerator path3Edges 1).code =
    (0, [.z, .x, .z]) := by decide +kernel

/-- A nonincident edge leaves a graph spectator's local X assertion untouched. -/
theorem triangle_spectator_generator : (graphGenerator triangleInTenEdges 7).code =
    (0, [.i,.i,.i,.i,.i,.i,.i,.x,.i,.i]) := by decide +kernel

/-- Graph edge multiplicity is parity-sensitive: duplicate CZs do not add a Z factor. -/
theorem repeated_edge_cancels :
    (graphGenerator ([⟨((0 : Fin 2), 1), by decide⟩,
      ⟨((0 : Fin 2), 1), by decide⟩] : List (Edge 2)) 0).code = (0, [.x,.i]) := by
  decide +kernel

/-- The empty edge list is the actual empty circuit. -/
theorem empty_graph_circuit : graphCircuit ([] : List (Edge 3)) = [] := rfl

/-- The seven data-wire Steane encoder has the source's fourteen actual gates. -/
theorem steane_gate_count : steane7Encoder.length = 14 := by decide +kernel

/-- Embedding the encoder with an ancilla retains the same gate count. -/
theorem steane_ancilla_gate_count : (steaneEncoder (Fin.castAddEmb 1)).length = 14 := by
  decide +kernel

/-- The named Shor client is connected to the existing structural encoder operator. -/
theorem shor_reuses_existing_encoder :
    shor9Encoder.matrix = SQIR.Examples.NineQubitCode.encode.matrix := shor9Encoder_matrix

/-- The literal source schedule is connected to that same existing encoder operator. -/
theorem source_shor_reuses_existing_encoder :
    sourceShor9Encoder.matrix = SQIR.Examples.NineQubitCode.encode.matrix :=
  sourceShor9Encoder_matrix.trans shor9Encoder_matrix

/-- Both source-order code specifications hold for every satisfying initial vector. -/
theorem source_shor_code_specification (b : Bool) :
    TripleAll sourceShor9Encoder ((initialRows 9 b).map PhasedPauli.matrix)
      ((shor9CodeRows b).map PhasedPauli.matrix) := sourceShor9_code_triple b

/-- Both Shor logical input bases have actual closed output-generator certificates. -/
theorem shor_both_input_certificates (b : Bool) :
    Automation.forwardRows shor9Encoder (initialRows 9 b) = some (shor9Rows b) :=
  shor9_computed b

/-- Both Steane logical input bases have the corresponding certificates. -/
theorem steane_both_input_certificates (b : Bool) :
    Automation.forwardRows steane7Encoder (initialRows 7 b) = some (steane7Rows b) :=
  steane7_computed b

/-- The computed Shor rows establish the conventional code and logical generators. -/
theorem shor_conventional_specification (b : Bool) :
    TripleAll shor9Encoder ((initialRows 9 b).map PhasedPauli.matrix)
      ((shor9CodeRows b).map PhasedPauli.matrix) := shor9_code_triple b

/-- The Steane client likewise exports the conventional generator representation. -/
theorem steane_conventional_specification (b : Bool) :
    TripleAll steane7Encoder ((initialRows 7 b).map PhasedPauli.matrix)
      ((steane7CodeRows b).map PhasedPauli.matrix) := steane7_code_triple b

/-- Both directions of the source Shor generator representation preserve every input. -/
theorem shor_generator_representations_equiv (b : Bool) (ψ : SQIR.Register 9 → ℂ) :
    SatisfiesAll ((shor9Rows b).map PhasedPauli.matrix) ψ ↔
      SatisfiesAll ((shor9CodeRows b).map PhasedPauli.matrix) ψ := shor9_code_equiv b ψ

/-- The corresponding Steane representation equivalence is also exported as a closed fact. -/
theorem steane_generator_representations_equiv (b : Bool) (ψ : SQIR.Register 7 → ℂ) :
    SatisfiesAll ((steane7Rows b).map PhasedPauli.matrix) ψ ↔
      SatisfiesAll ((steane7CodeRows b).map PhasedPauli.matrix) ψ := steane7_code_equiv b ψ

/-- Expanding inverse T preserves exact amplitudes and uses three supported leaves. -/
theorem inverse_t_alias_length : (inverseTAlias (0 : Fin 3)).length = 3 := rfl

/-- All six non-Clifford generator outputs use the order-independent exact checker. -/
theorem toffoli_all_input_certificates (q : Fin 3) (b : Bool) :
    Symbolic.Equality.checkForward toffoli (Symbolic.Assertion.atom q (if b then .x else .z))
      (toffoliImage q b) = true := toffoli_checked q b

/-- The target Z image is a four-term additive assertion, not a single phased row. -/
theorem toffoli_target_z_is_additive :
    (toffoliImage (2 : Fin 3) false).length = 4 ∧
      PhasedPauli.ofAssertion? (toffoliImage 2 false) = none := by decide +kernel

/-- The target X image remains an exact local Pauli assertion. -/
theorem toffoli_target_x_is_fixed :
    toffoliImage (2 : Fin 3) true = Symbolic.Assertion.atom 2 .x := rfl

/-- info: true -/
#guard_msgs in
#eval decide ((graphGenerator path3Edges 1).code = (0, [.z, .x, .z]))

end HeisenbergLogicTests.Applications
