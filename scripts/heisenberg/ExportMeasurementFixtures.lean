import HeisenbergLogic.Measurement.Examples
import Lean

/-! Export actual computed paths/stores and actual phase-aware measurement updates.
Complex vectors are not evaluated here: Program.runState_eq_trace proves the emitted paths
denote the actual vector semantics, and the independent checker constructs full exact matrices.
Input vectors are explicit test inputs for counting retained impossible branches.
-/

open Lean SQIR HeisenbergLogic HeisenbergLogic.Measurement HeisenbergLogic.Stabilizer

private def predicateJson : ClassicalPred → Json
  | .truth => Json.mkObj [("kind", toJson "truth")]
  | .falsity => Json.mkObj [("kind", toJson "falsity")]
  | .reg i b => Json.mkObj [("kind", toJson "reg"), ("register", toJson i), ("value", toJson b)]
  | .neg a => Json.mkObj [("kind", toJson "neg"), ("body", predicateJson a)]
  | .conj a b => Json.mkObj [("kind", toJson "conj"), ("left", predicateJson a),
      ("right", predicateJson b)]
  | .disj a b => Json.mkObj [("kind", toJson "disj"), ("left", predicateJson a),
      ("right", predicateJson b)]

private def gateJson {n : Nat} : Gate n → Json
  | .h q => Json.mkObj [("gate", toJson "h"), ("wire", toJson q.val)]
  | .x q => Json.mkObj [("gate", toJson "x"), ("wire", toJson q.val)]
  | .z q => Json.mkObj [("gate", toJson "z"), ("wire", toJson q.val)]
  | .phase angle q => Json.mkObj [("gate", toJson "phase"), ("wire", toJson q.val),
      ("angle", toJson [angle.num, (angle.den : Int)])]
  | .cx c t _ => Json.mkObj [("gate", toJson "cx"), ("control", toJson c.val),
      ("target", toJson t.val)]

private def circuitJson {n : Nat} (c : Circuit n) : Json := toJson (c.map gateJson)

private def programJson {n : Nat} : Program n → Json
  | .unitary c => Json.mkObj [("kind", toJson "unitary"), ("circuit", circuitJson c)]
  | .measure q i => Json.mkObj [("kind", toJson "measure"), ("wire", toJson q.val),
      ("register", toJson i)]
  | .ite p t f => Json.mkObj [("kind", toJson "ite"), ("test", predicateJson p),
      ("true", circuitJson t), ("false", circuitJson f)]
  | .seq a b => Json.mkObj [("kind", toJson "seq"), ("first", programJson a),
      ("second", programJson b)]

private def operationJson {n : Nat} : Operation n → Json
  | .unitary c => Json.mkObj [("kind", toJson "unitary"), ("circuit", circuitJson c)]
  | .project q result => Json.mkObj [("kind", toJson "project"), ("wire", toJson q.val),
      ("result", toJson result)]

private structure ProgramFixture where
  width : Nat
  name : String
  initialStore : List (Option Bool)
  inputVector : List (Int × Int)
  program : Program width

private def storeOfList (values : List (Option Bool)) : Store :=
  fun i => (values[i]?).join

private def programFixtureJson (f : ProgramFixture) : Json :=
  let paths := f.program.trace (storeOfList f.initialStore)
  Json.mkObj [("name", toJson f.name), ("width", toJson f.width),
    ("initial_store", toJson f.initialStore),
    ("input_vector", toJson (f.inputVector.map fun (a, b) => [a, b])),
    ("program", programJson f.program),
    ("branches", toJson (paths.map fun path => Json.mkObj [
      ("store", toJson ((List.range f.initialStore.length).map path.store)),
      ("operations", toJson (path.operations.map operationJson))]))]

private def programFixtures : List ProgramFixture := [
  ⟨1, "measure_zero", [none], [(1, 0), (0, 0)], .measure 0 0⟩,
  ⟨2, "measure_bell_first", [none], [(1, 0), (0, 0), (0, 0), (1, 0)], .measure 0 0⟩,
  ⟨1, "repeated_measurement", [none], [(1, 0), (1, 0)], Examples.repeatedMeasurement 0⟩,
  ⟨1, "reset_from_one", [none], [(0, 0), (1, 0)], Examples.reset 0 0⟩,
  ⟨1, "absent_false_literal", [none], [(1, 0), (0, 0)], .ite (.reg 0 false) [.x 0] []⟩,
  ⟨1, "absent_negated_true", [none], [(1, 0), (0, 0)], .ite (.neg (.reg 0 true)) [.x 0] []⟩,
  ⟨1, "overwrite_present_result", [some false], [(1, 0), (0, 0)], .measure 0 0⟩,
  ⟨3, "nonadjacent_feedback", [none],
    [(1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0)],
    .seq (.measure 2 0) (.ite (.reg 0 false) [.x 0] [])⟩,
  ⟨3, "conditional_nonadjacent_cnot", [some true],
    [(0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    .ite (.reg 0 true) [.cx 0 2 (by decide)] []⟩,
  ⟨1, "phase_then_measure", [none], [(1, 0), (0, 1)],
    .seq (.unitary [.phase (1/2) 0]) (.measure 0 0)⟩,
  ⟨1, "nested_partial_condition", [none, some false], [(1, 0), (0, 0)],
    .ite (.conj (.reg 1 false) (.neg (.reg 0 false))) [.x 0] []⟩,
  ⟨2, "zero_input_branches", [none], [(0, 0), (0, 0), (0, 0), (0, 0)], .measure 1 0⟩,
  ⟨2, "bell_two_measurements", [none, none], [(1, 0), (0, 0), (0, 0), (1, 0)],
    Examples.bellMeasurements 0 1⟩]

private def pauliLetter : Pauli → Char
  | .i => 'I'
  | .x => 'X'
  | .y => 'Y'
  | .z => 'Z'

private def rowJson {n : Nat} (row : PhasedPauli n) : Json :=
  Json.mkObj [("phase", toJson row.phase.val),
    ("word", toJson (String.ofList (List.ofFn (fun q => pauliLetter (row.word q)))))]

private structure UpdateFixture where
  width : Nat
  name : String
  wire : Fin width
  result : Bool
  rows : List (PhasedPauli width)

private def updateFixtureJson (f : UpdateFixture) : Json :=
  Json.mkObj [("name", toJson f.name), ("width", toJson f.width),
    ("wire", toJson f.wire.val), ("result", toJson f.result),
    ("input", toJson (f.rows.map rowJson)),
    ("output", toJson ((update f.wire f.result (Tableau.ofList f.rows)).map rowJson))]

private def updateFamilies : List (Bool → UpdateFixture) := [
  (fun b => ⟨2, s!"bell_first_{b}", 0, b, [⟨0, ![.x, .x]⟩, ⟨0, ![.z, .z]⟩]⟩),
  (fun b => ⟨2, s!"bell_last_{b}", 1, b, [⟨0, ![.x, .x]⟩, ⟨0, ![.z, .z]⟩]⟩),
  (fun b => ⟨1, s!"noncommuting_{b}", 0, b, [⟨0, ![.x]⟩, ⟨0, ![.z]⟩]⟩),
  (fun b => ⟨1, s!"imaginary_phase_{b}", 0, b, [⟨1, ![.y]⟩, ⟨0, ![.x]⟩]⟩),
  (fun b => ⟨3, s!"empty_family_middle_{b}", 1, b, []⟩),
  (fun b => ⟨1, s!"negative_z_{b}", 0, b, [⟨2, ![.z]⟩]⟩),
  (fun b => ⟨3, s!"z_spectators_middle_{b}", 1, b,
    [⟨0, ![.z, .z, .i]⟩, ⟨0, ![.i, .z, .i]⟩]⟩),
  (fun b => ⟨3, s!"mixed_nonadjacent_{b}", 2, b,
    [⟨0, ![.x, .y, .x]⟩, ⟨0, ![.z, .x, .z]⟩, ⟨2, ![.y, .i, .y]⟩]⟩)]

def main (args : List String) : IO Unit := do
  let output := args.head?.getD "/tmp/heisenberg-measurement.json"
  let updates := updateFamilies.flatMap fun family => [family true, family false]
  let payload := Json.mkObj [("schema_version", toJson (1 : Nat)),
    ("coordinate_order", toJson "bit0=coordinate0"),
    ("result_convention", toJson "true=+Z=P0,false=-Z=P1"),
    ("program_fixtures", toJson (programFixtures.map programFixtureJson)),
    ("update_fixtures", toJson (updates.map updateFixtureJson))]
  IO.FS.writeFile output payload.compress
  IO.println s!"Exported {programFixtures.length} actual program traces and {updates.length} actual measurement updates to {output}"
