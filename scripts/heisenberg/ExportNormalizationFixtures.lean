import HeisenbergLogic.Stabilizer.Normalization
import HeisenbergLogic.Symbolic.Propagation
import SQIR.Examples.GHZ
import Lean

/-! Export actual phase-aware input rows, the actual normalization result and its metadata.
GHZ fixtures consume the existing symbolic forward transformer on the actual SQIR circuit.
No expected normalized row list is supplied by this exporter. -/

open Lean SQIR HeisenbergLogic HeisenbergLogic.Stabilizer

private def pauliLetter : Pauli → Char
  | .i => 'I'
  | .x => 'X'
  | .y => 'Y'
  | .z => 'Z'

private def rowJson {n : Nat} (row : PhasedPauli n) : Json :=
  Json.mkObj [("phase", toJson row.phase.val),
    ("word", toJson (String.ofList (List.ofFn (fun q => pauliLetter (row.word q)))))]

private structure Fixture where
  width : Nat
  name : String
  rows : List (PhasedPauli width)
  origin : String := "explicit_rows"

private def fixtureJson (f : Fixture) : Json :=
  let result := normalize (Tableau.ofList f.rows)
  Json.mkObj [("name", toJson f.name), ("width", toJson f.width),
    ("row_count", toJson f.rows.length), ("origin", toJson f.origin),
    ("input", Json.arr (f.rows.toArray.map rowJson)),
    ("tableau", Json.arr ((Tableau.toList result.tableau).toArray.map rowJson)),
    ("pivots", Json.arr (result.pivots.toArray.map fun (wire, row) =>
      Json.mkObj [("wire", toJson wire.val), ("row", toJson row.val)])),
    ("output_indices", Json.arr (result.outputIndices.toArray.map fun row => toJson row.val)),
    ("output", Json.arr (result.outputRows.toArray.map rowJson))]

private def explicitFixtures : List Fixture := [
  ⟨1, "xy_priority_over_earlier_z", [⟨0, ![.z]⟩, ⟨0, ![.x]⟩], "explicit_rows"⟩,
  ⟨2, "bell_redundant", [⟨0, ![.x, .x]⟩, ⟨0, ![.z, .z]⟩, ⟨2, ![.y, .y]⟩], "explicit_rows"⟩,
  ⟨2, "bell_contradiction", [⟨0, ![.x, .x]⟩, ⟨0, ![.z, .z]⟩, ⟨0, ![.y, .y]⟩], "explicit_rows"⟩,
  ⟨1, "duplicate_positive", [⟨0, ![.x]⟩, ⟨0, ![.x]⟩], "explicit_rows"⟩,
  ⟨1, "duplicate_opposite", [⟨0, ![.x]⟩, ⟨2, ![.x]⟩], "explicit_rows"⟩,
  ⟨1, "imaginary_duplicates", [⟨1, ![.y]⟩, ⟨3, ![.y]⟩], "explicit_rows"⟩,
  ⟨2, "previous_pivot_updated", [⟨0, ![.x, .x]⟩, ⟨0, ![.x, .i]⟩], "explicit_rows"⟩,
  ⟨2, "xy_class_elimination", [⟨0, ![.x, .y]⟩, ⟨0, ![.y, .x]⟩], "explicit_rows"⟩,
  ⟨2, "y_pivot_phase", [⟨0, ![.y, .x]⟩, ⟨0, ![.x, .x]⟩], "explicit_rows"⟩,
  ⟨1, "noncommuting_rows", [⟨0, ![.x]⟩, ⟨0, ![.z]⟩], "explicit_rows"⟩,
  ⟨2, "tail_equal_word_ties", [⟨0, ![.i, .i]⟩, ⟨2, ![.i, .i]⟩, ⟨0, ![.i, .z]⟩, ⟨1, ![.i, .i]⟩], "explicit_rows"⟩,
  ⟨3, "only_second_wire", [⟨0, ![.i, .z, .i]⟩, ⟨2, ![.i, .z, .i]⟩, ⟨0, ![.i, .i, .i]⟩], "explicit_rows"⟩,
  ⟨4, "mixed_four_wire", [⟨1, ![.y, .i, .x, .z]⟩, ⟨3, ![.x, .z, .y, .i]⟩, ⟨2, ![.z, .x, .i, .y]⟩, ⟨0, ![.i, .y, .z, .x]⟩, ⟨0, ![.x, .x, .z, .z]⟩], "explicit_rows"⟩,
  ⟨0, "vacuum_phases", [⟨0, fun _ => .i⟩, ⟨2, fun _ => .i⟩, ⟨1, fun _ => .i⟩], "explicit_rows"⟩,
  ⟨3, "empty_rows", [], "explicit_rows"⟩]

private def ghzFixture (n : Nat) : IO Fixture := do
  let rows ← (List.finRange n).mapM fun q => do
    match Symbolic.forward (SQIR.Examples.GHZ.circuit n n (Nat.le_refl n))
        (Symbolic.Assertion.atom q .z) with
    | none => throw (IO.userError s!"GHZ forward rejected at width {n}, coordinate {q.val}")
    | some assertion =>
      match PhasedPauli.ofAssertion? assertion with
      | none => throw (IO.userError s!"GHZ row decoding rejected at width {n}, coordinate {q.val}")
      | some row => pure row
  pure ⟨n, s!"ghz_{n}_actual_forward", rows, "symbolic_ghz_forward"⟩

def main (args : List String) : IO Unit := do
  let output := args.head?.getD "/tmp/heisenberg-normalization.json"
  let ghz ← ([2, 3, 4] : List Nat).mapM ghzFixture
  let fixtures := explicitFixtures ++ ghz
  let payload := Json.mkObj [("schema_version", toJson (1 : Nat)),
    ("phase_basis", toJson "i^phase"), ("coordinate_order", toJson "bit0=coordinate0"),
    ("fixtures", Json.arr (fixtures.toArray.map fixtureJson))]
  IO.FS.writeFile output payload.compress
  IO.println s!"Exported {fixtures.length} actual phase-aware normalization results to {output}"
