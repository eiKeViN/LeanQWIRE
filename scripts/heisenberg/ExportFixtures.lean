import HeisenbergLogic.Symbolic.Propagation
import SQIR.Examples.GHZ
import Lean

/-! Export the actual symbolic forward results, actual input assertions and actual SQIR gate
lists. Every coefficient is encoded by four rational pairs in the basis
`(a+b*sqrt(2))+i*(c+d*sqrt(2))`. No real/complex evaluation or handwritten output is used. -/

open Lean SQIR HeisenbergLogic HeisenbergLogic.Symbolic

private def rationalJson (q : ℚ) : Json := Json.arr #[toJson q.num, toJson q.den]

private def coefficientJson (z : Coeff) : Json :=
  let (a, b, c, d) := Coeff.parts z
  Json.arr #[rationalJson a, rationalJson b, rationalJson c, rationalJson d]

private def pauliLetter : Pauli → Char
  | .i => 'I'
  | .x => 'X'
  | .y => 'Y'
  | .z => 'Z'

private def pauliName : Pauli → String
  | .i => "i"
  | .x => "x"
  | .y => "y"
  | .z => "z"

private def wordJson {n : Nat} (word : PauliString n) : Json :=
  toJson (String.ofList (List.ofFn (fun q => pauliLetter (word q))))

private def assertionJson {n : Nat} (a : Assertion n) : Json :=
  Json.arr (a.toArray.map fun (c, w) =>
    Json.mkObj [("coefficient", coefficientJson c), ("word", wordJson w)])

private def gateJson {n : Nat} : Gate n → Json
  | .h q => Json.arr #[toJson "h", toJson q.val]
  | .x q => Json.arr #[toJson "x", toJson q.val]
  | .z q => Json.arr #[toJson "z", toJson q.val]
  | .phase a q => Json.arr #[toJson "phase", toJson q.val, rationalJson a]
  | .cx c t _ => Json.arr #[toJson "cx", toJson c.val, toJson t.val]

private structure Fixture where
  width : Nat
  name : String
  circuit : Circuit width
  input : Assertion width
  expectedAccepted : Bool := true

private def fixtureJson (f : Fixture) : IO Json := do
  let result := forward f.circuit f.input
  unless result.isSome == f.expectedAccepted do
    throw (IO.userError s!"Unexpected forward acceptance in {f.name}")
  pure (Json.mkObj [("width", toJson f.width), ("name", toJson f.name),
    ("gates", Json.arr (f.circuit.toArray.map gateJson)),
    ("input", assertionJson f.input), ("accepted", toJson result.isSome),
    ("expected_accepted", toJson f.expectedAccepted),
    ("output", result.elim Json.null assertionJson)])

private def unaryCases (n : Nat) (q : Fin n) (casePrefix : String) : List Fixture :=
  let gates : List (String × Gate n) :=
    [("h", .h q), ("s", .S q), ("t", .T q), ("x", .x q), ("z", .z q),
      ("phase_zero", .phase 0 q), ("phase_one", .phase 1 q)]
  gates.flatMap fun (name, gate) =>
    ([.i, .x, .y, .z] : List Pauli).map fun p =>
      ⟨n, s!"{casePrefix}{name}_{pauliName p}",
        [gate], Assertion.atom q p, true⟩

private def cnotCases (n : Nat) (c t : Fin n) (hct : c ≠ t) : List Fixture :=
  ([.i, .x, .y, .z] : List Pauli).flatMap fun p =>
    ([.i, .x, .y, .z] : List Pauli).map fun q =>
      let word := Function.update (PauliString.single c p) t q
      ⟨n, s!"cx_{n}_{c.val}_{t.val}_{pauliLetter p}{pauliLetter q}",
        [.cx c t hct], Assertion.singleWord word, true⟩

private def ghzCases (n : Nat) : List Fixture :=
  (List.finRange n).map fun q =>
    ⟨n, s!"ghz_{n}_z_{q.val}", SQIR.Examples.GHZ.circuit n n (Nat.le_refl n),
      Assertion.atom q .z, true⟩

private def tRepeatCases : List Fixture :=
  (List.range 8).map fun k =>
    ⟨1, s!"t_repeat_{k + 1}", List.replicate (k + 1) (Gate.T 0),
      Assertion.atom 0 .x, true⟩

private def mixedCases : List Fixture := [
  ⟨1, "complex_scalar", [.h 0, .T 0],
    Assertion.scale Coeff.i (Assertion.atom 0 .z), true⟩,
  ⟨2, "all_coefficient_parts", [.h 0, .T 1, .cx 1 0 (by decide), .S 0],
    Assertion.scale (Coeff.ofParts (1/3) (1/5) (-(2/7)) (3/11))
      (Assertion.singleWord (![.y, .z] : PauliString 2)), true⟩,
  ⟨4, "mixed_t_cnot", [.h 0, .T 1, .cx 1 3 (by decide), .S 0, .h 3,
      .cx 3 2 (by decide), .T 3, .x 1],
    Assertion.add
      (Assertion.scale (Coeff.ofParts (2/3) 0 (1/7) 0)
        (Assertion.singleWord (![.y, .x, .z, .i] : PauliString 4)))
      (Assertion.scale (Coeff.ofParts 0 (-(1/2)) 0 (1/3))
        (Assertion.singleWord (![.z, .y, .i, .x] : PauliString 4))), true⟩,
  ⟨1, "cancelled_input", [.T 0],
    Assertion.add (Assertion.atom 0 .y) (Assertion.scale (-1) (Assertion.atom 0 .y)), true⟩,
  ⟨2, "zero_assertion", [.h 0, .T 1, .cx 0 1 (by decide)], Assertion.zero, true⟩,
  ⟨0, "vacuum_identity", [], Assertion.one, true⟩,
  ⟨1, "reject_phase_third", [.phase (1/3) 0], Assertion.atom 0 .x, false⟩,
  ⟨1, "reject_unsupported_tail_zero", [.h 0, .phase (1/3) 0], Assertion.zero, false⟩,
  ⟨1, "reject_unsupported_prefix", [.phase (1/3) 0, .T 0], Assertion.one, false⟩]

private def fixtures : List Fixture :=
  unaryCases 1 0 "" ++ unaryCases 3 2 "spectator_" ++
    cnotCases 2 0 1 (by decide) ++ cnotCases 2 1 0 (by decide) ++
    cnotCases 4 0 3 (by decide) ++ cnotCases 4 3 0 (by decide) ++
    ghzCases 2 ++ ghzCases 3 ++ ghzCases 4 ++ tRepeatCases ++ mixedCases

def main (args : List String) : IO Unit := do
  let output := args.head?.getD "/tmp/heisenberg-fixtures.json"
  let results ← fixtures.mapM fixtureJson
  let payload := Json.mkObj [("schema_version", toJson (1 : Nat)),
    ("coefficient_basis", toJson "(a+b*sqrt(2))+i*(c+d*sqrt(2))"),
    ("coordinate_order", toJson "bit0=coordinate0"),
    ("fixtures", Json.arr results.toArray)]
  IO.FS.writeFile output payload.compress
  IO.println s!"Exported {results.length} actual Heisenberg forward results to {output}"
