import SQIR.Syntax.Frontend
import VOQC
import Lean.Data.Json.Basic

/-! Export actual checked input and optimizer output for independent numerical validation. -/

open SQIR Lean

def gateJson : RawGate → Json
  | .h q => Json.arr #[toJson "h", toJson q]
  | .x q => Json.arr #[toJson "x", toJson q]
  | .z q => Json.arr #[toJson "z", toJson q]
  | .phase a q => Json.arr #[toJson "p", toJson a.num, toJson a.den, toJson q]
  | .cx c t => Json.arr #[toJson "cx", toJson c, toJson t]

def circuitJson (c : RawCircuit) : Json := Json.arr (c.map gateJson).toArray

def fixtureJson (n : Nat) (raw : RawCircuit) : IO Json := do
  match RawCircuit.check n raw with
  | none => throw (IO.userError "Generated an invalid input fixture")
  | some c =>
    pure (Json.mkObj [("width", toJson n), ("input", circuitJson raw),
      ("output", circuitJson (VOQC.cancelGates c).erase)])

def alphabet (n : Nat) : List RawGate :=
  (List.range n).flatMap (fun q => [.h q, .x q, .z q]) ++
    (List.range n).flatMap (fun c =>
      ((List.range n).filter (· != c)).map (RawGate.cx c))

def words (alphabet : List RawGate) : Nat → List RawCircuit
  | 0 => [[]]
  | k + 1 => alphabet.flatMap (fun g => (words alphabet k).map (g :: ·))

def phaseAlphabet (n : Nat) : List RawGate :=
  alphabet n ++ (List.range n).flatMap (fun q =>
    ([0, 1 / 4, -(1 / 4), 1 / 2, 1, 2, 9 / 4] : List ℚ).map (RawGate.phase · q))

/-- A deterministic mixed-register stress input, independent of the optimizer implementation. -/
def mixedFixture (seed : Nat) : RawCircuit :=
  let gates := (phaseAlphabet 4).toArray
  (List.range 48).map (fun k =>
    gates[(seed * 1664525 + k * 1013904223 + k * k * 97) % gates.size]?.getD (.h 0))

def main (args : List String) : IO Unit := do
  let path ← match args with
    | [path] => pure (System.FilePath.mk path)
    | _ => throw (IO.userError "Usage: lake env lean --run scripts/voqc/ExportCancellationFixtures.lean OUTPUT.json")
  let mut fixtures : Array Json := #[]
  -- Exhaust all circuits of length at most four on two qubits.
  for k in List.range 5 do
    for raw in words (alphabet 2) k do
      fixtures := fixtures.push (← fixtureJson 2 raw)
  -- Exhaust short programs with negative, zero, Clifford, T, and periodic phase parameters.
  for k in List.range 4 do
    for raw in words (phaseAlphabet 2) k do
      fixtures := fixtures.push (← fixtureJson 2 raw)
  -- Include separated multiwire CNOTs, cascading cancellation, and register-width edge cases.
  for (n, raw) in [(0, []), (1, [.h 0, .x 0, .x 0, .h 0]),
      (4, [.cx 0 3, .h 1, .z 2, .cx 0 3]),
      (4, [.h 0, .x 1, .z 2, .h 0, .x 1, .z 2,
        .cx 0 3, .h 1, .z 2, .cx 0 3, .h 1, .z 2])] do
    fixtures := fixtures.push (← fixtureJson n raw)
  -- Literal witnesses of all nine source propagation families, plus overlap barriers.
  for raw in ([
      [.phase (1 / 4) 1, .h 1, .cx 0 1, .h 1, .phase (-(1 / 4)) 1],
      [.phase (1 / 4) 1, .cx 0 1, .phase (1 / 2) 1, .cx 0 1, .phase (-(1 / 4)) 1],
      [.phase (1 / 4) 0, .cx 0 1, .phase (-(1 / 4)) 0],
      [.x 1, .cx 0 1, .x 1],
      [.cx 0 1, .phase (1 / 4) 0, .cx 0 1],
      [.cx 0 2, .cx 1 2, .cx 0 2],
      [.cx 0 1, .cx 0 2, .cx 0 1],
      [.cx 0 1, .h 1, .cx 1 2, .h 1, .cx 0 1],
      [.cx 0 1, .phase (1 / 4) 1, .cx 0 1, .phase (1 / 2) 1, .cx 0 1],
      [.phase (1 / 4) 1, .cx 0 1, .phase (-(1 / 4)) 1],
      [.phase (1 / 4) 0, .h 2, .cx 0 1, .x 2, .phase (-(1 / 4)) 0]
    ] : List RawCircuit) do
    fixtures := fixtures.push (← fixtureJson 3 raw)
  for seed in List.range 128 do
    fixtures := fixtures.push (← fixtureJson 4 (mixedFixture seed))
  IO.FS.writeFile path (Json.arr fixtures).compress
  IO.println s!"Wrote {fixtures.size} actual checked optimizer fixtures"
