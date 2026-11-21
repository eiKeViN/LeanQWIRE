import SQIR.Frontend
import VOQC
import Lean.Data.Json.Basic

/-! Export actual checked input and optimizer output for independent numerical validation. -/

open SQIR Lean

def gateJson : RawGate → Json
  | .h q => Json.arr #[toJson "h", toJson q]
  | .x q => Json.arr #[toJson "x", toJson q]
  | .z q => Json.arr #[toJson "z", toJson q]
  | .cx c t => Json.arr #[toJson "cx", toJson c, toJson t]

def circuitJson (c : RawCircuit) : Json := Json.arr (c.map gateJson).toArray

def fixtureJson (n : Nat) (raw : RawCircuit) : IO Json := do
  match RawCircuit.check n raw with
  | none => throw (IO.userError "Generated an invalid input fixture")
  | some c =>
    pure (Json.mkObj [("width", toJson n), ("input", circuitJson raw),
      ("output", circuitJson (VOQC.cancel c).erase)])

def alphabet (n : Nat) : List RawGate :=
  (List.range n).flatMap (fun q => [.h q, .x q, .z q]) ++
    (List.range n).flatMap (fun c =>
      ((List.range n).filter (· != c)).map (RawGate.cx c))

def words (alphabet : List RawGate) : Nat → List RawCircuit
  | 0 => [[]]
  | k + 1 => alphabet.flatMap (fun g => (words alphabet k).map (g :: ·))

def main (args : List String) : IO Unit := do
  let path ← match args with
    | [path] => pure (System.FilePath.mk path)
    | _ => throw (IO.userError "Usage: lake env lean --run scripts/ExportSQIRFixtures.lean OUTPUT.json")
  let mut fixtures : Array Json := #[]
  -- Exhaust all circuits of length at most four on two qubits.
  for k in List.range 5 do
    for raw in words (alphabet 2) k do
      fixtures := fixtures.push (← fixtureJson 2 raw)
  -- Include separated multiwire CNOTs, cascading cancellation, and register-width edge cases.
  for (n, raw) in [(0, []), (1, [.h 0, .x 0, .x 0, .h 0]),
      (4, [.cx 0 3, .h 1, .z 2, .cx 0 3]),
      (4, [.h 0, .x 1, .z 2, .h 0, .x 1, .z 2,
        .cx 0 3, .h 1, .z 2, .cx 0 3, .h 1, .z 2])] do
    fixtures := fixtures.push (← fixtureJson n raw)
  IO.FS.writeFile path (Json.arr fixtures).compress
  IO.println s!"Wrote {fixtures.size} actual checked optimizer fixtures"
