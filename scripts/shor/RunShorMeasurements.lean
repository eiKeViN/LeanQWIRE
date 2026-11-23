import Lean
import SQIR.Shor.Main.Execution

/-! Checked classical runner for measurements returned by an external quantum backend.

Usage: lake env lean --run scripts/shor/RunShorMeasurements.lean N receipts.json [precision]
The file is an array of {"base":a,"sample":y}. Default precision is the verified
computed estimatorWidth N; an override is for experiments and does not inherit
the default-width success lower bound. Factor soundness holds at every precision.
Sampling and hardware/noise conformance belong to the backend; every reported
factor is checked by the same Lean postprocessor as the proof.
-/
open Lean SQIR.Shor SQIR.Shor.Execution

def parseMeasurement (j : Json) : Except String Measurement := do
  return ⟨← j.getObjValAs? Nat "base", ← j.getObjValAs? Nat "sample"⟩

def main (args : List String) : IO Unit := do
  let (number,path,override) ← match args with
    | [number,path] => pure (number,path,none)
    | [number,path,precision] => do
      let some m := precision.toNat? |
        throw (IO.userError "Precision must be a natural number")
      pure (number,path,some m)
    | _ => throw (IO.userError "Usage: RunShorMeasurements N receipts.json [precision]")
  let some N := number.toNat? | throw (IO.userError "N must be a natural number")
  let raw ← IO.FS.readFile path
  let parsed := do
    let j ← Json.parse raw
    let rows ← j.getArr?
    rows.toList.mapM parseMeasurement
  let receipts ← match parsed with
    | .ok rows => pure rows
    | .error e => throw (IO.userError e)
  let m := override.getD (estimatorWidth N)
  let factor := runMeasured N m receipts
  let result := Json.mkObj [("modulus",toJson N),("estimator_width",toJson m),
    ("receipts",toJson receipts.length),("factor",toJson factor)]
  IO.println result.compress
