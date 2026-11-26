import HeisenbergLogic.Applications.Benchmarks
import Lean

/-! Execute the complete fixed upstream benchmark corpus against exact expected outputs.
The checkers consume actual propagation outputs and have universal soundness bridges.
Observed times exclude Lean startup and do not reproduce the source's Coq timing claims.
-/

open HeisenbergLogic.Applications.Benchmarks Lean

private def runOne (name : String) (check : Unit → Bool) : IO Unit := do
  let start ← IO.monoMsNow
  let ok := check ()
  let elapsed := (← IO.monoMsNow) - start
  IO.println ((Json.mkObj [("case", toJson name), ("passed", toJson ok),
    ("milliseconds", toJson elapsed)]).compress)
  (← IO.getStdout).flush
  unless ok do throw (IO.userError s!"Benchmark output mismatch: {name}")

def main : IO Unit := do
  for n in ghzWidths do runOne s!"GHZ{n}" (fun _ => ghzCheck n)
  for k in repeatedTCounts do runOne s!"T{k}" (fun _ => repeatedTCheck k)
  for k in parallelTCounts do runOne s!"parallelT{k}_q12" (fun _ => parallelTCheck k)
  for k in graphVertexCounts do runOne s!"K{k}_q10" (fun _ => graphCheck 10 k)
  for n in graphRegisterWidths do runOne s!"K5_q{n}" (fun _ => graphCheck n 5)
  IO.println "All 31 exact source benchmark cases passed"
