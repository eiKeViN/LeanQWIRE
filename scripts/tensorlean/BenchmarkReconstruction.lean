/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TensorLean
import Mathlib.Data.Fin.Rev

/-!
# Source-term reconstruction workloads

Run `lake env lean --run scripts/tensorlean/BenchmarkReconstruction.lean` from the repository
root. Every input is an actual typed diagram interpreted through the public graph bridge.
The expected graph sizes and success/failure results are stated independently below.
Pass `--extended` after the filename to additionally request the eight-generator serial
case. Its source graph construction exceeded 60 seconds in the depth-scaling probe; the
default run therefore leaves it opt-in. This observation is not a reconstruction failure.

The three phases measure execution of source-to-graph construction (forcing both traversal
lists), untrusted candidate extraction, and the complete checked reconstruction call. The
last phase repeats candidate extraction, builds its graph and performs T4's exact graph
isomorphism and label check. A successful raw candidate is never treated as a certificate.
These are elapsed execution times with existing imports, not elaboration, kernel-checking,
cold-build or peak-memory measurements. Zero milliseconds means below timer resolution.
Result forcing and the corresponding expected-result assertion are included in each phase.
-/

namespace TensorLean.Benchmarks.Reconstruction

/-- A source-level serial family with a distinct label at each generator occurrence. -/
def serial : ℕ → AProp ℕ 1 1
  | 0 => .identity 1
  | n + 1 => .compose (serial n) (.generator n 1 1)

/-- A source-level parallel family retaining a separate ordered wire for every generator. -/
def parallel : (n : ℕ) → AProp ℕ n n
  | 0 => .identity 0
  | n + 1 => .stack (parallel n) (.generator n 1 1)

/-- A mixed-arity DAG with bypass wires and a nontrivial final boundary permutation. -/
def mixedArity : AProp ℕ 3 3 :=
  .compose (.stack (.generator 10 1 2) (.identity 2))
    (.compose (.stack (.generator 20 2 1) (.generator 30 2 2))
      (.permutation Fin.revPerm))

/-- A closed wire component survives quotient gluing, despite having no external ports. -/
def closedLoop : AProp ℕ 0 0 := .compose (.cup 1) (.cap 1)

/-- The generator lies on a directed cycle and has no available initial input frontier. -/
def directedCycle : AProp ℕ 0 0 :=
  .compose (.cup 1) (.compose (.stack (.generator 7 1 1) (.identity 1)) (.cap 1))

/-- Emit a phase measurement with independently stated source counts and expectations. -/
def printRow (family phase : String) (n m sourceNodes vertices edges candidateNodes : ℕ)
    (accepted expected : Bool) (fuel elapsed : ℕ) : IO Unit := do
  let stdout ← IO.getStdout
  stdout.putStrLn (s!"{family},{phase},{n},{m},{sourceNodes},{vertices},{edges}," ++
    s!"{candidateNodes},{accepted},{expected},{fuel},{elapsed}")
  stdout.flush

/-- Exercise each phase separately; only the checked API certifies a reconstruction. -/
def runCase {n m : ℕ} (family : String) (term : AProp ℕ n m)
    (vertices edges : ℕ) (expectedRaw expectedChecked : Bool) (fuel : ℕ := edges) : IO Unit := do
  let sourceNodes := term.size
  let started ← IO.monoMsNow
  let p := term.toGraph
  let actualVertices := p.order.vertices.length
  let actualEdges := p.order.edges.length
  unless actualVertices == vertices && actualEdges == edges do
    throw (IO.userError (s!"{family}: graph has {actualVertices} vertices/{actualEdges} edges; " ++
      s!"expected {vertices}/{edges}"))
  let elapsed := (← IO.monoMsNow) - started
  printRow family "source_to_graph" n m sourceNodes vertices edges 0 true true fuel elapsed

  let started ← IO.monoMsNow
  let raw := AProp.reconstructCandidate p fuel
  let rawAccepted := raw.isSome
  let rawNodes := (raw.map AProp.size).getD 0
  unless rawAccepted == expectedRaw do
    throw (IO.userError s!"{family}: raw candidate success={rawAccepted}; expected {expectedRaw}")
  let elapsed := (← IO.monoMsNow) - started
  printRow family "raw_candidate" n m sourceNodes vertices edges rawNodes
    rawAccepted expectedRaw fuel elapsed

  let started ← IO.monoMsNow
  let checked := AProp.reconstruct p fuel
  let checkedAccepted := checked.isSome
  let checkedNodes := (checked.map (fun r => r.term.size)).getD 0
  unless checkedAccepted == expectedChecked do
    throw (IO.userError
      s!"{family}: checked reconstruction success={checkedAccepted}; expected {expectedChecked}")
  let elapsed := (← IO.monoMsNow) - started
  printRow family "checked_reconstruction" n m sourceNodes vertices edges checkedNodes
    checkedAccepted expectedChecked fuel elapsed

end TensorLean.Benchmarks.Reconstruction

open TensorLean TensorLean.Benchmarks.Reconstruction in
def main (args : List String) : IO Unit := do
  unless args.all (· == "--extended") do
    throw (IO.userError "usage: BenchmarkReconstruction.lean [--extended]")
  IO.println ("family,phase,inputs,outputs,source_nodes,vertices,edges,candidate_nodes," ++
    "accepted,expected_accepted,fuel,elapsed_ms")
  runCase "serial_2" (serial 2) 3 2 true true
  runCase "serial_4" (serial 4) 5 4 true true
  runCase "parallel_2" (parallel 2) 4 2 true true
  runCase "parallel_4" (parallel 4) 8 4 true true
  runCase "mixed_arity" mixedArity 8 3 true true
  for n in [3, 5, 8] do
    runCase s!"permutation_{n}" (AProp.permutation (G := ℕ) (Fin.revPerm (n := n)))
      n 0 true true
  runCase "empty_scalar" (.identity 0) 0 0 true true
  runCase "nullary_generator" (.generator 99 0 0) 0 1 true true
  runCase "closed_loop" closedLoop 1 0 true false
  runCase "bare_cup" (.cup 1) 1 0 false false
  runCase "bare_cap" (.cap 1) 1 0 false false
  runCase "directed_cycle" directedCycle 1 1 false false
  runCase "zero_fuel" (.generator 5 1 1) 2 1 false false 0
  if args.contains "--extended" then
    runCase "serial_8" (serial 8) 9 8 true true
