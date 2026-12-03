/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TensorLean

/-!
# Checked graph-rewriting workloads

Run `lake env lean --run scripts/tensorlean/BenchmarkRewriting.lean` from the repository
root. Every row asserts an independently specified success, occurrence or graph-size result.
Explicit indexed host graphs separate matching and cut checking from deep source-graph
construction. The crossed source term also exercises the public typed-diagram path.

Matching, guarded cut extraction, complete canonical context certification, high-level
occurrence selection and replacement-graph construction are timed separately. Context and
result reconstruction are measured on the selected source cases; the complete typed rewrite
repeats matching and reconstruction. No subtraction of timings is used. Result forcing,
finite carrier counts and the corresponding assertions are included in each phase.
The `max_steps` column is the matching/comparison budget; cut extraction and canonical-map
checking do not consume a search budget. Selected edge positions refer to the host order.

These are execution measurements with existing imports, not elaboration, kernel checking,
cold-build or peak-memory measurements. A graph replacement is semantically justified by
the library theorem only when the caller supplies the rule's tensor-equality proof. Timing
candidate/certificate construction does not itself prove an arbitrary rule valid. Zero
milliseconds means below timer resolution.
-/

namespace TensorLean.Benchmarks.Rewriting

open TensorLean.Hypergraph

/-- An indexed serial family, avoiding nested source-quotient setup in the scale rows. -/
def serial (n : ℕ) (label : Fin n → ℕ := fun _ => 1) : FiniteGraph ℕ 1 1 :=
  FiniteGraph.ofGraph {
    edge e := ⟨label e, [Fin.castSucc e], [Fin.succ e]⟩
    inputs := ![0]
    outputs := ![Fin.last n] } (.fin (n + 1) n)

/-- Independent parallel occurrences retain both ordered wires and edge identities. -/
def parallel (n : ℕ) : FiniteGraph ℕ n n :=
  FiniteGraph.ofGraph {
    edge e := ⟨1, [Fin.castAdd n e], [Fin.natAdd n e]⟩
    inputs := Fin.castAdd n
    outputs := Fin.natAdd n } (.fin (n + n) n)

/-- The two occurrences lie across both stacking and composition in the source term. -/
def crossed : AProp ℕ 2 2 :=
  .compose (.stack (.generator 1 1 1) (.identity 1))
    (.compose (.swap 1 1) (.stack (.identity 1) (.generator 1 1 1)))

/-- The graph matcher finds the serial rule although it is not a syntax subtree. -/
def involutionLhs : AProp ℕ 1 1 :=
  .compose (.generator 1 1 1) (.generator 1 1 1)

/-- The untouched wire has no generator and must survive the cut and replacement. -/
def bypass : FiniteGraph ℕ 2 2 :=
  FiniteGraph.ofGraph {
    edge _ := ⟨1, [0], [2]⟩
    inputs := ![0, 1]
    outputs := ![2, 1] : Hypergraph ℕ (Fin 3) (Fin 1) 2 2 } (.fin 3 1)

/-- The unmatched edge touches a matched internal vertex outside the rule interface. -/
def dangling : FiniteGraph ℕ 1 2 :=
  FiniteGraph.ofGraph {
    edge := ![⟨1, [0], [1]⟩, ⟨1, [1], [2]⟩, ⟨2, [1], [3]⟩]
    inputs := ![0]
    outputs := ![2, 3] : Hypergraph ℕ (Fin 4) (Fin 3) 1 2 } (.fin 4 3)

/-- The host exposes the matched internal vertex as an additional external output. -/
def boundaryDangling : FiniteGraph ℕ 1 2 :=
  FiniteGraph.ofGraph {
    edge := ![⟨1, [0], [1]⟩, ⟨1, [1], [2]⟩]
    inputs := ![0]
    outputs := ![1, 2] : Hypergraph ℕ (Fin 3) (Fin 2) 1 2 } (.fin 3 2)

/-- An unreferenced host vertex contributes a closed scalar factor and cannot be dropped. -/
def isolated : FiniteGraph ℕ 1 1 :=
  FiniteGraph.ofGraph {
    edge _ := ⟨1, [0], [1]⟩
    inputs := ![0]
    outputs := ![1] : Hypergraph ℕ (Fin 3) (Fin 1) 1 1 } (.fin 3 1)

/-- Malformed traversal data omits an actual isolated vertex; the final checker must notice. -/
def missingIsolateOrder : FiniteGraph ℕ 1 1 :=
  FiniteGraph.ofGraph
    (show Hypergraph ℕ (Fin 3) (Fin 1) 1 1 from isolated.graph) ⟨[0, 1], [0]⟩

/-- Actual cup/cap gluing retains a closed quotient class despite having no external ports. -/
def closedLoop : AProp ℕ 0 0 := .compose (.cup 1) (.cap 1)

/-- Typed reconstruction must preserve the closed scalar alongside the generator. -/
def sourceIsolated : AProp ℕ 1 1 := .stack (.generator 1 1 1) closedLoop

/-- A direct comparison for independently specified result carrier sizes. -/
def assertSize {n m : ℕ} (family phase : String) (p : FiniteGraph ℕ n m)
    (vertices edges : ℕ) : IO Unit := do
  let actualVertices := Fintype.card p.Vertex
  let actualEdges := Fintype.card p.Edge
  unless actualVertices == vertices && actualEdges == edges do
    throw (IO.userError (s!"{family}/{phase}: got {actualVertices}v/{actualEdges}e; " ++
      s!"expected {vertices}/{edges}"))

/-- Emit one phase after its expected result has been checked. -/
def printRow (family phase : String) (n m i j hostVertices hostEdges occurrence : ℕ)
    (selected : List ℕ) (resultVertices resultEdges termNodes : ℕ)
    (accepted expected : Bool) (maxSteps elapsed : ℕ) : IO Unit := do
  let selectedText := String.intercalate "|" (selected.map toString)
  let stdout ← IO.getStdout
  stdout.putStrLn (s!"{family},{phase},{n},{m},{i},{j},{hostVertices},{hostEdges}," ++
    s!"{occurrence},{selectedText},{resultVertices},{resultEdges},{termNodes}," ++
    s!"{accepted},{expected},{maxSteps},{elapsed}")
  stdout.flush

/-- Find, cut, certify and replace an actual occurrence, measuring each public phase.
Replacement size expectations concern all finite carrier elements, independently of orders. -/
def runGraphCase {n m i j : ℕ} (family : String)
    (lhs rhs : FiniteGraph ℕ i j) (host : FiniteGraph ℕ n m)
    (occurrence : ℕ) (expectedPlacement : Option (List ℕ))
    (expectedCut expectedChecked : Bool) (expectedReplacement : Option (ℕ × ℕ))
    (config : Comparison.SearchConfig := {}) : IO Unit := do
  let hostVertices := Fintype.card host.Vertex
  let hostEdges := Fintype.card host.Edge
  let started ← IO.monoMsNow
  let placements := findEmbeddingShapesByWith (occurrence + 1)
    (fun a b => decide (a = b)) lhs.order host.order lhs.graph host.graph config
  let selected := placements[occurrence]?
  let positions := selected.map fun s => lhs.order.edges.map fun e =>
    host.order.edges.findIdx (fun f => decide (f = s.edges e))
  unless positions == expectedPlacement do
    throw (IO.userError (s!"{family}: occurrence {occurrence}: got {positions}; " ++
      s!"expected {expectedPlacement}"))
  let elapsed := (← IO.monoMsNow) - started
  printRow family "match" n m i j hostVertices hostEdges occurrence
    (positions.getD []) 0 0 0 selected.isSome expectedPlacement.isSome config.maxSteps elapsed

  match selected with
  | none => pure ()
  | some selected =>
      let selectedPositions := (positions.getD [])
      let started ← IO.monoMsNow
      let cut := selected.cut? (P := lhs) (H := host)
      unless cut.isSome == expectedCut do
        throw (IO.userError s!"{family}: cut={cut.isSome}; expected {expectedCut}")
      let cutVertices := (cut.map fun c => Fintype.card c.context.Vertex).getD 0
      let cutEdges := (cut.map fun c => Fintype.card c.context.Edge).getD 0
      let elapsed := (← IO.monoMsNow) - started
      printRow family "cut" n m i j hostVertices hostEdges occurrence selectedPositions
        cutVertices cutEdges 0 cut.isSome expectedCut config.maxSteps elapsed

      let started ← IO.monoMsNow
      let checked := GraphRewrite.decomposeAt lhs host selected
      unless checked.isSome == expectedChecked do
        throw (IO.userError (s!"{family}: checked context={checked.isSome}; " ++
          s!"expected {expectedChecked}"))
      let elapsed := (← IO.monoMsNow) - started
      printRow family "checked_decomposition_at" n m i j hostVertices hostEdges occurrence
        selectedPositions cutVertices cutEdges 0 checked.isSome expectedChecked
        config.maxSteps elapsed

      match checked, expectedReplacement with
      | some checked, some (vertices, edges) =>
          let started ← IO.monoMsNow
          let replacement := checked.replace rhs
          assertSize family "replacement_graph" replacement vertices edges
          let elapsed := (← IO.monoMsNow) - started
          printRow family "replacement_graph" n m i j hostVertices hostEdges occurrence
            selectedPositions vertices edges 0 true true config.maxSteps elapsed
      | none, none => pure ()
      | _, _ => throw (IO.userError s!"{family}: inconsistent expected replacement")

  let started ← IO.monoMsNow
  let highLevel := GraphRewrite.decompose lhs host occurrence config
  unless highLevel.isSome == expectedChecked do
    throw (IO.userError (s!"{family}: high-level decomposition={highLevel.isSome}; " ++
      s!"expected {expectedChecked}"))
  let highPositions := highLevel.map fun checked => lhs.order.edges.map fun e =>
    host.order.edges.findIdx (fun f => decide (f = checked.occurrence.edges e))
  let expectedHighPositions := if expectedChecked then expectedPlacement else none
  unless highPositions == expectedHighPositions do
    throw (IO.userError (s!"{family}: high-level occurrence={highPositions}; " ++
      s!"expected {expectedHighPositions}"))
  let elapsed := (← IO.monoMsNow) - started
  printRow family "selected_decomposition" n m i j hostVertices hostEdges occurrence
    (highPositions.getD []) 0 0 0 highLevel.isSome expectedChecked config.maxSteps elapsed

/-- Measure context/result reconstruction separately before the complete typed helper. -/
def runTermCase {n m i j : ℕ} (family : String) (target : AProp ℕ n m)
    (lhs rhs : AProp ℕ i j) (selected : List ℕ)
    (hostVertices hostEdges resultVertices resultEdges : ℕ)
    (expectedContext expectedResult expectedRewrite : Bool) : IO Unit := do
  let started ← IO.monoMsNow
  let host := target.toGraph
  assertSize family "source_to_graph" host hostVertices hostEdges
  let elapsed := (← IO.monoMsNow) - started
  printRow family "source_to_graph" n m i j hostVertices hostEdges 0 []
    hostVertices hostEdges target.size true true 100000 elapsed

  runGraphCase family lhs.toGraph rhs.toGraph host 0 (some selected) true true
    (some (resultVertices, resultEdges))

  match GraphRewrite.decompose lhs.toGraph host with
  | none => throw (IO.userError s!"{family}: certified graph context unexpectedly unavailable")
  | some checked =>
      let started ← IO.monoMsNow
      let contextTerm := AProp.reconstruct checked.context
      unless contextTerm.isSome == expectedContext do
        throw (IO.userError (s!"{family}: context reconstruction={contextTerm.isSome}; " ++
          s!"expected {expectedContext}"))
      let elapsed := (← IO.monoMsNow) - started
      printRow family "context_reconstruction" n m i j hostVertices hostEdges 0 []
        (Fintype.card checked.context.Vertex) (Fintype.card checked.context.Edge)
        ((contextTerm.map fun r => r.term.size).getD 0)
        contextTerm.isSome expectedContext 100000 elapsed

      let started ← IO.monoMsNow
      let replacementTerm := AProp.reconstruct (checked.replace rhs.toGraph)
      unless replacementTerm.isSome == expectedResult do
        throw (IO.userError (s!"{family}: result reconstruction={replacementTerm.isSome}; " ++
          s!"expected {expectedResult}"))
      let elapsed := (← IO.monoMsNow) - started
      printRow family "result_reconstruction" n m i j hostVertices hostEdges 0 []
        resultVertices resultEdges ((replacementTerm.map fun r => r.term.size).getD 0)
        replacementTerm.isSome expectedResult 100000 elapsed

      let started ← IO.monoMsNow
      let rewritten := AProp.rewrite target lhs rhs
      unless rewritten.isSome == expectedRewrite do
        throw (IO.userError (s!"{family}: typed rewrite={rewritten.isSome}; " ++
          s!"expected {expectedRewrite}"))
      let elapsed := (← IO.monoMsNow) - started
      printRow family "typed_rewrite" n m i j hostVertices hostEdges 0 []
        resultVertices resultEdges ((rewritten.map fun r => r.term.size).getD 0)
        rewritten.isSome expectedRewrite 100000 elapsed

/-- Compact candidates can recover a sound typed result outside frontier extraction.
Both supplied terms retain the closed scalar; an arbitrary fallback is never used. -/
def runSuppliedScalar : IO Unit := do
  let target := sourceIsolated
  let lhs : AProp ℕ 1 1 := .generator 1 1 1
  let rhs : AProp ℕ 1 1 := .identity 1
  match GraphRewrite.decompose lhs.toGraph target.toGraph with
  | none => throw (IO.userError "source_retained_scalar: missing checked graph context")
  | some checked =>
      let contextCandidate := AProp.stack (AProp.swap (G := ℕ) 1 1) closedLoop
      let resultCandidate := AProp.stack (AProp.identity (G := ℕ) 1) closedLoop
      let started ← IO.monoMsNow
      let rewritten := AProp.checkRewrite rhs checked contextCandidate resultCandidate
      unless rewritten.isSome do
        throw (IO.userError "source_retained_scalar: valid compact candidates were rejected")
      let elapsed := (← IO.monoMsNow) - started
      printRow "source_retained_scalar" "supplied_compact_reconstruction"
        1 1 1 1 3 1 0 [0] 2 0 ((rewritten.map fun r => r.term.size).getD 0)
        rewritten.isSome true 100000 elapsed

end TensorLean.Benchmarks.Rewriting

open TensorLean TensorLean.Benchmarks.Rewriting in
def main : IO Unit := do
  IO.println ("family,phase,host_inputs,host_outputs,pattern_inputs,pattern_outputs," ++
    "host_vertices,host_edges,occurrence,selected_edges,result_vertices,result_edges," ++
    "term_nodes,accepted,expected_accepted,max_steps,elapsed_ms")
  let lhs := FiniteGraph.generator 1 1 1
  let rhs := FiniteGraph.identity (G := ℕ) 1
  for n in [2, 4, 8] do
    runGraphCase s!"indexed_serial_{n}" lhs rhs (serial n) 0 (some [0]) true true
      (some (n, n - 1))
  for occurrence in [0, 1] do
    runGraphCase s!"parallel_occurrence_{occurrence}" lhs (FiniteGraph.generator 2 1 1)
      (parallel 2) occurrence (some [occurrence]) true true (some (4, 2))
  runGraphCase "missing_occurrence" lhs rhs (parallel 2) 2 none false false none
  runGraphCase "bypass_wire" lhs rhs bypass 0 (some [0]) true true (some (2, 0))
  runGraphCase "dangling_internal_port" (serial 2) rhs dangling 0 (some [0, 1])
    false false none
  runGraphCase "dangling_external_boundary" (serial 2) rhs boundaryDangling 0 (some [0, 1])
    false false none
  runGraphCase "nonconvex_declared_interface" (parallel 2)
    (FiniteGraph.identity 2) (serial 3 ![1, 2, 1]) 0 (some [0, 2])
    true true (some (2, 1))
  runGraphCase "retained_isolate" lhs rhs isolated 0 (some [0]) true true (some (2, 0))
  runGraphCase "malformed_order_omits_isolate" lhs rhs missingIsolateOrder 0 (some [0])
    true false none
  runGraphCase "retained_quotient_loop" (FiniteGraph.identity 0) (FiniteGraph.identity 0)
    closedLoop.toGraph 0 (some []) true true (some (1, 0))
  runGraphCase "shared_input_output" rhs rhs (FiniteGraph.identity 1) 0 (some [])
    true true (some (1, 0))
  runGraphCase "nullary_generator" (FiniteGraph.generator 7 0 0) (FiniteGraph.identity 0)
    (FiniteGraph.generator 7 0 0) 0 (some [0]) true true (some (0, 0))
  runGraphCase "budget_zero" lhs rhs (serial 2) 0 none false false none { maxSteps := 0 }
  runTermCase "source_crossed_involution" crossed involutionLhs (.identity 1)
    [0, 1] 4 2 2 0 true true true
  runTermCase "source_retained_scalar" sourceIsolated (.generator 1 1 1) (.identity 1)
    [0] 3 1 2 0 false false false
  runSuppliedScalar
  runTermCase "source_nullary_generator" (.generator 7 0 0) (.generator 7 0 0) (.identity 0)
    [0] 0 1 0 0 true true true
