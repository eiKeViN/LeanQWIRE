/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TensorLean
import Mathlib.Data.Fin.Rev

/-!
# Checked graph comparison workloads

Run `lake env lean --run scripts/tensorlean/BenchmarkComparison.lean` from the repository root.
Each row checks an independently expected acceptance result before printing elapsed execution
time in milliseconds. The chain family fixes ordered boundary endpoints while independently
reversing all vertex and edge identities. Parallel and scalar families exercise symmetry.

The supplied-map rows measure certificate checking separately from candidate search. These
measurements use existing imports; they do not measure elaboration, kernel checking, cold
builds, peak memory or completeness of the partial search procedure. Zero-millisecond rows
are below the timer's resolution rather than measurements of zero cost.
Supplied-map and occurrence-list APIs do not return search counters; their counter fields
are zero. The occurrence row independently requires four distinct checked placements.
-/

namespace TensorLean.Benchmarks.Comparison

open Hypergraph

/-- A directed chain of `n` one-input/one-output generators with fixed external endpoints. -/
def chain (n : ℕ) : Hypergraph ℕ (Fin (n + 1)) (Fin n) 1 1 where
  edge e := ⟨0, [e.castSucc], [e.succ]⟩
  inputs _ := 0
  outputs _ := Fin.last n

/-- Reverse vertex and edge identities independently; directed port order is unchanged. -/
def renamedChain (n : ℕ) : Hypergraph ℕ (Fin (n + 1)) (Fin n) 1 1 :=
  ((chain n).mapVertices Fin.revPerm).reindexEdges Fin.revPerm

/-- Relabel every generator, leaving incidence and boundaries unchanged. -/
def wrongChainLabels (n : ℕ) : Hypergraph ℕ (Fin (n + 1)) (Fin n) 1 1 :=
  (renamedChain n).mapLabels (fun _ => 1)

/-- An ordered two-input edge sees the same fixed boundary register on both graphs. -/
def orderedPorts (n : ℕ) (reverse : Bool) : Hypergraph ℕ (Fin 2) (Fin n) 2 0 where
  edge _ := ⟨0, if reverse then [1, 0] else [0, 1], []⟩
  inputs := id
  outputs := Fin.elim0

/-- Identical parallel edges remain independent identities on a shared boundary vertex. -/
def parallel (n : ℕ) : Hypergraph ℕ (Fin 1) (Fin n) 1 1 where
  edge _ := ⟨0, [0], [0]⟩
  inputs _ := 0
  outputs _ := 0

/-- Fully symmetric scalar generators have no incident vertices or boundary ports. -/
def scalars (n : ℕ) : Hypergraph ℕ (Fin 0) (Fin n) 0 0 where
  edge _ := ⟨0, [], []⟩
  inputs := Fin.elim0
  outputs := Fin.elim0

/-- A symmetric negative case: one scalar label differs while all incidence remains empty. -/
def mixedScalars (n : ℕ) : Hypergraph ℕ (Fin 0) (Fin n) 0 0 where
  edge e := ⟨if e.val = 0 then 1 else 0, [], []⟩
  inputs := Fin.elim0
  outputs := Fin.elim0

/-- A closed family of isolated vertices, with no edge or boundary constraining a bijection. -/
def isolated (n : ℕ) : Hypergraph ℕ (Fin n) (Fin 0) 0 0 where
  edge := Fin.elim0
  inputs := Fin.elim0
  outputs := Fin.elim0

/-- Search effort is reported separately from elapsed execution time. -/
structure Observation where
  accepted : Bool
  steps : ℕ := 0
  checkedCandidates : ℕ := 0
  exhausted : Bool := false

/-- Run the operation and check its result, including whether the search budget was exhausted. -/
def runCase (family phase : String) (vertices edges : ℕ)
    (action : Unit → Observation) (expected : Bool) (expectedExhausted : Bool := false) :
    IO Unit := do
  let started ← IO.monoMsNow
  let actual := action ()
  unless actual.accepted == expected && actual.exhausted == expectedExhausted do
    throw (IO.userError (s!"{family}/{phase}: got {actual.accepted} with exhausted=" ++
      s!"{actual.exhausted}; expected {expected} with exhausted={expectedExhausted}"))
  let elapsed := (← IO.monoMsNow) - started
  IO.println (s!"{family},{phase},{vertices},{edges},{actual.accepted}," ++
    s!"{actual.steps},{actual.checkedCandidates},{actual.exhausted},{elapsed}")

/-- Project the public search report to the measurements printed by this script. -/
def observe {α : Type*} (r : Hypergraph.Comparison.SearchReport α) : Observation :=
  ⟨r.result.isSome, r.steps, r.checkedCandidates, r.exhausted⟩

/-- A scalar loop obtained through actual quotient-based composition. -/
def closedLoop := compose (cup 1 : Hypergraph ℕ (Fin 1) Empty 0 2) (cap 1)

/-- The closed quotient has one class, represented by the original left vertex.
The search order is supplied explicitly rather than extracted by a choice of enumeration. -/
def closedLoopOrder : SearchOrder
    (Setoid.FiniteGenerated.Carrier
      (composePairs (cup 1 : Hypergraph ℕ (Fin 1) Empty 0 2) (cap 1)))
    (Empty ⊕ Empty) :=
  ⟨[Setoid.FiniteGenerated.map _ (.inl 0)], []⟩

end TensorLean.Benchmarks.Comparison

open TensorLean TensorLean.Hypergraph TensorLean.Benchmarks.Comparison in
def main : IO Unit := do
  IO.println "family,phase,vertices,edges,accepted,steps,checked_candidates,exhausted,elapsed_ms"
  for n in [8, 16, 32, 64] do
    runCase "renamed_chain" "check_known_maps" (n + 1) n
      (fun _ => { accepted := (checkIso (chain n) (renamedChain n)
        Fin.revPerm.toPEquiv Fin.revPerm.toPEquiv).isSome }) true
    runCase "renamed_chain" "search" (n + 1) n
      (fun _ => observe (findIsoShapeByReport (· == ·) (chain n) (renamedChain n))) true
    runCase "changed_labels" "search" (n + 1) n
      (fun _ => observe (findIsoShapeByReport (· == ·) (chain n) (wrongChainLabels n))) false
    runCase "parallel_edges" "search" 1 n
      (fun _ => observe (findIsoShapeByReport (· == ·) (parallel n)
        ((parallel n).reindexEdges Fin.revPerm))) true
    runCase "scalar_edges" "search" 0 n
      (fun _ => observe (findIsoShapeByReport (· == ·) (scalars n)
        ((scalars n).reindexEdges Fin.revPerm))) true
    runCase "ordered_ports" "search" 2 n
      (fun _ => observe (findIsoShapeByReport (· == ·)
        (orderedPorts n false) (orderedPorts n true))) false
    runCase "changed_multiplicity" "search" 1 n
      (fun _ => observe (findIsoShapeByReport (· == ·) (parallel n) (parallel (n + 1)))) false
    runCase "isolated_vertices" "search" n 0
      (fun _ => observe (findIsoShapeByReport (· == ·) (isolated n)
        ((isolated n).mapVertices Fin.revPerm))) true
  runCase "changed_labels" "shape_only" 9 8
    (fun _ => observe (findIsoShapeByReport (fun _ _ => true)
      (chain 8) (wrongChainLabels 8))) true
  runCase "renamed_chain" "budget_one" 65 64
    (fun _ => observe (findIsoShapeByReport (· == ·)
      (chain 64) (renamedChain 64) { maxSteps := 1 })) false true
  runCase "ambiguous_scalar_labels" "budget_1000" 0 8
    (fun _ => observe (findIsoShapeByReport (· == ·)
      (scalars 8) (mixedScalars 8) { maxSteps := 1000 })) false true
  runCase "closed_quotient" "search" 1 0
    (fun _ => observe (findIsoShapeByReportWith (· == ·) (.fin 1 0) closedLoopOrder
      (isolated 1) closedLoop)) true
  runCase "internal_edge" "embedding_search" 65 64
    (fun _ => observe (findEmbeddingShapeByReport (· == ·)
      (chain 1) (renamedChain 64))) true
  runCase "internal_edge" "four_occurrences" 65 64
    (fun _ =>
      let found := findEmbeddings 4 (chain 1) (renamedChain 64)
      let placements := found.map (fun s => s.val.edges (0 : Fin 1))
      { accepted := found.length == 4 && placements.eraseDups.length == 4 }) true
