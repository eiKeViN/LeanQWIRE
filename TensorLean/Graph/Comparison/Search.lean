/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TensorLean.Graph.Comparison.Check

/-!
# Source-guided search for checked graph comparisons

Search aligns ordered boundaries and then extends injective partial maps by matching edge
ports in order. It explores one branch at a time and checks every completed candidate.
Unreferenced vertices are paired after the edge search, without enumerating permutations.
The explicit search orders are computational choices, not trusted completeness assumptions.
-/

@[expose] public section

namespace TensorLean.Hypergraph

/-- Chosen vertex and edge enumerations for executable search. Missing entries, duplicates
and a restrictive search budget may cause failure; acceptance is independently checked. -/
structure SearchOrder (V E : Type*) where
  vertices : List V
  edges : List E

namespace SearchOrder

/-- The ordinary increasing enumeration of indexed vertices and edges. -/
def fin (v e : ℕ) : SearchOrder (Fin v) (Fin e) :=
  ⟨List.finRange v, List.finRange e⟩

/-- Enumerate arbitrary carriers using explicitly chosen index equivalences. -/
def ofEquivs {V E : Type*} {v e : ℕ} (vertices : V ≃ Fin v) (edges : E ≃ Fin e) :
    SearchOrder V E :=
  ⟨(List.finRange v).map vertices.symm, (List.finRange e).map edges.symm⟩

end SearchOrder

namespace Comparison

/-- The two independent partial bijections extended during candidate search. -/
structure PartialMaps (V W E F : Type*) where
  vertices : V ≃. W
  edges : E ≃. F

/-- A deterministic limit on attempted edge pairings and final candidate checks. -/
structure SearchConfig where
  maxSteps : ℕ := 100000
  deriving Repr, DecidableEq

/-- Checked search result with execution counters. Exhaustion is conservative failure. -/
structure SearchReport (α : Type*) where
  result : Option α
  steps : ℕ
  checkedCandidates : ℕ
  exhausted : Bool

/-- Fuel and counters threaded through the search engine. -/
structure SearchState where
  remaining : ℕ
  steps : ℕ := 0
  checkedCandidates : ℕ := 0
  exhausted : Bool := false

variable {G H V W E F α : Type*} {n m p q : ℕ}

/-- Pair the still-unmapped sources with unused targets in the supplied orders. Partial
orders can fail conservatively; the final checker verifies totality where it is needed. -/
def completeOn [DecidableEq V] [DecidableEq W] (f : V ≃. W)
    (sources : List V) (targets : List W) : Option (V ≃. W) :=
  let xs := (sources.filter (fun x => (f x).isNone)).dedup
  let ys := (targets.filter (fun y => (f.symm y).isNone)).dedup
  if xs.length ≤ ys.length then f.insertPairs (xs.zip ys) else none

/-- Extend both partial maps by one edge and its ordered ports. Arity mismatch and
inconsistent repeated ports are rejected before recursive search. -/
def extendEdge [DecidableEq V] [DecidableEq W] [DecidableEq E] [DecidableEq F]
    (g : Hypergraph G V E n m) (h : Hypergraph H W F p q)
    (e : E) (f : F) (maps : PartialMaps V W E F) : Option (PartialMaps V W E F) :=
  if (g.edge e).inputs.length = (h.edge f).inputs.length ∧
      (g.edge e).outputs.length = (h.edge f).outputs.length then
    match maps.edges.insertPair e f with
    | none => none
    | some edges =>
        match maps.vertices.insertPairs
          (((g.edge e).inputs.zip (h.edge f).inputs) ++
            ((g.edge e).outputs.zip (h.edge f).outputs)) with
        | none => none
        | some vertices => some ⟨vertices, edges⟩
  else none

/-- Evaluate choices sequentially, retaining counters and stopping on success or exhaustion. -/
def firstSuccess (attempt : F → SearchState → Option α × SearchState) :
    List F → SearchState → Option α × SearchState
  | [], state => (none, state)
  | f :: fs, state =>
      let (result, state) := attempt f state
      match result with
      | some _ => (result, state)
      | none => if state.exhausted then (none, state) else firstSuccess attempt fs state

/-- Depth-first candidate traversal. Only the final callback can accept a complete candidate. -/
def searchEdges [DecidableEq V] [DecidableEq W]
    [DecidableEq E] [DecidableEq F]
    (labelTest : G → H → Bool) (g : Hypergraph G V E n m)
    (h : Hypergraph H W F p q) (finish : PartialMaps V W E F → Option α) :
    List E → List F → PartialMaps V W E F → SearchState → Option α × SearchState
  | [], _, maps, state =>
      if state.remaining = 0 then (none, { state with exhausted := true })
      else
        (finish maps, { state with
          remaining := state.remaining - 1
          steps := state.steps + 1
          checkedCandidates := state.checkedCandidates + 1 })
  | e :: es, targets, maps, state =>
      firstSuccess (fun f state =>
        if state.remaining = 0 then (none, { state with exhausted := true })
        else
          let state := { state with remaining := state.remaining - 1, steps := state.steps + 1 }
          if labelTest (g.edge e).label (h.edge f).label then
            match extendEdge g h e f maps with
            | none => (none, state)
            | some next => searchEdges labelTest g h finish es (targets.erase f) next state
          else (none, state)) targets state

/-- Shared first-success edge search. The final callback owns candidate verification;
this engine does not assign a mathematical meaning to an unchecked partial map. -/
def searchEdgesBy [DecidableEq V] [DecidableEq W] [DecidableEq E] [DecidableEq F]
    (config : SearchConfig) (labelTest : G → H → Bool)
    (g : Hypergraph G V E n m) (h : Hypergraph H W F p q)
    (sourceEdges : List E) (targetEdges : List F) (maps : PartialMaps V W E F)
    (finish : PartialMaps V W E F → Option α) : SearchReport α :=
  let (result, state) :=
    searchEdges labelTest g h finish sourceEdges targetEdges maps
      { remaining := config.maxSteps }
  ⟨result, state.steps, state.checkedCandidates, state.exhausted⟩

end Comparison

variable {G H V W E F : Type*} {n m : ℕ}

/-- Compare candidate graph shapes using chosen search orders. Labels may be filtered by
any Boolean test; the returned certificate records shape only, with separate label obligations.
Every accepted result passes the total bijection and ordered-incidence checker. -/
def findIsoShapeByReportWith [Fintype V] [Fintype W] [Fintype E] [Fintype F]
    [DecidableEq V] [DecidableEq W] [DecidableEq E] [DecidableEq F]
    (labelTest : G → H → Bool) (left : SearchOrder V E) (right : SearchOrder W F)
    (g : Hypergraph G V E n m) (h : Hypergraph H W F n m)
    (config : Comparison.SearchConfig := {}) : Comparison.SearchReport (IsoShape g h) :=
  if Fintype.card V = Fintype.card W ∧ Fintype.card E = Fintype.card F then
    let boundaryPairs :=
      (List.ofFn g.inputs).zip (List.ofFn h.inputs) ++
        (List.ofFn g.outputs).zip (List.ofFn h.outputs)
    match (⊥ : V ≃. W).insertPairs boundaryPairs with
    | none => ⟨none, 0, 0, false⟩
    | some vertices =>
        Comparison.searchEdgesBy config labelTest g h left.edges right.edges
          ⟨vertices, ⊥⟩ fun maps =>
            match Comparison.completeOn maps.vertices left.vertices right.vertices with
            | none => none
            | some vertices => checkIsoShape g h vertices maps.edges
  else ⟨none, 0, 0, false⟩

/-- First accepted shape candidate. A negative result does not assert nonisomorphism. -/
def findIsoShapeByWith [Fintype V] [Fintype W] [Fintype E] [Fintype F]
    [DecidableEq V] [DecidableEq W] [DecidableEq E] [DecidableEq F]
    (labelTest : G → H → Bool) (left : SearchOrder V E) (right : SearchOrder W F)
    (g : Hypergraph G V E n m) (h : Hypergraph H W F n m)
    (config : Comparison.SearchConfig := {}) : Option (IsoShape g h) :=
  (findIsoShapeByReportWith labelTest left right g h config).result

/-- Shape search without deciding generator labels. A caller subsequently proves the
certificate's label obligations using any intended relation. -/
def findIsoShapeWith [Fintype V] [Fintype W] [Fintype E] [Fintype F]
    [DecidableEq V] [DecidableEq W] [DecidableEq E] [DecidableEq F]
    (left : SearchOrder V E) (right : SearchOrder W F)
    (g : Hypergraph G V E n m) (h : Hypergraph H W F n m)
    (config : Comparison.SearchConfig := {}) : Option (IsoShape g h) :=
  findIsoShapeByWith (fun _ _ => true) left right g h config

/-- Indexed first-success shape search, including execution counters. -/
def findIsoShapeByReport {v w e f : ℕ} (labelTest : G → H → Bool)
    (g : Hypergraph G (Fin v) (Fin e) n m) (h : Hypergraph H (Fin w) (Fin f) n m)
    (config : Comparison.SearchConfig := {}) : Comparison.SearchReport (IsoShape g h) :=
  findIsoShapeByReportWith labelTest (.fin v e) (.fin w f) g h config

/-- Indexed first-success shape search with an executable label filter. -/
def findIsoShapeBy {v w e f : ℕ} (labelTest : G → H → Bool)
    (g : Hypergraph G (Fin v) (Fin e) n m) (h : Hypergraph H (Fin w) (Fin f) n m)
    (config : Comparison.SearchConfig := {}) : Option (IsoShape g h) :=
  (findIsoShapeByReport labelTest g h config).result

/-- Indexed structural comparison leaving generator equality as proof obligations. -/
def findIsoShape {v w e f : ℕ}
    (g : Hypergraph G (Fin v) (Fin e) n m) (h : Hypergraph H (Fin w) (Fin f) n m)
    (config : Comparison.SearchConfig := {}) : Option (IsoShape g h) :=
  findIsoShapeBy (fun _ _ => true) g h config

end TensorLean.Hypergraph
