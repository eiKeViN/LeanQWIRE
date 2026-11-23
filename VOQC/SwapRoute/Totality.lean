/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import VOQC.SwapRoute.Checked
public import VOQC.ConnectivityGraph.Checking
public import VOQC.ConnectivityGraph.Shapes
public import VOQC.SwapRoute.DecompositionTotality
public import VOQC.MappingGateSet.FullAdapter

/-! # Total routing on connected hardware graphs -/

@[expose] public section
namespace VOQC
variable {U : Type}

/-- A valid nontrivial path really moves the first operand next to its unchanged target. -/
theorem pathToSwaps_exists {n} (graph : ConnectivityGraph n) (a b : Fin n)
    (p : List (Fin n)) (hp : graph.SourceValidPath a b p)
    (lay : Layout n) (qa qb : Fin n) (ha : lay qa = a) (hb : lay qb = b) :
    ∃ r : Mapped U n, pathToSwaps p lay = some r ∧
      RespectsUndirected graph r.gates ∧ r.layout qb = b ∧ graph.adjacent (r.layout qa) b = true := by
  induction p generalizing a lay with
  | nil => simp [ConnectivityGraph.SourceValidPath] at hp
  | cons x tail ih =>
    have hxa : x = a := Option.some.inj hp.1
    have hax : lay qa = x := ha.trans hxa.symm
    cases tail with
    | nil => simp [ConnectivityGraph.SourceValidPath] at hp
    | cons y rest =>
      have hxy : graph.adjacent x y = true := (List.isChain_cons.mp hp.2.2.1).1 y (by simp)
      have hne : x ≠ y := by
        intro he
        subst y
        simp at hxy
      cases rest with
      | nil =>
        have hyb : y = b := Option.some.inj (by simpa using hp.2.1)
        refine ⟨⟨[],lay⟩, by simp [pathToSwaps, hne], ?_, hb, ?_⟩
        · simp [RespectsUndirected]
        · rw [hax, ← hyb]
          exact hxy
      | cons z rest =>
        have hnot : b ≠ x ∧ b ∉ (y::z::rest).dropLast := by
          simpa only [List.dropLast_cons_cons, List.mem_cons, not_or] using hp.2.2.2.2
        have hby : b ≠ y := by
          intro he
          apply hnot.2
          rw [he]
          simp
        have ht : graph.SourceValidPath y b (y::z::rest) := by
          refine ⟨rfl, ?_, (List.isChain_cons.mp hp.2.2.1).2, by simp, hnot.2⟩
          simpa using hp.2.1
        have hla : Layout.swapPhysical lay x y qa = y := by simp [hax]
        have hlb : Layout.swapPhysical lay x y qb = b := by
          simp only [Layout.swapPhysical_apply, hb]
          exact Equiv.swap_apply_of_ne_of_ne hnot.1 hby
        obtain ⟨r, hr, hgood, htarget, hadj⟩ := ih y ht (Layout.swapPhysical lay x y) hla hlb
        refine ⟨⟨MapGate.swap x y hne :: r.gates, r.layout⟩, ?_, ?_, htarget, hadj⟩
        · simp [pathToSwaps, hne, hr]
        · intro g hg
          rcases List.mem_cons.mp hg with he | he
          · subst g
            exact hxy
          · exact hgood g he

/-- A path oracle covering all distinct positions suffices for every finite mapping instruction. -/
theorem routeGate_exists {n} (graph : ConnectivityGraph n)
    (findPath : Fin n → Fin n → Option (List (Fin n)))
    (hfind : ∀ a b, a ≠ b → ∃ p, findPath a b = some p ∧ graph.ValidPath a b p)
    (g : MapGate U n) (lay : Layout n) :
    ∃ r : Mapped U n, routeGate findPath graph.checkPath g lay = some r ∧
      RespectsUndirected graph r.gates := by
  have pair : ∀ (a b : Fin n) (hab : a ≠ b) (g : MapGate U n),
      (∀ l : Layout n, undirectedGate graph (g.map l) = graph.adjacent (l a) (l b)) →
      ∃ r : Mapped U n, routePair findPath graph.checkPath a b g lay = some r ∧
        RespectsUndirected graph r.gates := by
    intro a b hab g hg
    obtain ⟨p, hp, hv⟩ := hfind (lay a) (lay b) (lay.injective.ne hab)
    have hs := graph.sourceValidPath_of_validPath (lay a) (lay b) p (lay.injective.ne hab) hv
    obtain ⟨r, hr, hgood, htarget, hadj⟩ := pathToSwaps_exists graph (lay a) (lay b) p hs lay a b rfl rfl
    refine ⟨⟨r.gates ++ [g.map r.layout],r.layout⟩, ?_, ?_⟩
    · simp [routePair, hp, hv, hr]
    · rw [respectsUndirected_append]
      refine ⟨hgood, ?_⟩
      intro k hk
      have he : k = g.map r.layout := by simpa using hk
      subst k
      simpa [hg r.layout, htarget] using hadj
  cases g with
  | single u q =>
    refine ⟨⟨[MapGate.single u (lay q)], lay⟩, rfl, ?_⟩
    simp [RespectsUndirected, undirectedGate]
  | cx a b hab => exact pair a b hab (.cx a b hab) (fun _ => rfl)
  | swap a b hab => exact pair a b hab (.swap a b hab) (fun _ => rfl)

/-- Recursive routing succeeds and emits only physical edges when its path oracle is complete. -/
theorem swapRouteUsing_exists {n} (graph : ConnectivityGraph n)
    (findPath : Fin n → Fin n → Option (List (Fin n)))
    (hfind : ∀ a b, a ≠ b → ∃ p, findPath a b = some p ∧ graph.ValidPath a b p)
    (input : MapCircuit U n) (lay : Layout n) :
    ∃ r : Mapped U n, swapRouteUsing findPath graph.checkPath input lay = some r ∧
      RespectsUndirected graph r.gates := by
  induction input generalizing lay with
  | nil => exact ⟨⟨[],lay⟩, rfl, by simp [RespectsUndirected]⟩
  | cons g tail ih =>
    obtain ⟨r, hr, hgood⟩ := routeGate_exists graph findPath hfind g lay
    obtain ⟨t, ht, htail⟩ := ih r.layout
    refine ⟨⟨r.gates++t.gates,t.layout⟩, ?_, ?_⟩
    · simp [swapRouteUsing, hr, ht]
    · exact (respectsUndirected_append _ _ _).mpr ⟨hgood,htail⟩

/-- The independent topology postcheck accepts the output of a complete valid path oracle. -/
theorem swapRouteWith_exists {n} (graph : ConnectivityGraph n)
    (findPath : Fin n → Fin n → Option (List (Fin n)))
    (hfind : ∀ a b, a ≠ b → ∃ p, findPath a b = some p ∧ graph.ValidPath a b p)
    (input : MapCircuit U n) (lay : Layout n) :
    ∃ r : Mapped U n, swapRouteWith graph findPath input lay = some r := by
  obtain ⟨r, hr, hg⟩ := swapRouteUsing_exists graph findPath hfind input lay
  exact ⟨r, by simp [swapRouteWith, hr, (checkUndirected_iff _ _).mpr hg]⟩

/-- No path-finding failure remains on a connected hardware topology. -/
theorem swapRoute_exists {n} (graph : ConnectivityGraph n)
    (hgraph : graph.toSimpleGraph.Preconnected) (input : MapCircuit U n) (lay : Layout n) :
    ∃ r : Mapped U n, swapRoute graph input lay = some r := by
  apply swapRouteWith_exists graph graph.getPath _ input lay
  intro a b _
  have hs := graph.getPath_of_reachable a b (hgraph a b)
  cases hp : graph.getPath a b with
  | none => simp [hp] at hs
  | some p => exact ⟨p, rfl, graph.getPath_valid a b p hp⟩

/-- A complete default path finder is sufficient; the graph need not carry a separate certificate. -/
theorem swapRoute_exists_of_paths {n} (graph : ConnectivityGraph n)
    (hpaths : ∀ a b, (graph.getPath a b).isSome = true)
    (input : MapCircuit U n) (lay : Layout n) :
    ∃ r : Mapped U n, swapRoute graph input lay = some r := by
  apply swapRouteWith_exists graph graph.getPath _ input lay
  intro a b _
  have hs := hpaths a b
  cases hp : graph.getPath a b with
  | none => simp [hp] at hs
  | some p => exact ⟨p, rfl, graph.getPath_valid a b p hp⟩

@[simp] theorem swapRoute_isSome {n} (graph : ConnectivityGraph n)
    (hgraph : graph.toSimpleGraph.Preconnected) (input : MapCircuit U n) (lay : Layout n) :
    (swapRoute graph input lay).isSome = true := by
  obtain ⟨r,hr⟩ := swapRoute_exists graph hgraph input lay
  simp [hr]

/-- Connected routing guarantees an actual result with exact semantics and all undirected edges. -/
theorem swapRoute_total (eval : U → Matrix.unitaryGroup Bool ℂ) {n} (graph : ConnectivityGraph n)
    (hgraph : graph.toSimpleGraph.Preconnected) (input : MapCircuit U n) (lay : Layout n) :
    ∃ r : Mapped U n, swapRoute graph input lay = some r ∧
      r.gates.matrix eval * Layout.matrix lay = Layout.matrix r.layout * input.matrix eval ∧
      RespectsUndirected graph r.gates := by
  obtain ⟨r,hr⟩ := swapRoute_exists graph hgraph input lay
  exact ⟨r,hr,swapRoute_sound eval graph input lay r hr⟩

private theorem pipeline_exists_of_route {n} (graph : ConnectivityGraph n) (hadamard : U)
    (input : MapCircuit U n) (lay : Layout n)
    (hs : ∃ r : Mapped U n, swapRoute graph input lay = some r) :
    ∃ r : Mapped U n, routeAndDecompose graph hadamard input lay = some r := by
  obtain ⟨r,hr⟩ := hs
  have hg := (swapRoute_sound (fun _ => 1) graph input lay r hr).2
  obtain ⟨out,ho⟩ := decomposeSwapsAndCnots_exists graph hadamard r.gates hg
  exact ⟨⟨out,r.layout⟩,by simp [routeAndDecompose,hr,ho]⟩

/-- The complete routing/cleanup/directed-decomposition pipeline succeeds on connected hardware. -/
theorem routeAndDecompose_exists {n} (graph : ConnectivityGraph n) (hadamard : U)
    (hgraph : graph.toSimpleGraph.Preconnected) (input : MapCircuit U n) (lay : Layout n) :
    ∃ r : Mapped U n, routeAndDecompose graph hadamard input lay = some r :=
  pipeline_exists_of_route graph hadamard input lay (swapRoute_exists graph hgraph input lay)

theorem routeAndDecompose_exists_of_paths {n} (graph : ConnectivityGraph n) (hadamard : U)
    (hpaths : ∀ a b, (graph.getPath a b).isSome = true)
    (input : MapCircuit U n) (lay : Layout n) :
    ∃ r : Mapped U n, routeAndDecompose graph hadamard input lay = some r :=
  pipeline_exists_of_route graph hadamard input lay (swapRoute_exists_of_paths graph hpaths input lay)

@[simp] theorem routeAndDecompose_isSome {n} (graph : ConnectivityGraph n) (hadamard : U)
    (hgraph : graph.toSimpleGraph.Preconnected) (input : MapCircuit U n) (lay : Layout n) :
    (routeAndDecompose graph hadamard input lay).isSome = true := by
  obtain ⟨r,hr⟩ := routeAndDecompose_exists graph hadamard hgraph input lay
  simp [hr]

/-- The result exists and coherently implements the original circuit on directed hardware edges. -/
theorem routeAndDecompose_total (eval : U → Matrix.unitaryGroup Bool ℂ) (hadamard : U)
    (hH : eval hadamard = SQIR.qubitUnitary Qubit.H) {n} (graph : ConnectivityGraph n)
    (hgraph : graph.toSimpleGraph.Preconnected) (input : MapCircuit U n) (lay : Layout n) :
    ∃ r : Mapped U n, routeAndDecompose graph hadamard input lay = some r ∧
      r.gates.matrix eval * Layout.matrix lay = Layout.matrix r.layout * input.matrix eval ∧
      RespectsDirected graph r.gates := by
  obtain ⟨r,hr⟩ := routeAndDecompose_exists graph hadamard hgraph input lay
  exact ⟨r,hr,routeAndDecompose_sound eval hadamard hH graph input lay r hr⟩

theorem swapRoute_line_exists {n} (input : MapCircuit U n) (lay : Layout n) :
    ∃ r, swapRoute (ConnectivityGraph.line n) input lay = some r :=
  swapRoute_exists_of_paths _ ConnectivityGraph.line_getPath_complete input lay

theorem swapRoute_ring_exists {n} (input : MapCircuit U n) (lay : Layout n) :
    ∃ r, swapRoute (ConnectivityGraph.ring n) input lay = some r :=
  swapRoute_exists_of_paths _ ConnectivityGraph.ring_getPath_complete input lay

theorem swapRoute_grid_exists {rows cols} (input : MapCircuit U (rows*cols)) (lay : Layout (rows*cols)) :
    ∃ r, swapRoute (ConnectivityGraph.grid rows cols) input lay = some r :=
  swapRoute_exists_of_paths _ ConnectivityGraph.grid_getPath_complete input lay

theorem swapRoute_allToAll_exists {n} (input : MapCircuit U n) (lay : Layout n) :
    ∃ r, swapRoute (ConnectivityGraph.allToAll n) input lay = some r :=
  swapRoute_exists_of_paths _ ConnectivityGraph.allToAll_getPath_complete input lay

theorem routeAndDecompose_line_exists {n} (hadamard : U) (input : MapCircuit U n) (lay : Layout n) :
    ∃ r, routeAndDecompose (ConnectivityGraph.line n) hadamard input lay = some r :=
  routeAndDecompose_exists_of_paths _ hadamard ConnectivityGraph.line_getPath_complete input lay

theorem routeAndDecompose_ring_exists {n} (hadamard : U) (input : MapCircuit U n) (lay : Layout n) :
    ∃ r, routeAndDecompose (ConnectivityGraph.ring n) hadamard input lay = some r :=
  routeAndDecompose_exists_of_paths _ hadamard ConnectivityGraph.ring_getPath_complete input lay

theorem routeAndDecompose_grid_exists {rows cols} (hadamard : U)
    (input : MapCircuit U (rows*cols)) (lay : Layout (rows*cols)) :
    ∃ r, routeAndDecompose (ConnectivityGraph.grid rows cols) hadamard input lay = some r :=
  routeAndDecompose_exists_of_paths _ hadamard ConnectivityGraph.grid_getPath_complete input lay

theorem routeAndDecompose_allToAll_exists {n} (hadamard : U) (input : MapCircuit U n) (lay : Layout n) :
    ∃ r, routeAndDecompose (ConnectivityGraph.allToAll n) hadamard input lay = some r :=
  routeAndDecompose_exists_of_paths _ hadamard ConnectivityGraph.allToAll_getPath_complete input lay

namespace Full
/-- Arbitrary real-parameter Full programs also receive an actual routed result on connected hardware. -/
theorem mapToGraph_exists {n} (graph : ConnectivityGraph n)
    (hgraph : graph.toSimpleGraph.Preconnected) (c : Circuit n) (lay : Layout n) :
    ∃ r, mapToGraph graph c lay = some r :=
  by
    change ∃ r, routeAndDecompose graph (Gate.h : Gate 1) (toMapping c) lay = some r
    exact routeAndDecompose_exists graph (Gate.h : Gate 1) hgraph (toMapping c) lay

@[simp] theorem mapToGraph_isSome {n} (graph : ConnectivityGraph n)
    (hgraph : graph.toSimpleGraph.Preconnected) (c : Circuit n) (lay : Layout n) :
    (mapToGraph graph c lay).isSome = true := by
  obtain ⟨r,hr⟩ := mapToGraph_exists graph hgraph c lay
  simp [hr]
end Full

end VOQC
