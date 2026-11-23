/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import VOQC.SwapRoute.Totality

@[expose] public section
namespace VOQCTests.MappingTotality
open VOQC

private abbrev input : MapCircuit Unit 4 := [.cx 0 3 (by decide)]
private def code : MapGate Unit 4 → Nat × Nat × Nat
  | .single _ q => (0,q.val,q.val)
  | .cx a b _ => (1,a.val,b.val)
  | .swap a b _ => (2,a.val,b.val)

/-- The total router actually emits the two required SWAPs followed by the relocated CNOT. -/
example : ((swapRoute (ConnectivityGraph.line 4) input 1).map
    (fun r => List.map code r.gates)) = some [(2,0,1),(2,1,2),(1,2,3)] := by decide
example : ((swapRoute (ConnectivityGraph.line 4) input 1).map
    (fun r => Layout.toList r.layout)) = some [1,2,0,3] := by decide
example : ((routeAndDecompose (ConnectivityGraph.line 4) () input 1).map
    (fun r => List.map code r.gates)) =
      some [(1,0,1),(1,1,0),(1,0,1),(1,1,2),(1,2,1),(1,1,2),(1,2,3)] := by decide

private abbrev disconnected : ConnectivityGraph 4 := ⟨fun _ _ => false⟩
example : swapRoute disconnected input 1 = none := by decide
example : swapRouteWith (ConnectivityGraph.line 4) (fun a b => some [a,b]) input 1 = none := by decide

/-- Universal completion applies to arbitrary instructions and nonidentity initial layouts. -/
example {n} (graph : ConnectivityGraph n) (hg : graph.toSimpleGraph.Preconnected)
    (c : MapCircuit Unit n) (lay : Layout n) : (swapRoute graph c lay).isSome = true :=
  swapRoute_isSome graph hg c lay
example {n} (graph : ConnectivityGraph n) (hg : graph.toSimpleGraph.Preconnected)
    (c : MapCircuit Unit n) (lay : Layout n) :
    (routeAndDecompose graph () c lay).isSome = true := routeAndDecompose_isSome graph () hg c lay

example {n} (c : MapCircuit Unit n) (lay : Layout n) :
    ∃ r, routeAndDecompose (ConnectivityGraph.ring n) () c lay = some r :=
  routeAndDecompose_ring_exists () c lay
example {rows cols} (c : MapCircuit Unit (rows*cols)) (lay : Layout (rows*cols)) :
    ∃ r, routeAndDecompose (ConnectivityGraph.grid rows cols) () c lay = some r :=
  routeAndDecompose_grid_exists () c lay
example {n} (c : MapCircuit Unit n) (lay : Layout n) :
    ∃ r, routeAndDecompose (ConnectivityGraph.allToAll n) () c lay = some r :=
  routeAndDecompose_allToAll_exists () c lay

/-- Even Full programs with arbitrary real parameters have an actual physical result. -/
example {n} (graph : ConnectivityGraph n) (hg : graph.toSimpleGraph.Preconnected)
    (c : Full.Circuit n) (lay : Layout n) : (Full.mapToGraph graph c lay).isSome = true :=
  Full.mapToGraph_isSome graph hg c lay

/-- Existence and semantic correctness are supplied together, including every quantum coherence. -/
example {n} (graph : ConnectivityGraph n) (hg : graph.toSimpleGraph.Preconnected)
    (c : MapCircuit Unit n) (lay : Layout n) :
    ∃ r, routeAndDecompose graph () c lay = some r ∧
      r.gates.matrix (fun _ => SQIR.qubitUnitary Qubit.H) * Layout.matrix lay =
        Layout.matrix r.layout * c.matrix (fun _ => SQIR.qubitUnitary Qubit.H) ∧
      RespectsDirected graph r.gates :=
  routeAndDecompose_total (fun _ => SQIR.qubitUnitary Qubit.H) () rfl graph hg c lay

end VOQCTests.MappingTotality
