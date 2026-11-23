/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
import all Init.Data.List.Sort.Basic
public import VOQC.GreedyLayout.Mapping
public import VOQC.GreedyLayout.Invariants

attribute [local semireducible] List.mergeSort List.merge

@[expose] public section
namespace VOQCTests.GreedyLayout
open VOQC VOQC.GreedyLayout

private abbrev placed : Layout 4 := greedy [(0,3)] (ConnectivityGraph.line 4).preferences

/-- The interacting endpoints are really placed together; completion is a nonidentity permutation. -/
example : Layout.toList placed = [1,3,0,2] := by cbv
example : (ConnectivityGraph.line 4).adjacent (placed 0) (placed 3) = true := by cbv
example : placed 0 ≠ 0 := by cbv
example : Layout.toList (greedy [(0,3)] (fun _ => ([] : List (Fin 4)))) = [0,1,2,3] := by cbv
example : Layout.toList (greedy [(0,3)] (fun _ => ([2] : List (Fin 4)))) = [2,1,0,3] := by cbv

private abbrev placedState : State 4 := allocate (empty 4) 0 [2,1,3,0]
example : findPhysical placedState 0 = some 2 := by cbv
example : findPhysical placedState 1 = none := by cbv
example : findLogical placedState 2 = some 0 := by cbv
example : findLogical placedState 0 = none := by cbv
example : (allocate placedState 3 [2,1,3,0]).layout 0 = 2 := by cbv
example : (allocate placedState 3 [2,1,3,0]).layout 3 = 1 := by cbv

private abbrev gates : MapCircuit Unit 4 :=
  [.single () 1, .cx 0 3 (by decide), .swap 1 2 (by decide), .cx 3 2 (by decide)]
example : interactions gates = [(0,3),(3,2)] := by cbv
example : Layout.toList (forCircuit gates (ConnectivityGraph.line 4)) = [2,3,0,1] := by cbv

example (c : SQIR.Circuit 4) :
    (c.relabel placed).matrix * Layout.matrix placed = Layout.matrix placed * c.matrix :=
  greedy_matrix_intertwining [(0,3)] (ConnectivityGraph.line 4).preferences c

example (prefs : Preferences 4) (pairs : List (Fin 4 × Fin 4)) (q : Fin 4) :
    (greedy pairs prefs).symm (greedy pairs prefs q) = q := greedy_inverse pairs prefs q

end VOQCTests.GreedyLayout
