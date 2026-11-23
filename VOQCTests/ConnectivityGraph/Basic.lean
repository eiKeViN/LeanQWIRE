/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
import all Init.Data.List.Sort.Basic
public import VOQC.ConnectivityGraph.Shapes
public import VOQC.ConnectivityGraph.Checking
public import VOQC.ConnectivityGraph.Preferences

attribute [local semireducible] List.mergeSort List.merge

@[expose] public section
namespace VOQCTests.ConnectivityGraph
open VOQC VOQC.ConnectivityGraph

example : ((line 4).getPath 0 3).map (List.map Fin.val) = some [0,1,2,3] := by cbv
example : ((line 4).getPath 3 0).map (List.map Fin.val) = some [3,2,1,0] := by cbv
example : ((ring 5).getPath 0 4).map (List.map Fin.val) = some [0,4] := by cbv
example : ((grid 2 3).getPath 0 5).map (List.map Fin.val) = some [0,1,2,5] := by cbv
example : ((allToAll 5).getPath 0 4).map (List.map Fin.val) = some [0,4] := by cbv
example : ((line 4).getPath 2 2).map (List.map Fin.val) = some [2] := by cbv

private abbrev disconnected : ConnectivityGraph 3 := ⟨fun _ _ => false⟩
example : disconnected.getPath 0 2 = none := by cbv
/-- A one-way hardware edge still gives a route in the undirected routing graph. -/
private abbrev forwardLine : ConnectivityGraph 4 := ⟨fun a b => decide (a.val+1=b.val)⟩
example : (forwardLine.getPath 3 0).map (List.map Fin.val) = some [3,2,1,0] := by cbv

example : ((line 4).checkRawPath 0 3 [0,1,2,3]).isSome = true := by cbv
example : (line 4).checkRawPath 0 3 [0,1,4,3] = none := by cbv
example : (line 4).checkRawPath 0 3 [0,2,3] = none := by cbv
example : (line 4).checkRawPath 0 3 [0,1,2] = none := by cbv
/-- The source permits a detour revisiting the start, provided the target occurs only last. -/
example : ((line 3).checkRawPath 0 2 [0,1,0,1,2]).isSome = true := by cbv
example : (line 3).checkRawPath 0 2 [0,1,2,1,2] = none := by cbv
example : (line 3).checkRawPath 0 0 [0] = none := by cbv

example {rows cols} (a b : Fin (rows*cols)) :
    ((grid rows cols).getPath a b).isSome = true := grid_getPath_complete a b
example {n} (g : ConnectivityGraph n) (a b : Fin n) (p q : List (Fin n))
    (hp : g.getPath a b = some p) (hq : g.ValidPath a b q) : p.length ≤ q.length :=
  getPath_shortest g a b p q hp hq
example : ((line 4).preferences none).map Fin.val = [2,1,3,0] := by cbv
example : ((line 4).preferences (some 2)).map Fin.val = [1,3,0] := by cbv

end VOQCTests.ConnectivityGraph
