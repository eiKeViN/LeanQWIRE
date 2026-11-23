/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VOQC.SwapRoute.Pipeline
public import VOQC.MappingGateSet.FullAdapter

/-! # Mapping regressions: real routes, rejected paths, directed words and independent validation -/

@[expose] public section
namespace VOQCTests.MappingRouting
open VOQC SQIR

/-- A one-direction three-wire line; undirected routing can traverse either direction. -/
def line3 : ConnectivityGraph 3 := ⟨fun a b => decide (a.val+1=b.val)⟩

def tag {n : Nat} : MapGate Bool n → Nat × List Nat
  | .single false q => (0,[q.val])
  | .single true q => (1,[q.val])
  | .cx a b _ => (2,[a.val,b.val])
  | .swap a b _ => (3,[a.val,b.val])

def tags {n : Nat} (c : MapCircuit Bool n) := List.map tag c

def snapshot (r : Mapped Bool 3) :=
  (tags r.gates,List.ofFn (fun q : Fin 3 => (r.layout q).val))

example : (swapRoute line3 ([.cx 0 2 (by decide)] : MapCircuit Bool 3) 1).map snapshot =
    some ([(3,[0,1]),(2,[1,2])],[1,0,2]) := by decide

/-- The instruction after the routed CNOT sees the evolved physical layout. -/
example : (swapRoute line3 ([.cx 0 2 (by decide),.single true 0] : MapCircuit Bool 3) 1).map snapshot =
    some ([(3,[0,1]),(2,[1,2]),(1,[1])],[1,0,2]) := by decide

/-- Wrong endpoints, repeated vertices and missing graph edges all reject untrusted paths. -/
example : (swapRouteWith line3 (fun _ _ => some [0,1])
    ([.cx 0 2 (by decide)] : MapCircuit Bool 3) 1).isNone = true := by decide
example : (swapRouteWith line3 (fun _ _ => some [0,1,0,1,2])
    ([.cx 0 2 (by decide)] : MapCircuit Bool 3) 1).isNone = true := by decide
example : (swapRouteWith line3 (fun _ _ => some [0,2])
    ([.cx 0 2 (by decide)] : MapCircuit Bool 3) 1).isNone = true := by decide
example : (pathToSwaps (U := Bool) ([0] : List (Fin 3)) 1).isNone = true := by decide

example : (orientCx line3 false 1 0 (by decide)).map tags =
    some [(0,[1]),(0,[0]),(2,[0,1]),(0,[1]),(0,[0])] := by decide
example : (decomposeMappingGate line3 false (.swap 0 1 (by decide))).map tags =
    some [(2,[0,1]),(0,[1]),(0,[0]),(2,[0,1]),(0,[1]),(0,[0]),(2,[0,1])] := by decide
example : (decomposeMappingGate (ConnectivityGraph.allToAll 3) false
    (.swap 0 1 (by decide))).map (fun c => c.length) = some 3 := by decide
example : (orientCx line3 false 0 2 (by decide)).isNone = true := by decide

/-- SWAP/CX cancellation crosses a spectator instruction and accepts swapped SWAP operands. -/
example : tags (cancelCnotsWithSwaps
    ([.cx 0 1 (by decide),.single false 2,.swap 1 0 (by decide)] : MapCircuit Bool 3)) =
    [(0,[2]),(2,[1,0]),(2,[0,1])] := by decide
example : tags (cancelCnotsWithSwaps
    ([.swap 0 1 (by decide),.single false 2,.cx 1 0 (by decide)] : MapCircuit Bool 3)) =
    [(0,[2]),(2,[1,0]),(2,[0,1])] := by decide
example : tags (cancelCnotsWithSwaps
    ([.cx 0 1 (by decide),.single false 2,.cx 0 1 (by decide)] : MapCircuit Bool 3)) =
    [(0,[2])] := by decide
example : tags (cancelCnotsWithSwaps
    ([.swap 0 1 (by decide),.swap 1 0 (by decide)] : MapCircuit Bool 3)) = [] := by decide
example : tags (cancelCnotsWithSwaps
    ([.cx 0 1 (by decide),.single false 0,.swap 0 1 (by decide)] : MapCircuit Bool 3)) =
    [(2,[0,1]),(0,[0]),(3,[0,1])] := by decide

example : matchCommuting (fun a b : Bool => decide (a=b))
    ([.single false 0,.single true 2] : MapCircuit Bool 3)
    [.single true 2,.single false 0] = true := by decide
example : matchCommuting (fun a b : Bool => decide (a=b))
    ([.single false 0,.single true 0] : MapCircuit Bool 3)
    [.single true 0,.single false 0] = false := by decide
example : (checkSwapEquivalence (fun a b : Bool => decide (a=b))
    ([.cx 0 2 (by decide)] : MapCircuit Bool 3)
    [.swap 0 1 (by decide),.cx 1 2 (by decide)] 1 1).isSome = true := by decide
example : (checkSwapEquivalence (fun a b : Bool => decide (a=b))
    ([.cx 0 2 (by decide)] : MapCircuit Bool 3)
    [.swap 0 1 (by decide),.cx 2 1 (by decide)] 1 1).isNone = true := by decide

example : checkConstraints line3 ([.cx 0 1 (by decide)] : MapCircuit Bool 3) = true := rfl
example : checkConstraints line3 ([.cx 1 0 (by decide)] : MapCircuit Bool 3) = false := rfl
example : checkConstraints line3 ([.swap 0 1 (by decide)] : MapCircuit Bool 3) = false := rfl

noncomputable def eval : Bool → Matrix.unitaryGroup Bool ℂ
  | false => qubitUnitary Qubit.H
  | true => qubitUnitary Qubit.X

/-- The accepted route-and-decompose result is an operator identity on the whole register. -/
example (out : Mapped Bool 3)
    (h : routeAndDecompose line3 false [.cx 0 2 (by decide),.single true 0] 1 = some out) :
    out.gates.matrix eval = Layout.matrix out.layout *
      MapCircuit.matrix eval [.cx 0 2 (by decide),.single true 0] := by
  simpa using (routeAndDecompose_sound eval false rfl line3 _ 1 out h).1

/-- A nonidentity input frame is retained in the same full-register theorem. -/
example (lay : Layout 3) (out : Mapped Bool 3)
    (h : routeAndDecompose line3 false [.single false 2,.cx 2 0 (by decide)] lay = some out) :
    out.gates.matrix eval * Layout.matrix lay = Layout.matrix out.layout *
      MapCircuit.matrix eval [.single false 2,.cx 2 0 (by decide)] :=
  (routeAndDecompose_sound eval false rfl line3 _ lay out h).1

#print axioms VOQC.routeAndDecompose_sound
#print axioms VOQC.cancelCnotsWithSwaps_sound
#print axioms VOQC.checkSwapEquivalence_sound
#print axioms VOQC.Full.mappingToNative_matrix

end VOQCTests.MappingRouting
