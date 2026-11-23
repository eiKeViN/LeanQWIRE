/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VOQC.Main.Optimization
public import VOQC.MappingGateSet.FullAdapter
public import VOQC.GreedyLayout.Mapping
public import VOQC.ConnectivityGraph.Shapes

/-! # Full-circuit layout, routing and independent validation wrappers

Named SWAPs stay SWAPs until the mapping stage, so swap removal and independent validation see
the same source operations. The emitted final Full list contains actual native instructions;
its exact permutation frames and directed-edge certificate are retained in the result.
-/

@[expose] public section
namespace VOQC.Main
open SQIR
set_option backward.isDefEq.respectTransparency false

noncomputable def toMappingApp {n : Nat} : Full.App n → MapCircuit (Full.Gate 1) n
  | .app .swap qs => [.swap (qs.at 0) (qs.at 1) (qs.ne 0 1 (by decide))]
  | .app g qs => Full.nativeToMapping (Full.lowerApp g qs)

noncomputable def toMapping {n : Nat} (c : Full.Circuit n) : MapCircuit (Full.Gate 1) n :=
  c.flatMap toMappingApp

theorem toMappingApp_matrix {n : Nat} (a : Full.App n) :
    (toMappingApp a).matrix Full.singleMatrix = (Full.gateSet.lowerApp a).matrix := by
  cases a with
  | app g qs =>
    cases g <;> try exact Full.nativeToMapping_matrix _
    simp only [toMappingApp,MapCircuit.matrix_cons,MapCircuit.matrix_nil,one_mul]
    change Layout.matrix (Equiv.swap (qs.at 0) (qs.at 1)) =
      (UnitaryProgram.SWAP (qs.at 0) (qs.at 1) (qs.ne 0 1 (by decide))).lower.matrix
    rw [UnitaryProgram.lower_correct]
    exact Layout.matrix_swap_eq_program _ _ _

theorem toMapping_matrix {n : Nat} (c : Full.Circuit n) :
    (toMapping c).matrix Full.singleMatrix = Full.matrix c := by
  induction c with
  | nil => rfl
  | cons a tail ih =>
    change (toMappingApp a ++ toMapping tail).matrix Full.singleMatrix =
      (Full.gateSet.lowerApp a ++ Full.lower tail).matrix
    rw [MapCircuit.matrix_append,NativeCircuit.matrix_append,toMappingApp_matrix,ih]
    rfl

noncomputable def emitMapping {n : Nat} (c : MapCircuit (Full.Gate 1) n) : Full.Circuit n :=
  Full.ofIBM (IBM.ofNative (Full.mappingToNative c))

@[simp] theorem emitMapping_matrix {n : Nat} (c : MapCircuit (Full.Gate 1) n) :
    Full.matrix (emitMapping c) = c.matrix Full.singleMatrix := by
  simp only [emitMapping,Full.ofIBM_matrix,IBM.matrix_ofNative,Full.mappingToNative_matrix]

theorem emitMapping_respects {n : Nat} (graph : ConnectivityGraph n)
    (c : MapCircuit (Full.Gate 1) n) (h : RespectsDirected graph c) :
    FullRespects (fun a b => graph.edge a b = true) (emitMapping c) := by
  simpa only [FullRespects,emitMapping,Full.ofIBM_lower,IBM.lower_ofNative] using
    Full.mappingToNative_respects graph c h

structure MappedCircuit (n : Nat) where
  gates : Full.Circuit n
  layout : Layout n

noncomputable def emitMapped {n : Nat} (out : Mapped (Full.Gate 1) n) : MappedCircuit n :=
  ⟨emitMapping out.gates,out.layout⟩

/-- The pre-decomposition router still exposes source SWAPs and an explicit final layout. -/
noncomputable def swapRoute {n : Nat} (graph : ConnectivityGraph n)
    (c : Full.Circuit n) (lay : Layout n) : Option (Mapped (Full.Gate 1) n) :=
  VOQC.swapRoute graph (toMapping c) lay

theorem swapRoute_correct {n : Nat} (graph : ConnectivityGraph n) (c : Full.Circuit n)
    (lay : Layout n) (out : Mapped (Full.Gate 1) n) (h : swapRoute graph c lay = some out) :
    out.gates.matrix Full.singleMatrix * Layout.matrix lay = Layout.matrix out.layout * Full.matrix c ∧
      RespectsUndirected graph out.gates := by
  simpa only [toMapping_matrix] using VOQC.swapRoute_sound Full.singleMatrix graph (toMapping c) lay out h

noncomputable def decomposeSwaps {n : Nat} (graph : ConnectivityGraph n)
    (c : MapCircuit (Full.Gate 1) n) : Option (Full.Circuit n) :=
  (decomposeSwapsAndCnots graph .h c).map emitMapping

theorem decomposeSwaps_correct {n : Nat} (graph : ConnectivityGraph n)
    (c : MapCircuit (Full.Gate 1) n) (out : Full.Circuit n)
    (h : decomposeSwaps graph c = some out) :
    Full.matrix out = c.matrix Full.singleMatrix ∧ FullRespects (fun a b => graph.edge a b = true) out := by
  cases hd : decomposeSwapsAndCnots graph .h c with
  | none => simp [decomposeSwaps,hd] at h
  | some r =>
    have he : emitMapping r = out := by simpa [decomposeSwaps,hd] using h
    rw [←he]
    have hs := decomposeSwapsAndCnots_sound Full.singleMatrix .h rfl graph c r hd
    exact ⟨(emitMapping_matrix r).trans hs.1,emitMapping_respects graph r hs.2⟩

/-- The complete source routing/decomposition workflow, with actual Full output. -/
noncomputable def routeAndDecompose {n : Nat} (graph : ConnectivityGraph n)
    (c : Full.Circuit n) (lay : Layout n) : Option (MappedCircuit n) :=
  (VOQC.routeAndDecompose graph .h (toMapping c) lay).map emitMapped

theorem routeAndDecompose_correct {n : Nat} (graph : ConnectivityGraph n) (c : Full.Circuit n)
    (lay : Layout n) (out : MappedCircuit n) (h : routeAndDecompose graph c lay = some out) :
    Full.matrix out.gates * Layout.matrix lay = Layout.matrix out.layout * Full.matrix c ∧
      FullRespects (fun a b => graph.edge a b = true) out.gates := by
  cases hr : VOQC.routeAndDecompose graph .h (toMapping c) lay with
  | none => simp [routeAndDecompose,hr] at h
  | some r =>
    have he : emitMapped r = out := by simpa [routeAndDecompose,hr] using h
    rw [←he]
    have hs := VOQC.routeAndDecompose_sound Full.singleMatrix .h rfl graph (toMapping c) lay r hr
    exact ⟨by simpa only [emitMapped,emitMapping_matrix,toMapping_matrix] using hs.1,
      emitMapping_respects graph r.gates hs.2⟩

noncomputable def greedyLayout {n : Nat} (c : Full.Circuit n) (graph : ConnectivityGraph n) : Layout n :=
  GreedyLayout.forCircuit (toMapping c) graph

def trivialLayout (n : Nat) : Layout n := 1
def listToLayout (n : Nat) (xs : List Nat) : Option (Layout n) := Layout.checkList xs
def layoutToList {n : Nat} (lay : Layout n) : List Nat := Layout.toList lay

@[simp] theorem listToLayout_roundtrip {n : Nat} (lay : Layout n) :
    listToLayout n (layoutToList lay) = some lay := Layout.checkList_roundtrip lay

def makeLnn := ConnectivityGraph.line
def makeLnnRing := ConnectivityGraph.ring
def makeGrid := ConnectivityGraph.grid

def graphFromCouplingMap (n : Nat) (edges : List (Nat × Nat)) : ConnectivityGraph n :=
  ⟨fun a b => decide ((a.val,b.val) ∈ edges)⟩

def pathFinding {n : Nat} (graph : ConnectivityGraph n) := graph.getPath

theorem pathFinding_valid {n : Nat} (graph : ConnectivityGraph n) (a b : Fin n)
    (p : List (Fin n)) (h : pathFinding graph a b = some p) : graph.ValidPath a b p :=
  graph.getPath_valid a b p h

/-- Physical SWAPs disappear into the returned layout rather than being dropped semantically. -/
noncomputable def removeSwaps {n : Nat} (c : Full.Circuit n) (lay : Layout n) : MappedCircuit n :=
  emitMapped (VOQC.removeSwaps (toMapping c) lay)

theorem removeSwaps_correct {n : Nat} (c : Full.Circuit n) (lay : Layout n) :
    Full.matrix c * Layout.matrix lay =
      Layout.matrix (removeSwaps c lay).layout * Full.matrix (removeSwaps c lay).gates := by
  simpa only [removeSwaps,emitMapped,emitMapping_matrix,toMapping_matrix] using
    VOQC.removeSwaps_sound Full.singleMatrix (toMapping c) lay

noncomputable def checkSwapEquivalence {n : Nat} (a b : Full.Circuit n)
    (inputA inputB : Layout n) : Option (Layout n × Layout n) :=
  Full.validateMapping (toMapping a) (toMapping b) inputA inputB

theorem checkSwapEquivalence_correct {n : Nat} (a b : Full.Circuit n)
    (inputA inputB finalA finalB : Layout n)
    (h : checkSwapEquivalence a b inputA inputB = some (finalA,finalB)) :
    (Layout.matrix finalA)⁻¹ * Full.matrix a * Layout.matrix inputA =
      (Layout.matrix finalB)⁻¹ * Full.matrix b * Layout.matrix inputB := by
  simpa only [toMapping_matrix] using Full.validateMapping_sound (toMapping a) (toMapping b)
    inputA inputB finalA finalB h

noncomputable def checkConstraints {n : Nat} (graph : ConnectivityGraph n) (c : Full.Circuit n) : Bool :=
  VOQC.checkConstraints graph (toMapping c)

theorem checkConstraints_correct {n : Nat} (graph : ConnectivityGraph n) (c : Full.Circuit n)
    (h : checkConstraints graph c = true) : RespectsDirected graph (toMapping c) :=
  (VOQC.checkConstraints_iff graph (toMapping c)).mp h

end VOQC.Main
