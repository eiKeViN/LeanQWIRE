/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VOQC.SwapRoute.Basic
public import VOQC.MappingConstraints.Basic

/-! # Checked topology-aware routing

The path callback is untrusted: its output is checked against the graph, endpoints and simplicity
condition before any result is accepted. The produced physical instruction list is checked
independently for undirected connectivity as a final executable postcondition.
-/

@[expose] public section
namespace VOQC
open SQIR
variable {U : Type}

def swapRouteWith {n : Nat} (graph : ConnectivityGraph n)
    (findPath : Fin n → Fin n → Option (List (Fin n)))
    (input : MapCircuit U n) (lay : Layout n) : Option (Mapped U n) := do
  let r ← swapRouteUsing findPath graph.checkPath input lay
  if checkUndirected graph r.gates then some r else none

def swapRoute {n : Nat} (graph : ConnectivityGraph n)
    (input : MapCircuit U n) (lay : Layout n) : Option (Mapped U n) :=
  swapRouteWith graph graph.getPath input lay

theorem swapRouteWith_sound (eval : U → Matrix.unitaryGroup Bool ℂ) {n : Nat}
    (graph : ConnectivityGraph n) (findPath : Fin n → Fin n → Option (List (Fin n)))
    (input : MapCircuit U n) (lay : Layout n) (out : Mapped U n)
    (h : swapRouteWith graph findPath input lay = some out) :
    out.gates.matrix eval * Layout.matrix lay = Layout.matrix out.layout * input.matrix eval ∧
      RespectsUndirected graph out.gates := by
  unfold swapRouteWith at h
  cases hr : swapRouteUsing findPath graph.checkPath input lay with
  | none => simp [hr] at h
  | some r =>
    simp only [hr,Option.bind_eq_bind,Option.bind_some] at h
    split_ifs at h with hc
    · cases h
      exact ⟨swapRouteUsing_sound eval findPath graph.checkPath input lay out hr,
        (checkUndirected_iff graph out.gates).mp hc⟩

theorem swapRoute_sound (eval : U → Matrix.unitaryGroup Bool ℂ) {n : Nat}
    (graph : ConnectivityGraph n) (input : MapCircuit U n) (lay : Layout n) (out : Mapped U n)
    (h : swapRoute graph input lay = some out) :
    out.gates.matrix eval * Layout.matrix lay = Layout.matrix out.layout * input.matrix eval ∧
      RespectsUndirected graph out.gates := swapRouteWith_sound eval graph graph.getPath input lay out h

end VOQC
