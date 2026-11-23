/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VOQC.GreedyLayout.Basic
public import VOQC.ConnectivityGraph.Preferences
public import VOQC.MappingGateSet.Basic

/-! # Source mapping-circuit bridge for greedy initial placement -/

@[expose] public section
namespace VOQC.GreedyLayout

/-- Like the pinned source, only CNOT interactions influence the initial placement order. -/
def interactions {U : Type} {n} (c : MapCircuit U n) : List (Fin n × Fin n) :=
  c.filterMap fun g => match g with
    | .cx a b _ => some (a,b)
    | _ => none

/-- Greedy placement for actual mapping-stage gate lists and concrete hardware preferences. -/
def forCircuit {U : Type} {n} (c : MapCircuit U n) (g : VOQC.ConnectivityGraph n) : VOQC.Layout n :=
  greedy (interactions c) g.preferences

@[simp] theorem forCircuit_inverse {U : Type} {n} (c : MapCircuit U n)
    (g : VOQC.ConnectivityGraph n) (q : Fin n) :
    (forCircuit c g).symm (forCircuit c g q) = q := (forCircuit c g).symm_apply_apply q

end VOQC.GreedyLayout
