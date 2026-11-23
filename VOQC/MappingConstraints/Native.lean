/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.UnitarySem.Native

/-! # The ordered directed CNOT trace of native gate lists -/

@[expose] public section
namespace VOQC
open SQIR

def nativeCnotEdges {n} (c : NativeCircuit n) : List (Fin n × Fin n) :=
  c.filterMap (fun | .single .. => none | .cnot c t _ => some (c,t))

@[simp] theorem nativeCnotEdges_append {n} (a b : NativeCircuit n) :
    nativeCnotEdges (a ++ b) = nativeCnotEdges a ++ nativeCnotEdges b := List.filterMap_append

@[simp] theorem nativeCnotEdges_single {n} (q : Fin n) (a b c : ℝ) (tail : NativeCircuit n) :
    nativeCnotEdges (.single q a b c :: tail) = nativeCnotEdges tail := rfl

@[simp] theorem nativeCnotEdges_cnot {n} (c t : Fin n) (hct : c ≠ t) (tail : NativeCircuit n) :
    nativeCnotEdges (.cnot c t hct :: tail) = (c,t) :: nativeCnotEdges tail := rfl

def NativeRespects {n} (edge : Fin n → Fin n → Prop) (c : NativeCircuit n) : Prop :=
  ∀ g ∈ c,match g with | .single .. => True | .cnot c t _ => edge c t

theorem nativeRespects_iff_edges {n} (edge : Fin n → Fin n → Prop) (c : NativeCircuit n) :
    NativeRespects edge c ↔ ∀ e ∈ nativeCnotEdges c,edge e.1 e.2 := by
  induction c with
  | nil => simp [NativeRespects,nativeCnotEdges]
  | cons g tail ih => cases g <;> simp_all [NativeRespects,nativeCnotEdges]

theorem nativeRespects_of_edges {n} {a b : NativeCircuit n} (edge : Fin n → Fin n → Prop)
    (he : nativeCnotEdges a = nativeCnotEdges b) (h : NativeRespects edge a) : NativeRespects edge b := by
  simpa only [nativeRespects_iff_edges,he] using h

end VOQC
