/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VOQC.Main.Pipeline
public import VOQC.SwapRoute.Totality

/-! # Exact success domains for the complete public optimization/mapping workflows

Connected hardware accepts every mathematical real-angle input through the available optimizer.
The strict source workflow succeeds exactly when exact rational-angle conversion is defined.
-/

@[expose] public section
namespace VOQC.Main
set_option backward.isDefEq.respectTransparency false

/-- The Full-output mapping wrapper preserves the connected router's unconditional success. -/
theorem routeAndDecompose_exists {n} (graph : ConnectivityGraph n)
    (hg : graph.toSimpleGraph.Preconnected) (c : Full.Circuit n) (lay : Layout n) :
    ∃ out, routeAndDecompose graph c lay = some out := by
  obtain ⟨out,ho⟩ := VOQC.routeAndDecompose_exists graph (Full.Gate.h : Full.Gate 1) hg (toMapping c) lay
  exact ⟨emitMapped out, by simp [routeAndDecompose,ho]⟩

/-- Every real-angle input receives an actual optimized physical result on connected hardware. -/
theorem optimizeAndMapAvailable_exists {n} (graph : ConnectivityGraph n)
    (hg : graph.toSimpleGraph.Preconnected) (c : Full.Circuit n) :
    ∃ out, optimizeAndMapAvailable graph c = some out := by
  obtain ⟨out,ho⟩ := routeAndDecompose_exists graph hg (optimizeAvailable c) (greedyLayout c graph)
  exact ⟨⟨optimizeAvailable out.gates,out.layout⟩, by simp [optimizeAndMapAvailable,ho]⟩

@[simp] theorem optimizeAndMapAvailable_isSome {n} (graph : ConnectivityGraph n)
    (hg : graph.toSimpleGraph.Preconnected) (c : Full.Circuit n) :
    (optimizeAndMapAvailable graph c).isSome = true := by
  obtain ⟨out,ho⟩ := optimizeAndMapAvailable_exists graph hg c
  simp [ho]

/-- The strict workflow's actual result exists for every input in the exact rational domain. -/
theorem optimizeAndMap_exists {n} (graph : ConnectivityGraph n)
    (hg : graph.toSimpleGraph.Preconnected) (c : Full.Circuit n) (hc : Full.RationalDomain c) :
    ∃ out, optimizeAndMap graph c = some out := by
  have hn : (optimizeNam c).isSome = true := (onRzQ_isSome VOQC.optimizeNam c).mpr hc
  cases hl : optimizeNam c with
  | none => simp [hl] at hn
  | some logical =>
    obtain ⟨physical,hp⟩ := routeAndDecompose_exists graph hg logical (greedyLayout c graph)
    exact ⟨⟨optimizeAvailable physical.gates,physical.layout⟩, by simp [optimizeAndMap,hl,hp]⟩

/-- Hardware connectedness leaves precisely the exact rational-angle conversion domain. -/
theorem optimizeAndMap_isSome {n} (graph : ConnectivityGraph n)
    (hg : graph.toSimpleGraph.Preconnected) (c : Full.Circuit n) :
    (optimizeAndMap graph c).isSome = true ↔ Full.RationalDomain c := by
  constructor
  · intro h
    cases hl : optimizeNam c with
    | none => simp [optimizeAndMap,hl] at h
    | some logical =>
      apply (onRzQ_isSome VOQC.optimizeNam c).mp
      change (optimizeNam c).isSome = true
      simp [hl]
  · intro hc
    obtain ⟨out,ho⟩ := optimizeAndMap_exists graph hg c hc
    simp [ho]

/-- The available workflow supplies success, its witnessed unit-modulus phase, and hardware edges. -/
theorem optimizeAndMapAvailable_total {n} (graph : ConnectivityGraph n)
    (hg : graph.toSimpleGraph.Preconnected) (c : Full.Circuit n) :
    ∃ out, optimizeAndMapAvailable graph c = some out ∧
      (∃ z : ℂ,z * star z = 1 ∧
        (Full.matrix out.gates * Layout.matrix (greedyLayout c graph)).val =
          z • (Layout.matrix out.layout * Full.matrix c).val) ∧
      FullRespects (fun a b => graph.edge a b = true) out.gates := by
  obtain ⟨out,ho⟩ := optimizeAndMapAvailable_exists graph hg c
  exact ⟨out,ho,optimizeAndMapAvailable_correct graph c out ho⟩

/-- The strict workflow supplies the same full semantic guarantee on its exact input domain. -/
theorem optimizeAndMap_total {n} (graph : ConnectivityGraph n)
    (hg : graph.toSimpleGraph.Preconnected) (c : Full.Circuit n) (hc : Full.RationalDomain c) :
    ∃ out, optimizeAndMap graph c = some out ∧
      (∃ z : ℂ,z * star z = 1 ∧
        (Full.matrix out.gates * Layout.matrix (greedyLayout c graph)).val =
          z • (Layout.matrix out.layout * Full.matrix c).val) ∧
      FullRespects (fun a b => graph.edge a b = true) out.gates := by
  obtain ⟨out,ho⟩ := optimizeAndMap_exists graph hg c hc
  exact ⟨out,ho,optimizeAndMap_correct graph c out ho⟩

end VOQC.Main
