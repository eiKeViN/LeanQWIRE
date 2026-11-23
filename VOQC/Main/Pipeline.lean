/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VOQC.Main.Mapping

/-! # Verified composition of optimization and physical mapping

The final statement retains both the witnessed global phase and the input/output layout frames.
Directed connectivity survives the actual final optimizer, rather than a hypothetical rewrite.
-/

@[expose] public section
namespace VOQC.Main
open SQIR
set_option backward.isDefEq.respectTransparency false

noncomputable def optimizeAndMap {n : Nat} (graph : ConnectivityGraph n) (c : Full.Circuit n) :
    Option (MappedCircuit n) := do
  let logical ← optimizeNam c
  let physical ← routeAndDecompose graph logical (greedyLayout c graph)
  pure ⟨optimizeAvailable physical.gates,physical.layout⟩

theorem optimizeAndMap_correct {n : Nat} (graph : ConnectivityGraph n) (c : Full.Circuit n)
    (out : MappedCircuit n) (h : optimizeAndMap graph c = some out) :
    (∃ z : ℂ,z * star z = 1 ∧
      (Full.matrix out.gates * Layout.matrix (greedyLayout c graph)).val =
        z • (Layout.matrix out.layout * Full.matrix c).val) ∧
      FullRespects (fun a b => graph.edge a b = true) out.gates := by
  cases hl : optimizeNam c with
  | none => simp [optimizeAndMap,hl,Option.bind_eq_bind] at h
  | some logical =>
    cases hp : routeAndDecompose graph logical (greedyLayout c graph) with
    | none => simp [optimizeAndMap,hl,hp,Option.bind_eq_bind] at h
    | some physical =>
      have he : (⟨optimizeAvailable physical.gates,physical.layout⟩ : MappedCircuit n) = out := by
        simpa [optimizeAndMap,hl,hp,Option.bind_eq_bind] using h
      rw [←he]
      have hr := routeAndDecompose_correct graph logical (greedyLayout c graph) physical hp
      refine ⟨?_,optimizeAvailable_respects _ _ hr.2⟩
      rcases optimizeNam_correct c logical hl with ⟨z,hz,hzEq⟩
      rcases optimizeAvailable_correct physical.gates with ⟨w,hw,hwEq⟩
      simp only [Full.toProgram_matrix] at hzEq hwEq
      refine ⟨w*z,?_,?_⟩
      · calc
          (w*z)*star (w*z) = (w*star w)*(z*star z) := by simp only [star_mul];ring
          _ = 1 := by rw [hw,hz,mul_one]
      · have hrEq := congrArg Subtype.val hr.1
        simp only [Matrix.UnitaryGroup.mul_val] at hrEq ⊢
        rw [hwEq,Matrix.smul_mul,hrEq,hzEq,Matrix.mul_smul,smul_smul]

/-- The whole workflow rejects malformed external operands before touching mathematical angles. -/
noncomputable def optimizeAndMapRaw {n : Nat} (graph : ConnectivityGraph n)
    (c : List (RawApplication Full.Gate)) : Option (List (RawApplication Full.Gate) × Layout n) := do
  let checked ← VOQC.checkList n c
  let out ← optimizeAndMap graph checked
  pure (eraseList out.gates,out.layout)

@[simp] theorem optimizeAndMapRaw_erase {n : Nat} (graph : ConnectivityGraph n) (c : Full.Circuit n) :
    optimizeAndMapRaw graph (eraseList c) =
      (optimizeAndMap graph c).map (fun out => (eraseList out.gates,out.layout)) := by
  simp only [optimizeAndMapRaw,checkList_erase,Option.bind_eq_bind,Option.bind_some]
  cases optimizeAndMap graph c <;> rfl

/-- Optimization and routing for every real-angle input, with proved IBM fallback as needed. -/
noncomputable def optimizeAndMapAvailable {n : Nat} (graph : ConnectivityGraph n) (c : Full.Circuit n) :
    Option (MappedCircuit n) :=
  (routeAndDecompose graph (optimizeAvailable c) (greedyLayout c graph)).map
    (fun physical => ⟨optimizeAvailable physical.gates,physical.layout⟩)

theorem optimizeAndMapAvailable_correct {n : Nat} (graph : ConnectivityGraph n) (c : Full.Circuit n)
    (out : MappedCircuit n) (h : optimizeAndMapAvailable graph c = some out) :
    (∃ z : ℂ,z * star z = 1 ∧
      (Full.matrix out.gates * Layout.matrix (greedyLayout c graph)).val =
        z • (Layout.matrix out.layout * Full.matrix c).val) ∧
      FullRespects (fun a b => graph.edge a b = true) out.gates := by
  cases hp : routeAndDecompose graph (optimizeAvailable c) (greedyLayout c graph) with
  | none => simp [optimizeAndMapAvailable,hp] at h
  | some physical =>
    have he : (⟨optimizeAvailable physical.gates,physical.layout⟩ : MappedCircuit n) = out := by
      simpa [optimizeAndMapAvailable,hp] using h
    rw [←he]
    have hr := routeAndDecompose_correct graph (optimizeAvailable c) (greedyLayout c graph) physical hp
    refine ⟨?_,optimizeAvailable_respects _ _ hr.2⟩
    rcases optimizeAvailable_correct c with ⟨z,hz,hzEq⟩
    rcases optimizeAvailable_correct physical.gates with ⟨w,hw,hwEq⟩
    simp only [Full.toProgram_matrix] at hzEq hwEq
    refine ⟨w*z,?_,?_⟩
    · calc
        (w*z)*star (w*z) = (w*star w)*(z*star z) := by simp only [star_mul];ring
        _ = 1 := by rw [hw,hz,mul_one]
    · have hrEq := congrArg Subtype.val hr.1
      simp only [Matrix.UnitaryGroup.mul_val] at hrEq ⊢
      rw [hwEq,Matrix.smul_mul,hrEq,hzEq,Matrix.mul_smul,smul_smul]

end VOQC.Main
