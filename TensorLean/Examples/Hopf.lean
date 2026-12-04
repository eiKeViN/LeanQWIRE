/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TensorLean.Examples.Hopf.Coherence
public import TensorLean.Examples.HopfConvolution
public import TensorLean.Examples.HopfAntipode
import TensorLean.Tactic

/-!
# The source Hopf presentation

The six labels and twelve equations reproduce `Examples/HopfExample.v` at the pinned
TensorRocq revision. In particular multiplication and comultiplication are not assumed
commutative. Derived laws use the generated scalar theory, rather than enlarging its rule
list. The selected carrier is generalized from the source Boolean enumeration.
-/

@[expose] public section

namespace TensorLean.Examples.Hopf

open TensorLean

local infixl:70 " ≫ₐ " => AProp.compose
local infixl:80 " ⊗ₐ " => stack

/-- Precisely the twelve source axioms: monoid, comonoid, bialgebra and antipode. -/
def presentation : List (Theory.Rule Label) := [
  ⟨3, 1, (mul ⊗ₐ wire 1) ≫ₐ mul, (wire 1 ⊗ₐ mul) ≫ₐ mul⟩,
  ⟨1, 1, (unit ⊗ₐ wire 1) ≫ₐ mul, wire 1⟩,
  ⟨1, 1, (wire 1 ⊗ₐ unit) ≫ₐ mul, wire 1⟩,
  ⟨1, 3, comul ≫ₐ (comul ⊗ₐ wire 1), comul ≫ₐ (wire 1 ⊗ₐ comul)⟩,
  ⟨1, 1, comul ≫ₐ (counit ⊗ₐ wire 1), wire 1⟩,
  ⟨1, 1, comul ≫ₐ (wire 1 ⊗ₐ counit), wire 1⟩,
  ⟨2, 2, mul ≫ₐ comul, (comul ⊗ₐ comul) ≫ₐ middle ≫ₐ (mul ⊗ₐ mul)⟩,
  ⟨0, 2, unit ≫ₐ comul, unit ⊗ₐ unit⟩,
  ⟨2, 0, mul ≫ₐ counit, counit ⊗ₐ counit⟩,
  ⟨0, 0, unit ≫ₐ counit, wire 0⟩,
  ⟨1, 1, comul ≫ₐ (antipode ⊗ₐ wire 1) ≫ₐ mul, counit ≫ₐ unit⟩,
  ⟨1, 1, comul ≫ₐ (wire 1 ⊗ₐ antipode) ≫ₐ mul, counit ≫ₐ unit⟩]

/-- Equality of generator labels remains literal, as in the source signature. -/
def signature : Theory.Signature Label :=
  .ofList ⟨Eq, ⟨fun _ => rfl, Eq.symm, Eq.trans⟩⟩ presentation

abbrev Eqv {A : Type*} [DecidableEq A] (d : Domain A) {n m : ℕ}
    (f g : AProp Label n m) : Prop := Theory.Equivalent d signature f g

variable {A : Type*} [DecidableEq A] (d : Domain A)

local notation:50 f:51 " ≈ₕ " g:51 => Eqv d f g

local instance {n m : ℕ} :
    Trans (Eqv (n := n) (m := m) d) (Eqv (n := n) (m := m) d)
      (Eqv (n := n) (m := m) d) where
  trans h₁ h₂ := h₁.trans h₂

private theorem semantic {n m : ℕ} {f g : AProp Label n m} (h : f ≈ₕ g) :
    AProp.SemanticEq d (Theory.interpretation d signature) f g :=
  (Theory.equivalent_iff_semanticEq d signature f g).mp h

theorem assoc : (mul ⊗ₐ wire 1) ≫ₐ mul ≈ₕ (wire 1 ⊗ₐ mul) ≫ₐ mul :=
  Theory.rules_hold d signature (by simp [signature, Theory.Signature.ofList,
    Theory.rulesOfList, presentation])

theorem unitL : (unit ⊗ₐ wire 1) ≫ₐ mul ≈ₕ wire 1 :=
  Theory.rules_hold d signature (by simp [signature, Theory.Signature.ofList,
    Theory.rulesOfList, presentation])

theorem unitR : (wire 1 ⊗ₐ unit) ≫ₐ mul ≈ₕ wire 1 :=
  Theory.rules_hold d signature (by simp [signature, Theory.Signature.ofList,
    Theory.rulesOfList, presentation])

theorem coassoc : comul ≫ₐ (comul ⊗ₐ wire 1) ≈ₕ comul ≫ₐ (wire 1 ⊗ₐ comul) :=
  Theory.rules_hold d signature (by simp [signature, Theory.Signature.ofList,
    Theory.rulesOfList, presentation])

theorem counitL : comul ≫ₐ (counit ⊗ₐ wire 1) ≈ₕ wire 1 :=
  Theory.rules_hold d signature (by simp [signature, Theory.Signature.ofList,
    Theory.rulesOfList, presentation])

theorem counitR : comul ≫ₐ (wire 1 ⊗ₐ counit) ≈ₕ wire 1 :=
  Theory.rules_hold d signature (by simp [signature, Theory.Signature.ofList,
    Theory.rulesOfList, presentation])

theorem bialg : mul ≫ₐ comul ≈ₕ (comul ⊗ₐ comul) ≫ₐ middle ≫ₐ (mul ⊗ₐ mul) :=
  Theory.rules_hold d signature (by simp [signature, Theory.Signature.ofList,
    Theory.rulesOfList, presentation])

theorem ucp : unit ≫ₐ comul ≈ₕ unit ⊗ₐ unit :=
  Theory.rules_hold d signature (by simp [signature, Theory.Signature.ofList,
    Theory.rulesOfList, presentation])

theorem vcp : mul ≫ₐ counit ≈ₕ counit ⊗ₐ counit :=
  Theory.rules_hold d signature (by simp [signature, Theory.Signature.ofList,
    Theory.rulesOfList, presentation])

theorem uv : unit ≫ₐ counit ≈ₕ wire 0 :=
  Theory.rules_hold d signature (by simp [signature, Theory.Signature.ofList,
    Theory.rulesOfList, presentation])

theorem antiL : comul ≫ₐ (antipode ⊗ₐ wire 1) ≫ₐ mul ≈ₕ counit ≫ₐ unit :=
  Theory.rules_hold d signature (by simp [signature, Theory.Signature.ofList,
    Theory.rulesOfList, presentation])

theorem antiR : comul ≫ₐ (wire 1 ⊗ₐ antipode) ≫ₐ mul ≈ₕ counit ≫ₐ unit :=
  Theory.rules_hold d signature (by simp [signature, Theory.Signature.ofList,
    Theory.rulesOfList, presentation])

variable (hd : d.WellFormed)

include hd in
theorem assoc2 : (mul2 ⊗ₐ wire 2) ≫ₐ mul2 ≈ₕ (wire 2 ⊗ₐ mul2) ≫ₐ mul2 :=
  Algebra.mul2_assoc d hd signature 0 (assoc d)

include hd in
theorem unitL2 : (unit2 ⊗ₐ wire 2) ≫ₐ mul2 ≈ₕ wire 2 :=
  Algebra.unit2_left d hd signature 0 1 (unitL d)

include hd in
theorem unitR2 : (wire 2 ⊗ₐ unit2) ≫ₐ mul2 ≈ₕ wire 2 :=
  Algebra.unit2_right d hd signature 0 1 (unitR d)

include hd in
theorem coassoc2 : comul2 ≫ₐ (comul2 ⊗ₐ wire 2) ≈ₕ
    comul2 ≫ₐ (wire 2 ⊗ₐ comul2) :=
  Algebra.comul2_assoc d hd signature 2 (coassoc d)

include hd in
theorem counitL2 : comul2 ≫ₐ (counit2 ⊗ₐ wire 2) ≈ₕ wire 2 :=
  Algebra.counit2_left d hd signature 2 3 (counitL d)

include hd in
theorem counitR2 : comul2 ≫ₐ (wire 2 ⊗ₐ counit2) ≈ₕ wire 2 :=
  Algebra.counit2_right d hd signature 2 3 (counitR d)

include hd in
theorem bialg2 : mul2 ≫ₐ comul2 ≈ₕ
    (comul2 ⊗ₐ comul2) ≫ₐ ((wire 2 ⊗ₐ crossing 2 2) ⊗ₐ wire 2) ≫ₐ
      (mul2 ⊗ₐ mul2) := by
  tensor_subst (Algebra.comp_assoc d signature middle (mul ⊗ₐ mul)
    ((comul ⊗ₐ comul) ≫ₐ middle)) at lhs
  tensor_subst ← (Algebra.comp_assoc d signature (mul ⊗ₐ mul) (comul ⊗ₐ comul)
    middle) at lhs
  tensor_subst (Algebra.compose_stack d hd signature mul mul comul comul) at lhs
  tensor_subst (bialg d) at lhs
  tensor_subst (bialg d) at lhs
  apply (Theory.equivalent_iff_semanticEq d signature _ _).mpr
  exact bialg2_coherence d hd (Theory.interpretation d signature)

include hd in
theorem ucp2 : unit2 ≫ₐ comul2 ≈ₕ unit2 ⊗ₐ unit2 := by
  calc
    unit2 ≫ₐ comul2 ≈ₕ ((unit ⊗ₐ unit) ≫ₐ (comul ⊗ₐ comul)) ≫ₐ middle :=
      (Algebra.comp_assoc d signature (unit ⊗ₐ unit) (comul ⊗ₐ comul) middle).symm
    _ ≈ₕ ((unit ≫ₐ comul) ⊗ₐ (unit ≫ₐ comul)) ≫ₐ middle :=
      (Algebra.compose_stack d hd signature unit unit comul comul).compose (Theory.Equivalent.refl middle)
    _ ≈ₕ ((unit ⊗ₐ unit) ⊗ₐ (unit ⊗ₐ unit)) ≫ₐ middle :=
      ((ucp d).stack (ucp d)).compose (Theory.Equivalent.refl middle)
    _ ≈ₕ unit2 ⊗ₐ unit2 :=
      (Theory.equivalent_iff_semanticEq d signature _ _).mpr
        (ucp2_coherence d hd (Theory.interpretation d signature))

include hd in
theorem vcp2 : mul2 ≫ₐ counit2 ≈ₕ counit2 ⊗ₐ counit2 := by
  calc
    mul2 ≫ₐ counit2 ≈ₕ middle ≫ₐ ((mul ⊗ₐ mul) ≫ₐ (counit ⊗ₐ counit)) :=
      Algebra.comp_assoc d signature middle (mul ⊗ₐ mul) (counit ⊗ₐ counit)
    _ ≈ₕ middle ≫ₐ ((mul ≫ₐ counit) ⊗ₐ (mul ≫ₐ counit)) :=
      (Theory.Equivalent.refl middle).compose (Algebra.compose_stack d hd signature mul mul counit counit)
    _ ≈ₕ middle ≫ₐ ((counit ⊗ₐ counit) ⊗ₐ (counit ⊗ₐ counit)) :=
      (Theory.Equivalent.refl middle).compose ((vcp d).stack (vcp d))
    _ ≈ₕ counit2 ⊗ₐ counit2 :=
      (Theory.equivalent_iff_semanticEq d signature _ _).mpr
        (vcp2_coherence d hd (Theory.interpretation d signature))

include hd in
theorem uv2 : unit2 ≫ₐ counit2 ≈ₕ wire 0 := by
  exact (Algebra.compose_stack d hd signature unit unit counit counit).trans
    (((uv d).stack (uv d)).trans (Algebra.stack_id d signature 0 0))

include hd in
theorem antipode_middleL : middle ≫ₐ (antipode2 ⊗ₐ wire 2) ≫ₐ middle ≈ₕ
    (antipode ⊗ₐ wire 1) ⊗ₐ (antipode ⊗ₐ wire 1) := by
  exact (Theory.equivalent_iff_semanticEq d signature _ _).mpr
    (antipode_middleL_coherence d hd (Theory.interpretation d signature))

include hd in
theorem antipode_middleR : middle ≫ₐ (wire 2 ⊗ₐ antipode2) ≫ₐ middle ≈ₕ
    (wire 1 ⊗ₐ antipode) ⊗ₐ (wire 1 ⊗ₐ antipode) := by
  exact (Theory.equivalent_iff_semanticEq d signature _ _).mpr
    (antipode_middleR_coherence d hd (Theory.interpretation d signature))

theorem anti_reassoc (action : AProp Label 4 4) : comul2 ≫ₐ action ≫ₐ mul2 ≈ₕ
    (comul ⊗ₐ comul) ≫ₐ ((middle ≫ₐ action ≫ₐ middle) ≫ₐ (mul ⊗ₐ mul)) := by
  apply (Theory.equivalent_iff_semanticEq d signature _ _).mpr
  simpa only [AProp.SemanticEq, comul2, mul2, Algebra.comul2, Algebra.mul2,
    comul, mul, middle, wire, crossing, AProp.eval_compose, Tensor.compose_assoc] using
    (Tensor.EqOn.refl d (AProp.eval d (Theory.interpretation d signature)
      ((comul ⊗ₐ comul) ≫ₐ middle ≫ₐ action ≫ₐ middle ≫ₐ (mul ⊗ₐ mul))))

include hd in
theorem antiL2 : comul2 ≫ₐ (antipode2 ⊗ₐ wire 2) ≫ₐ mul2 ≈ₕ counit2 ≫ₐ unit2 := by
  tensor_subst (anti_reassoc d (antipode2 ⊗ₐ wire 2)) at lhs
  tensor_subst (antipode_middleL d hd) at lhs
  tensor_subst ← (Algebra.comp_assoc d signature (comul ⊗ₐ comul)
    ((antipode ⊗ₐ wire 1) ⊗ₐ (antipode ⊗ₐ wire 1)) (mul ⊗ₐ mul)) at lhs
  tensor_subst (Algebra.compose_stack d hd signature comul comul
    (antipode ⊗ₐ wire 1) (antipode ⊗ₐ wire 1)) at lhs
  tensor_subst (Algebra.compose_stack d hd signature (comul ≫ₐ (antipode ⊗ₐ wire 1))
    (comul ≫ₐ (antipode ⊗ₐ wire 1)) mul mul) at lhs
  tensor_subst (antiL d) at lhs
  tensor_subst (antiL d) at lhs
  exact (Algebra.compose_stack d hd signature counit counit unit unit).symm

include hd in
theorem antiR2 : comul2 ≫ₐ (wire 2 ⊗ₐ antipode2) ≫ₐ mul2 ≈ₕ counit2 ⊗ₐ unit2 := by
  tensor_subst (anti_reassoc d (wire 2 ⊗ₐ antipode2)) at lhs
  tensor_subst (antipode_middleR d hd) at lhs
  tensor_subst ← (Algebra.comp_assoc d signature (comul ⊗ₐ comul)
    ((wire 1 ⊗ₐ antipode) ⊗ₐ (wire 1 ⊗ₐ antipode)) (mul ⊗ₐ mul)) at lhs
  tensor_subst (Algebra.compose_stack d hd signature comul comul
    (wire 1 ⊗ₐ antipode) (wire 1 ⊗ₐ antipode)) at lhs
  tensor_subst (Algebra.compose_stack d hd signature (comul ≫ₐ (wire 1 ⊗ₐ antipode))
    (comul ≫ₐ (wire 1 ⊗ₐ antipode)) mul mul) at lhs
  tensor_subst (antiR d) at lhs
  tensor_subst (antiR d) at lhs
  exact (Theory.equivalent_iff_semanticEq d signature _ _).mpr
    (antiR2_coherence d hd (Theory.interpretation d signature))

include hd in
theorem assoc3 : (mul3 ⊗ₐ wire 3) ≫ₐ mul3 ≈ₕ (wire 3 ⊗ₐ mul3) ≫ₐ mul3 := by
  calc
    (mul3 ⊗ₐ wire 3) ≫ₐ mul3 ≈ₕ groupTriples ≫ₐ
        ((((mul ⊗ₐ wire 1) ≫ₐ mul) ⊗ₐ ((mul ⊗ₐ wire 1) ≫ₐ mul)) ⊗ₐ
          ((mul ⊗ₐ wire 1) ≫ₐ mul)) :=
      (Theory.equivalent_iff_semanticEq d signature _ _).mpr
        (mul3_left_coherence d hd (Theory.interpretation d signature))
    _ ≈ₕ groupTriples ≫ₐ
        ((((wire 1 ⊗ₐ mul) ≫ₐ mul) ⊗ₐ ((wire 1 ⊗ₐ mul) ≫ₐ mul)) ⊗ₐ
          ((wire 1 ⊗ₐ mul) ≫ₐ mul)) :=
      (Theory.Equivalent.refl groupTriples).compose (((assoc d).stack (assoc d)).stack (assoc d))
    _ ≈ₕ (wire 3 ⊗ₐ mul3) ≫ₐ mul3 :=
      (Theory.equivalent_iff_semanticEq d signature _ _).mpr
        (mul3_right_coherence d hd (Theory.interpretation d signature)).symm

include hd in
theorem unitL3 : (unit3 ⊗ₐ wire 3) ≫ₐ mul3 ≈ₕ wire 3 := by
  calc
    (unit3 ⊗ₐ wire 3) ≫ₐ mul3 ≈ₕ
        (((unit ⊗ₐ wire 1) ≫ₐ mul) ⊗ₐ ((unit ⊗ₐ wire 1) ≫ₐ mul)) ⊗ₐ
          ((unit ⊗ₐ wire 1) ≫ₐ mul) :=
      (Theory.equivalent_iff_semanticEq d signature _ _).mpr
        (unitL3_coherence d hd (Theory.interpretation d signature))
    _ ≈ₕ (wire 1 ⊗ₐ wire 1) ⊗ₐ wire 1 :=
      ((unitL d).stack (unitL d)).stack (unitL d)
    _ ≈ₕ wire 3 := ((Algebra.stack_id d signature 1 1).stack (Theory.Equivalent.refl (wire 1))).trans
      (Algebra.stack_id d signature 2 1)

include hd in
theorem unitR3 : (wire 3 ⊗ₐ unit3) ≫ₐ mul3 ≈ₕ wire 3 := by
  calc
    (wire 3 ⊗ₐ unit3) ≫ₐ mul3 ≈ₕ
        (((wire 1 ⊗ₐ unit) ≫ₐ mul) ⊗ₐ ((wire 1 ⊗ₐ unit) ≫ₐ mul)) ⊗ₐ
          ((wire 1 ⊗ₐ unit) ≫ₐ mul) :=
      (Theory.equivalent_iff_semanticEq d signature _ _).mpr
        (unitR3_coherence d hd (Theory.interpretation d signature))
    _ ≈ₕ (wire 1 ⊗ₐ wire 1) ⊗ₐ wire 1 :=
      ((unitR d).stack (unitR d)).stack (unitR d)
    _ ≈ₕ wire 3 := ((Algebra.stack_id d signature 1 1).stack (Theory.Equivalent.refl (wire 1))).trans
      (Algebra.stack_id d signature 2 1)

include hd in
/-- The source's unused second, literal-syntax premise is unnecessary: a semantic left
antipode already equals the declared right antipode. -/
theorem sp_is_s (left_inverse : comul ≫ₐ (alternate ⊗ₐ wire 1) ≫ₐ mul ≈ₕ
    counit ≫ₐ unit) : alternate ≈ₕ antipode := by
  apply (Theory.equivalent_iff_semanticEq d signature _ _).mpr
  exact HopfConvolution.unique1 d hd (Theory.interpretation d signature)
    (semantic d (coassoc d)) (semantic d (assoc d))
    (semantic d (counitL d)) (semantic d (counitR d))
    (semantic d (unitL d)) (semantic d (unitR d))
    (semantic d left_inverse) (semantic d (antiR d))

include hd in
theorem anti_mh_lem1 : comul2 ≫ₐ (convolutionLeft ⊗ₐ mul) ≫ₐ mul ≈ₕ
    (unit ⊗ₐ counit) ⊗ₐ counit := by
  apply (Theory.equivalent_iff_semanticEq d signature _ _).mpr
  exact HopfAntipode.anti_mh_lem1 d hd (Theory.interpretation d signature)
    (semantic d (bialg d)) (semantic d (antiL d)) (semantic d (vcp d))

include hd in
theorem anti_hm_lem2 : comul2 ≫ₐ (mul ⊗ₐ convolutionRight) ≫ₐ mul ≈ₕ
    (unit ⊗ₐ counit) ⊗ₐ counit := by
  apply (Theory.equivalent_iff_semanticEq d signature _ _).mpr
  exact HopfAntipode.anti_hm_lem2 d hd (Theory.interpretation d signature)
    (semantic d (assoc d)) (semantic d (antiR d)) (semantic d (unitL d))

include hd in
theorem s_anti_hm : mul ≫ₐ antipode ≈ₕ (antipode ⊗ₐ antipode) ≫ₐ crossing 1 1 ≫ₐ mul := by
  apply (Theory.equivalent_iff_semanticEq d signature _ _).mpr
  have hu := HopfConvolution.source_unit d hd (Theory.interpretation d signature)
  exact (HopfConvolution.unique2 d hd (Theory.interpretation d signature)
    (semantic d (coassoc2 d hd)) (semantic d (assoc d))
    (semantic d (counitL2 d hd)) (semantic d (counitR2 d hd))
    (semantic d (unitL d)) (semantic d (unitR d))
    ((semantic d (anti_mh_lem1 d hd)).trans hu)
    ((semantic d (anti_hm_lem2 d hd)).trans hu)).trans
      (HopfConvolution.right_naturality d hd (Theory.interpretation d signature))

include hd in
theorem s2_hm : mul ≫ₐ antipodeSquared ≈ₕ (antipodeSquared ⊗ₐ antipodeSquared) ≫ₐ mul := by
  tensor_subst ← (Algebra.comp_assoc d signature mul antipode antipode) at lhs
  tensor_subst (s_anti_hm d hd) at lhs
  tensor_subst (Algebra.comp_assoc d signature
    ((antipode ⊗ₐ antipode) ≫ₐ crossing 1 1) mul antipode) at lhs
  tensor_subst (s_anti_hm d hd) at lhs
  apply (Theory.equivalent_iff_semanticEq d signature _ _).mpr
  exact squared_coherence d hd (Theory.interpretation d signature)

end TensorLean.Examples.Hopf
