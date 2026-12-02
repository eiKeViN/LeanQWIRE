/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ForMathlib.CategoryTheory.Category.RelCat.Monoidal
public import ForMathlib.CategoryTheory.Category.RelCat.Biproducts
public import Mathlib.CategoryTheory.Distributive.Cartesian
public import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts

/-!
# Distributing carrier products over coproducts of relations

The carrier-product tensor preserves finite coproducts of arbitrary relations. Its
native distributivity isomorphisms are compared to the graphs of the usual carrier
equivalences. This is separate from the sum tensor: the latter is Cartesian but
fails Cartesian distributivity.
-/

@[expose] public section

universe u

namespace CategoryTheory.RelCat

open CategoryTheory Limits MonoidalCategory
open scoped ZeroObject

/-- Carrier-product distributivity, with the explicit sum coproduct carriers. -/
def productLeftDistrib (X Y Z : RelCat.{u}) :
    productObj X (sumObj Y Z) ≅ sumObj (productObj X Y) (productObj X Z) :=
  isoOfEquiv (Equiv.prodSumDistrib X Y Z)

/-- Right carrier-product distributivity, with explicit sum coproduct carriers. -/
def productRightDistrib (X Y Z : RelCat.{u}) :
    productObj (sumObj X Y) Z ≅ sumObj (productObj X Z) (productObj Y Z) :=
  isoOfEquiv (Equiv.sumProdDistrib X Y Z)

section Product

attribute [local instance] productMonoidal productSymmetric

set_option backward.isDefEq.respectTransparency.types false in
@[reassoc (attr := simp)] theorem productHom_sumInl_leftDistrib_hom (X Y Z : RelCat.{u}) :
    productHom (𝟙 X) (sumInl Y Z) ≫ (productLeftDistrib X Y Z).hom =
      sumInl (productObj X Y) (productObj X Z) := by
  apply Hom.ext
  ext ⟨x, y⟩
  change (∃ z : X × (Y ⊕ Z),
    (x.1 = z.1 ∧ z.2 = Sum.inl x.2) ∧ Equiv.prodSumDistrib X Y Z z = y) ↔
      y = Sum.inl x
  simp [Prod.exists, eq_comm]
  rfl

set_option backward.isDefEq.respectTransparency.types false in
@[reassoc (attr := simp)] theorem productHom_sumInr_leftDistrib_hom (X Y Z : RelCat.{u}) :
    productHom (𝟙 X) (sumInr Y Z) ≫ (productLeftDistrib X Y Z).hom =
      sumInr (productObj X Y) (productObj X Z) := by
  apply Hom.ext
  ext ⟨x, y⟩
  change (∃ z : X × (Y ⊕ Z),
    (x.1 = z.1 ∧ z.2 = Sum.inr x.2) ∧ Equiv.prodSumDistrib X Y Z z = y) ↔
      y = Sum.inr x
  simp [Prod.exists, eq_comm]
  rfl

set_option backward.isDefEq.respectTransparency.types false in
@[reassoc (attr := simp)] theorem productHom_sumInl_rightDistrib_hom (X Y Z : RelCat.{u}) :
    productHom (sumInl X Y) (𝟙 Z) ≫ (productRightDistrib X Y Z).hom =
      sumInl (productObj X Z) (productObj Y Z) := by
  apply Hom.ext
  ext ⟨x, y⟩
  change (∃ z : (X ⊕ Y) × Z,
    (z.1 = Sum.inl x.1 ∧ x.2 = z.2) ∧ Equiv.sumProdDistrib X Y Z z = y) ↔
      y = Sum.inl x
  simp [Prod.exists, eq_comm]
  rfl

set_option backward.isDefEq.respectTransparency.types false in
@[reassoc (attr := simp)] theorem productHom_sumInr_rightDistrib_hom (X Y Z : RelCat.{u}) :
    productHom (sumInr X Y) (𝟙 Z) ≫ (productRightDistrib X Y Z).hom =
      sumInr (productObj X Z) (productObj Y Z) := by
  apply Hom.ext
  ext ⟨x, y⟩
  change (∃ z : (X ⊕ Y) × Z,
    (z.1 = Sum.inr x.1 ∧ x.2 = z.2) ∧ Equiv.sumProdDistrib X Y Z z = y) ↔
      y = Sum.inr x
  simp [Prod.exists, eq_comm]
  rfl

/-- Tensoring the explicit binary coproduct cocone on the left preserves its universal property. -/
def productLeftSumIsColimit (X Y Z : RelCat.{u}) :
    IsColimit (BinaryCofan.mk ((tensorLeft X).map (sumInl Y Z))
      ((tensorLeft X).map (sumInr Y Z))) := by
  apply (sumCoproductIsColimit (productObj X Y) (productObj X Z)).ofIsoColimit
  refine Cocone.ext (productLeftDistrib X Y Z).symm ?_
  rintro ⟨j⟩
  cases j <;> dsimp
  · change sumInl _ _ ≫ (productLeftDistrib X Y Z).inv =
      productHom (𝟙 X) (sumInl Y Z)
    apply (cancel_mono (productLeftDistrib X Y Z).hom).1
    simp
  · change sumInr _ _ ≫ (productLeftDistrib X Y Z).inv =
      productHom (𝟙 X) (sumInr Y Z)
    apply (cancel_mono (productLeftDistrib X Y Z).hom).1
    simp

/-- The carrier-product tensor preserves arbitrary binary coproduct diagrams on the left. -/
theorem productTensorLeftPreservesBinaryCoproducts (X : RelCat.{u}) :
    PreservesColimitsOfShape (Discrete WalkingPair) (tensorLeft X) where
  preservesColimit {K} := by
    have : PreservesColimit (pair (K.obj ⟨WalkingPair.left⟩)
        (K.obj ⟨WalkingPair.right⟩)) (tensorLeft X) := by
      apply preservesColimit_of_preserves_colimit_cocone
        (sumCoproductIsColimit (K.obj ⟨WalkingPair.left⟩) (K.obj ⟨WalkingPair.right⟩))
      exact (isColimitMapCoconeBinaryCofanEquiv _ _ _).symm
        (productLeftSumIsColimit _ _ _)
    exact preservesColimit_of_iso_diagram _ (diagramIsoPair K).symm

/-- Distributivity belongs to the carrier-product monoidal structure. -/
theorem productMonoidalDistrib : IsMonoidalDistrib RelCat.{u} := by
  have : IsMonoidalLeftDistrib RelCat.{u} :=
    ⟨productTensorLeftPreservesBinaryCoproducts⟩
  exact SymmetricCategory.isMonoidalDistrib_of_isMonoidalLeftDistrib

attribute [local instance] productMonoidalDistrib

@[reassoc (attr := simp)] theorem sumInl_productLeftDistrib_inv (X Y Z : RelCat.{u}) :
    sumInl (productObj X Y) (productObj X Z) ≫ (productLeftDistrib X Y Z).inv =
      productHom (𝟙 X) (sumInl Y Z) := by
  apply (cancel_mono (productLeftDistrib X Y Z).hom).1
  simp

@[reassoc (attr := simp)] theorem sumInr_productLeftDistrib_inv (X Y Z : RelCat.{u}) :
    sumInr (productObj X Y) (productObj X Z) ≫ (productLeftDistrib X Y Z).inv =
      productHom (𝟙 X) (sumInr Y Z) := by
  apply (cancel_mono (productLeftDistrib X Y Z).hom).1
  simp

/-- The generic coproduct-preservation isomorphism agrees with carrier distributivity,
after comparing the chosen coproducts with explicit sum carriers. -/
theorem leftDistrib_comparison (X Y Z : RelCat.{u}) :
    (sumCoprodIso (X ⊗ Y) (X ⊗ Z)).hom ≫ (productLeftDistrib X Y Z).inv =
      (CategoryTheory.leftDistrib X Y Z).hom ≫ (X ◁ (sumCoprodIso Y Z).hom) := by
  apply coprod.hom_ext
  · rw [← Category.assoc, coprod_inl_sumCoprodIso_hom]
    change sumInl (productObj X Y) (productObj X Z) ≫
      (productLeftDistrib X Y Z).inv = _
    rw [sumInl_productLeftDistrib_inv]
    rw [← Category.assoc,
      coprod_inl_leftDistrib_hom (C := RelCat) (X := X) (Y := Y) (Z := Z),
      ← MonoidalCategory.whiskerLeft_comp, coprod_inl_sumCoprodIso_hom]
    rfl
  · rw [← Category.assoc, coprod_inr_sumCoprodIso_hom]
    change sumInr (productObj X Y) (productObj X Z) ≫
      (productLeftDistrib X Y Z).inv = _
    rw [sumInr_productLeftDistrib_inv]
    rw [← Category.assoc,
      coprod_inr_leftDistrib_hom (C := RelCat) (X := X) (Y := Y) (Z := Z),
      ← MonoidalCategory.whiskerLeft_comp, coprod_inr_sumCoprodIso_hom]
    rfl

@[reassoc (attr := simp)] theorem sumInl_productRightDistrib_inv (X Y Z : RelCat.{u}) :
    sumInl (productObj X Z) (productObj Y Z) ≫ (productRightDistrib X Y Z).inv =
      productHom (sumInl X Y) (𝟙 Z) := by
  apply (cancel_mono (productRightDistrib X Y Z).hom).1
  simp

@[reassoc (attr := simp)] theorem sumInr_productRightDistrib_inv (X Y Z : RelCat.{u}) :
    sumInr (productObj X Z) (productObj Y Z) ≫ (productRightDistrib X Y Z).inv =
      productHom (sumInr X Y) (𝟙 Z) := by
  apply (cancel_mono (productRightDistrib X Y Z).hom).1
  simp

/-- The generic right distributor also agrees with the carrier equivalence. -/
theorem rightDistrib_comparison (X Y Z : RelCat.{u}) :
    (sumCoprodIso (X ⊗ Z) (Y ⊗ Z)).hom ≫ (productRightDistrib X Y Z).inv =
      (CategoryTheory.rightDistrib Z X Y).hom ≫ ((sumCoprodIso X Y).hom ▷ Z) := by
  apply coprod.hom_ext
  · rw [← Category.assoc, coprod_inl_sumCoprodIso_hom]
    change sumInl (productObj X Z) (productObj Y Z) ≫
      (productRightDistrib X Y Z).inv = _
    rw [sumInl_productRightDistrib_inv]
    rw [← Category.assoc,
      coprod_inl_rightDistrib_hom (C := RelCat) (X := Z) (Y := X) (Z := Y),
      ← MonoidalCategory.comp_whiskerRight, coprod_inl_sumCoprodIso_hom]
    rfl
  · rw [← Category.assoc, coprod_inr_sumCoprodIso_hom]
    change sumInr (productObj X Z) (productObj Y Z) ≫
      (productRightDistrib X Y Z).inv = _
    rw [sumInr_productRightDistrib_inv]
    rw [← Category.assoc,
      coprod_inr_rightDistrib_hom (C := RelCat) (X := Z) (Y := X) (Z := Y),
      ← MonoidalCategory.comp_whiskerRight, coprod_inr_sumCoprodIso_hom]
    rfl

/-- The empty carrier absorbs the product tensor on the left. -/
def productLeftAbsorption (X : RelCat.{u}) : productObj PEmpty X ≅ PEmpty :=
  isoOfEquiv (Equiv.pemptyProd X)

/-- The empty carrier absorbs the product tensor on the right. -/
def productRightAbsorption (X : RelCat.{u}) : productObj X PEmpty ≅ PEmpty :=
  isoOfEquiv (Equiv.prodPEmpty X)

/-- Tensoring on the left preserves the initial object, including arbitrary relations. -/
theorem productTensorLeftPreservesInitial (X : RelCat.{u}) :
    PreservesColimit (Functor.empty.{0} RelCat.{u}) (tensorLeft X) := by
  apply preservesColimit_of_preserves_colimit_cocone emptyIsInitial
  refine (isColimitMapCoconeEmptyCoconeEquiv (tensorLeft X) (PEmpty : RelCat)).symm ?_
  exact IsInitial.ofUniqueHom (fun _ => Hom.ofRel ∅) (by
    intro Y f
    apply Hom.ext
    ext ⟨x, y⟩
    exact PEmpty.elim x.2)

/-- Left tensoring by a carrier preserves all finite coproducts. -/
theorem productTensorLeftPreservesFiniteCoproducts (X : RelCat.{u}) :
    PreservesFiniteCoproducts (tensorLeft X) := by
  have := productTensorLeftPreservesInitial X
  have := preservesColimitsOfShape_pempty_of_preservesInitial (tensorLeft X)
  exact ⟨fun _ => PreservesFiniteCoproducts.of_preserves_binary_and_initial _ _⟩

/-- Right tensoring preserves finite coproducts by the relational symmetry. -/
theorem productTensorRightPreservesFiniteCoproducts (X : RelCat.{u}) :
    PreservesFiniteCoproducts (tensorRight X) := by
  have := productTensorLeftPreservesFiniteCoproducts X
  exact ⟨fun _ => preservesColimitsOfShape_of_natIso
    (BraidedCategory.tensorLeftIsoTensorRight X)⟩

/-- Conjunction with an empty relation is empty; no preadditive structure is needed. -/
@[simp] theorem productHom_zero_left {X X' Y Y' : RelCat.{u}} (f : Y ⟶ Y') :
    productHom (0 : X ⟶ X') f = 0 := by
  apply Hom.ext
  ext ⟨x, y⟩
  change (False ∧ (x.2, y.2) ∈ f.rel) ↔ False
  simp

@[simp] theorem productHom_zero_right {X X' Y Y' : RelCat.{u}} (f : X ⟶ X') :
    productHom f (0 : Y ⟶ Y') = 0 := by
  apply Hom.ext
  ext ⟨x, y⟩
  change ((x.1, y.1) ∈ f.rel ∧ False) ↔ False
  simp

/-- The selected categorical zero object is absorbed by the product tensor as well. -/
noncomputable def productTensorZeroIso (X : RelCat.{u}) : X ⊗ (0 : RelCat.{u}) ≅ 0 := by
  have := productTensorLeftPreservesInitial X
  let e : (0 : RelCat.{u}) ≅ ⊥_ RelCat.{u} :=
    (isZero_zero RelCat).isoIsInitial initialIsInitial
  exact (tensorLeft X).mapIso e ≪≫ PreservesInitial.iso (tensorLeft X) ≪≫ e.symm

/-- Left absorption by the chosen zero object follows from the same product symmetry. -/
noncomputable def productZeroTensorIso (X : RelCat.{u}) : (0 : RelCat.{u}) ⊗ X ≅ 0 :=
  (β_ (0 : RelCat.{u}) X) ≪≫ productTensorZeroIso X

end Product

set_option backward.isDefEq.respectTransparency.types false in
/-- A one-point sum carrier cannot be isomorphic to the corresponding two-point carrier.
This is the object-level obstruction to distributivity for the sum tensor. -/
theorem not_sum_distrib_iso :
    ¬ Nonempty ((sumObj (PUnit : RelCat.{u}) (sumObj PEmpty PEmpty)) ≅
      sumObj (sumObj PUnit PEmpty) (sumObj PUnit PEmpty)) := by
  rintro ⟨e⟩
  obtain ⟨f, _⟩ := (rel_iso_iff e.hom).mp inferInstance
  let a : (PUnit.{u + 1} ⊕ PEmpty.{u + 1}) ⊕ (PUnit.{u + 1} ⊕ PEmpty.{u + 1}) :=
    .inl (.inl PUnit.unit)
  let b : (PUnit.{u + 1} ⊕ PEmpty.{u + 1}) ⊕ (PUnit.{u + 1} ⊕ PEmpty.{u + 1}) :=
    .inr (.inl PUnit.unit)
  have hab : f.toEquiv.symm a = f.toEquiv.symm b := by
    rcases f.toEquiv.symm a with x | x
    · rcases f.toEquiv.symm b with y | y
      · congr
      · exact PEmpty.elim (y.elim id id)
    · exact PEmpty.elim (x.elim id id)
  have := f.toEquiv.symm.injective hab
  have hne : a ≠ b := by
    change (Sum.inl (Sum.inl PUnit.unit) :
      (PUnit.{u + 1} ⊕ PEmpty.{u + 1}) ⊕ (PUnit.{u + 1} ⊕ PEmpty.{u + 1})) ≠
        Sum.inr (Sum.inl PUnit.unit)
    exact Sum.inl_ne_inr
  exact hne this

section Sum

attribute [local instance] sumCartesian

/-- The categorical-product (sum) tensor is not Cartesian distributive. -/
theorem not_sumCartesianDistributive : ¬ IsCartesianDistributive RelCat.{u} := by
  intro h
  have := h
  apply not_sum_distrib_iso
  exact ⟨(Iso.refl (C := RelCat) (PUnit : RelCat.{u}) ⊗ᵢ sumCoprodIso PEmpty PEmpty).symm ≪≫
    (CategoryTheory.leftDistrib (C := RelCat) (PUnit : RelCat.{u}) PEmpty PEmpty).symm ≪≫
      sumCoprodIso (sumObj PUnit PEmpty) (sumObj PUnit PEmpty)⟩

end Sum

end CategoryTheory.RelCat
