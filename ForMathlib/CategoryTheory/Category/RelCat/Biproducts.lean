/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ForMathlib.CategoryTheory.Category.RelCat.Products
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts

/-!
# Biproducts of relations

The empty relation supplies zero morphisms. Disjoint sums, with their existing
relational inclusions and projections, are biproducts. This includes arbitrary
families indexed in the carrier universe, rather than only finite families.
These structures do not require or assert an additive group structure on homs.
-/

@[expose] public section

universe u

namespace CategoryTheory.RelCat

open CategoryTheory.Limits
open scoped SetRel

/-- The zero morphism in `RelCat` is the empty relation. -/
instance : HasZeroMorphisms RelCat.{u} where
  zero _ _ := ⟨Hom.ofRel ∅⟩
  comp_zero f _ := by
    apply Hom.ext
    exact SetRel.comp_empty f.rel
  zero_comp _ {_ _} f := by
    apply Hom.ext
    exact SetRel.empty_comp f.rel

@[simp] theorem zero_rel (X Y : RelCat.{u}) : (0 : X ⟶ Y).rel = ∅ := rfl

@[simp] theorem sumInl_fst (X Y : RelCat.{u}) : sumInl X Y ≫ sumFst X Y = 𝟙 X := by
  apply Hom.ext
  ext ⟨x, y⟩
  change (∃ p : X ⊕ Y, p = .inl x ∧ p = .inl y) ↔ x = y
  simpa only [exists_eq_left] using (Sum.inl_injective.eq_iff :
    (Sum.inl x : X ⊕ Y) = Sum.inl y ↔ x = y)

@[simp] theorem sumInl_snd (X Y : RelCat.{u}) : sumInl X Y ≫ sumSnd X Y = 0 := by
  apply Hom.ext
  ext ⟨x, y⟩
  change (∃ p : X ⊕ Y, p = .inl x ∧ p = .inr y) ↔ False
  simp

@[simp] theorem sumInr_fst (X Y : RelCat.{u}) : sumInr X Y ≫ sumFst X Y = 0 := by
  apply Hom.ext
  ext ⟨x, y⟩
  change (∃ p : X ⊕ Y, p = .inr x ∧ p = .inl y) ↔ False
  simp

@[simp] theorem sumInr_snd (X Y : RelCat.{u}) : sumInr X Y ≫ sumSnd X Y = 𝟙 Y := by
  apply Hom.ext
  ext ⟨x, y⟩
  change (∃ p : X ⊕ Y, p = .inr x ∧ p = .inr y) ↔ x = y
  simpa only [exists_eq_left] using (Sum.inr_injective.eq_iff :
    (Sum.inr x : X ⊕ Y) = Sum.inr y ↔ x = y)

/-- The binary bicone on the actual disjoint-sum carrier. -/
def sumBicone (X Y : RelCat.{u}) : BinaryBicone X Y where
  pt := sumObj X Y
  fst := sumFst X Y
  snd := sumSnd X Y
  inl := sumInl X Y
  inr := sumInr X Y
  inl_fst := sumInl_fst X Y
  inl_snd := sumInl_snd X Y
  inr_fst := sumInr_fst X Y
  inr_snd := sumInr_snd X Y

/-- The product and coproduct structures on disjoint sum form a bilimit. -/
def sumBiconeIsBilimit (X Y : RelCat.{u}) : (sumBicone X Y).IsBilimit where
  isLimit := sumProductIsLimit X Y
  isColimit := sumCoproductIsColimit X Y

instance (X Y : RelCat.{u}) : HasBinaryBiproduct X Y :=
  HasBinaryBiproduct.mk ⟨sumBicone X Y, sumBiconeIsBilimit X Y⟩

instance : HasBinaryBiproducts RelCat.{u} where
  has_binary_biproduct _ _ := inferInstance

/-- Compare the explicit sum carrier with Mathlib's selected binary biproduct. -/
noncomputable def sumBiprodIso (X Y : RelCat.{u}) : sumObj X Y ≅ X ⊞ Y :=
  biprod.uniqueUpToIso X Y (sumBiconeIsBilimit X Y)

@[simp, reassoc] theorem sumBiprodIso_hom_fst (X Y : RelCat.{u}) :
    (sumBiprodIso X Y).hom ≫ biprod.fst = sumFst X Y := by
  exact biprod.lift_fst (sumFst X Y) (sumSnd X Y)

@[simp, reassoc] theorem sumBiprodIso_hom_snd (X Y : RelCat.{u}) :
    (sumBiprodIso X Y).hom ≫ biprod.snd = sumSnd X Y := by
  exact biprod.lift_snd (sumFst X Y) (sumSnd X Y)

@[simp, reassoc] theorem sumInl_sumBiprodIso_hom (X Y : RelCat.{u}) :
    sumInl X Y ≫ (sumBiprodIso X Y).hom = biprod.inl := by
  apply biprod.hom_ext <;> simp [Category.assoc]

@[simp, reassoc] theorem sumInr_sumBiprodIso_hom (X Y : RelCat.{u}) :
    sumInr X Y ≫ (sumBiprodIso X Y).hom = biprod.inr := by
  apply biprod.hom_ext <;> simp [Category.assoc]

/-- The selected biproduct pairing retains the explicit tagged relation. -/
@[simp, reassoc] theorem sumPair_sumBiprodIso_hom {X A B : RelCat.{u}}
    (f : X ⟶ A) (g : X ⟶ B) :
    sumPair f g ≫ (sumBiprodIso A B).hom = biprod.lift f g := by
  apply biprod.hom_ext <;> simp [Category.assoc]

/-- The selected biproduct descent retains the explicit tag-wise relation. -/
@[simp, reassoc] theorem sumBiprodIso_hom_desc {A B X : RelCat.{u}}
    (f : A ⟶ X) (g : B ⟶ X) :
    (sumBiprodIso A B).hom ≫ biprod.desc f g = sumDesc f g := by
  apply sumDesc_unique f g
  · rw [← Category.assoc, sumInl_sumBiprodIso_hom, biprod.inl_desc]
  · rw [← Category.assoc, sumInr_sumBiprodIso_hom, biprod.inr_desc]

/-- The dependent-sum inclusions and projections have the bicone equations. -/
noncomputable def indexedSumBicone {I : Type u} (F : I → RelCat.{u}) : Bicone F where
  pt := indexedSumObj F
  π := indexedSumProjection F
  ι := indexedSumInclusion F
  ι_π i j := by
    classical
    by_cases h : i = j
    · subst j
      simp only [dite_true, eqToHom_refl]
      apply Hom.ext
      ext ⟨x, y⟩
      change (∃ p : (i : I) × F i, p = ⟨i, x⟩ ∧ p = ⟨i, y⟩) ↔ x = y
      simpa only [exists_eq_left] using
        (sigma_mk_injective.eq_iff :
          (Sigma.mk i x : (i : I) × F i) = ⟨i, y⟩ ↔ x = y)
    · simp only [h, dite_false]
      apply Hom.ext
      ext ⟨x, y⟩
      change (∃ p : (i : I) × F i, p = ⟨i, x⟩ ∧ p = ⟨j, y⟩) ↔ False
      simp only [exists_eq_left, iff_false]
      exact fun he => h (congrArg Sigma.fst he)

/-- Every small dependent disjoint sum is simultaneously a product and coproduct. -/
noncomputable def indexedSumBiconeIsBilimit {I : Type u} (F : I → RelCat.{u}) :
    (indexedSumBicone F).IsBilimit where
  isLimit := indexedSumIsLimit F
  isColimit := indexedSumIsColimit F

instance {I : Type u} (F : I → RelCat.{u}) : HasBiproduct F :=
  HasBiproduct.mk ⟨indexedSumBicone F, indexedSumBiconeIsBilimit F⟩

instance {I : Type u} : HasBiproductsOfShape I RelCat.{u} where
  has_biproduct _ := inferInstance

instance : HasFiniteBiproducts RelCat.{u} where
  out n := hasBiproductsOfShape_of_equiv RelCat (Equiv.ulift : ULift.{u} (Fin n) ≃ Fin n).symm

end CategoryTheory.RelCat
