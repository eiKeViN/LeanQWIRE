/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ViCAR.Classes.Category

/-!
# Raw functor categories

Transformation identities, composition and pointwise laws use only the target
category laws. The source may have no laws at all.
-/

@[expose] public section

namespace ViCAR

universe v₁ v₂ u₁ u₂

section RawFunctorCategory

variable {C : Type u₁} {D : Type u₂}
  (cC : CategoryData.{u₁,v₁} C) (cD : CategoryData.{u₂,v₂} D)
  [CategoryLaws cD]

/-- Identity raw transformation; naturality uses only the proved unit laws. -/
def rawNatIdentity (F : RawFunctor cC cD) : RawNatTrans F F where
  app X := cD.id (F.obj X)
  naturality f := (CategoryLaws.equiv _ _).trans
    (CategoryLaws.comp_id (F.map f))
    ((CategoryLaws.equiv _ _).symm (CategoryLaws.id_comp (F.map f)))

/-- Vertical composition of raw natural transformations in the target relation. -/
def rawNatCompose {F G H : RawFunctor cC cD} (α : RawNatTrans F G)
    (β : RawNatTrans G H) : RawNatTrans F H where
  app X := cD.comp (α.app X) (β.app X)
  naturality {A B} f := by
    have E := CategoryLaws.equiv (D := cD)
    exact (E _ _).trans
      ((E _ _).symm (CategoryLaws.assoc _ _ _))
      ((E _ _).trans
        (CategoryLaws.comp_congr (α.naturality f) ((E _ _).refl _))
        ((E _ _).trans
          (CategoryLaws.assoc _ _ _)
          ((E _ _).trans
            (CategoryLaws.comp_congr ((E _ _).refl _) (β.naturality f))
            ((E _ _).symm (CategoryLaws.assoc _ _ _)))))

/-- The source's functor category retains componentwise target equivalence,
even when that target relation differs from equality of raw representatives. -/
def rawFunctorCategory : CategoryData (RawFunctor cC cD) where
  Hom F G := RawNatTrans F G
  Rel α β := ∀ X, cD.Rel (α.app X) (β.app X)
  id F := rawNatIdentity cC cD F
  comp α β := rawNatCompose cC cD α β

/-- All functor-category laws follow pointwise from the actual target laws. -/
instance rawFunctorCategory_laws : CategoryLaws (rawFunctorCategory cC cD) where
  equiv _ _ := {
    refl := fun α X => (CategoryLaws.equiv _ _).refl (α.app X)
    symm := fun h X => (CategoryLaws.equiv _ _).symm (h X)
    trans := fun h h' X => (CategoryLaws.equiv _ _).trans (h X) (h' X) }
  comp_congr h h' X := CategoryLaws.comp_congr (h X) (h' X)
  id_comp α X := CategoryLaws.id_comp (α.app X)
  comp_id α X := CategoryLaws.comp_id (α.app X)
  assoc α β γ X := CategoryLaws.assoc (α.app X) (β.app X) (γ.app X)

/-- Equality in the source functor category reflects its component relation. -/
theorem rawFunctorCategory_map_eq_iff {F G : RawFunctor cC cD} (α β : RawNatTrans F G) :
    (rawFunctorCategory cC cD).quotientMap α =
        (rawFunctorCategory cC cD).quotientMap β ↔
      ∀ X, cD.Rel (α.app X) (β.app X) :=
  (rawFunctorCategory cC cD).quotientMap_eq_iff α β

end RawFunctorCategory


end ViCAR
