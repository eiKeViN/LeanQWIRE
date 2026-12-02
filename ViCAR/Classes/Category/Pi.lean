/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ViCAR.Classes.Category

/-!
# Products of raw categories

Pointwise assembly retains the component relations and requires no category laws.
-/

@[expose] public section

namespace ViCAR

universe v v₁ u u₁ w

section RawProducts

variable {I : Type w} {C : I → Type u} (cC : ∀ i, CategoryData.{u,v} (C i))

/-- Products of raw categories preserve the individual source relations. -/
def rawProductCategory : CategoryData (∀ i, C i) where
  Hom X Y := ∀ i, (cC i).Hom (X i) (Y i)
  Rel f g := ∀ i, (cC i).Rel (f i) (g i)
  id X i := (cC i).id (X i)
  comp f g i := (cC i).comp (f i) (g i)

/-- The component category laws prove the product category laws for all indices. -/
instance rawProductCategory_laws [∀ i, CategoryLaws (cC i)] :
    CategoryLaws (rawProductCategory cC) where
  equiv _ _ := {
    refl := fun f i => (CategoryLaws.equiv _ _).refl (f i)
    symm := fun h i => (CategoryLaws.equiv _ _).symm (h i)
    trans := fun h h' i => (CategoryLaws.equiv _ _).trans (h i) (h' i) }
  comp_congr h h' i := CategoryLaws.comp_congr (h i) (h' i)
  id_comp f i := CategoryLaws.id_comp (f i)
  comp_id f i := CategoryLaws.comp_id (f i)
  assoc f g h i := CategoryLaws.assoc (f i) (g i) (h i)

/-- Evaluation needs laws only for its selected target component. -/
def rawProductComponent (i : I) [CategoryLaws (cC i)] :
    RawFunctor (rawProductCategory cC) (cC i) where
  obj X := X i
  map f := f i
  map_rel h := h i
  map_id _ := (CategoryLaws.equiv _ _).refl _
  map_comp _ _ := (CategoryLaws.equiv _ _).refl _

/-- Assemble a family of raw functors; each target retains its own semantic relation. -/
def rawProductFunctor {A : Type u₁}
    (cA : CategoryData.{u₁,v₁} A) (F : ∀ i, RawFunctor cA (cC i)) :
    RawFunctor cA (rawProductCategory cC) where
  obj X i := (F i).obj X
  map f i := (F i).map f
  map_rel h i := (F i).map_rel h
  map_id X i := (F i).map_id X
  map_comp f g i := (F i).map_comp f g

end RawProducts

end ViCAR
