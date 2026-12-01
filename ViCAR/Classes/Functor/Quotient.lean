/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ViCAR.Classes.Functor.Category

/-!
# Comparison of raw and native functor categories

Quotienting componentwise target equivalence gives the native category of functors
between the quotient categories. Lifting native arrows and functors chooses raw
representatives explicitly; the comparison itself is computable.
-/

@[expose] public section

namespace ViCAR

open CategoryTheory

universe u v u' v'

variable {C : Type u} {C' : Type u'}
  (D : CategoryData.{u,v} C) (E : CategoryData.{u',v'} C')
  [CategoryLaws D] [CategoryLaws E]

/-- Compare the quotient of the raw functor category with the native functor category. -/
def rawFunctorCategoryComparison :
    (rawFunctorCategory D E).QuotientCat ⥤ (D.QuotientCat ⥤ E.QuotientCat) where
  obj F := F.obj.toQuotient
  map α := Quotient.liftOn α RawNatTrans.toQuotient
    (fun _ _ h => (RawNatTrans.toQuotient_eq_iff _ _).2 h)
  map_id F := by
    apply NatTrans.ext
    rfl
  map_comp α β := by
    refine Quotient.inductionOn₂ α β (fun α β => ?_)
    apply NatTrans.ext
    rfl

@[simp] theorem rawFunctorCategoryComparison_obj (F : RawFunctor D E) :
    (rawFunctorCategoryComparison D E).obj ⟨F⟩ = F.toQuotient := rfl

@[simp] theorem rawFunctorCategoryComparison_map {F G : RawFunctor D E}
    (α : RawNatTrans F G) :
    (rawFunctorCategoryComparison D E).map
      ((rawFunctorCategory D E).quotientMap α) = α.toQuotient := rfl

instance : (rawFunctorCategoryComparison D E).Faithful where
  map_injective {X Y} {α β} h := by
    revert h
    refine Quotient.inductionOn₂ α β (fun α β h => ?_)
    exact Quotient.sound ((RawNatTrans.toQuotient_eq_iff α β).1 h)

namespace RawNatTrans

/-- A chosen representative of a native transformation component, with raw endpoints. -/
noncomputable def ofQuotientApp {F G : RawFunctor D E}
    (α : F.toQuotient ⟶ G.toQuotient) (A : C) : E.Hom (F.obj A) (G.obj A) :=
  (α.app ⟨A⟩).out

@[simp] theorem quotientMap_ofQuotientApp {F G : RawFunctor D E}
    (α : F.toQuotient ⟶ G.toQuotient) (A : C) :
    E.quotientMap (ofQuotientApp D E α A) = α.app ⟨A⟩ := Quotient.out_eq _

/-- Lift a native natural transformation by choosing representatives of its components. -/
noncomputable def ofQuotient {F G : RawFunctor D E}
    (α : F.toQuotient ⟶ G.toQuotient) : RawNatTrans F G where
  app A := ofQuotientApp D E α A
  naturality {A B} f := by
    apply (E.quotientMap_eq_iff _ _).1
    rw [E.quotientMap_comp, E.quotientMap_comp]
    rw [quotientMap_ofQuotientApp, quotientMap_ofQuotientApp]
    exact α.naturality (D.quotientMap f)

/-- The selected components descend to the original native transformation. -/
@[simp] theorem ofQuotient_toQuotient {F G : RawFunctor D E}
    (α : F.toQuotient ⟶ G.toQuotient) :
    (ofQuotient D E α).toQuotient = α := by
  apply NatTrans.ext
  funext A
  change E.quotientMap (ofQuotientApp D E α A.obj) = α.app ⟨A.obj⟩
  exact quotientMap_ofQuotientApp D E α A.obj

end RawNatTrans

instance : (rawFunctorCategoryComparison D E).Full where
  map_surjective α := ⟨(rawFunctorCategory D E).quotientMap
    (RawNatTrans.ofQuotient D E α), RawNatTrans.ofQuotient_toQuotient D E α⟩

namespace RawFunctor

/-- Lift a native functor by choosing representatives of its mapped morphisms.

The object carrier of each quotient is retained, so only arrows require choice.
-/
noncomputable def ofQuotient (F : D.QuotientCat ⥤ E.QuotientCat) : RawFunctor D E where
  obj A := (F.obj ⟨A⟩).obj
  map f := (F.map (D.quotientMap f)).out
  map_rel h := by
    apply (E.quotientMap_eq_iff _ _).1
    change Quotient.mk _ _ = Quotient.mk _ _
    simp only [Quotient.out_eq]
    rw [(D.quotientMap_eq_iff _ _).2 h]
  map_id A := by
    apply (E.quotientMap_eq_iff _ _).1
    rw [show E.quotientMap _ = F.map (D.quotientMap (D.id A)) from Quotient.out_eq _]
    simpa only [CategoryData.quotientMap_id] using F.map_id ⟨A⟩
  map_comp f g := by
    apply (E.quotientMap_eq_iff _ _).1
    rw [E.quotientMap_comp]
    rw [show E.quotientMap _ = F.map (D.quotientMap (D.comp f g)) from Quotient.out_eq _]
    rw [show E.quotientMap _ = F.map (D.quotientMap f) from Quotient.out_eq _]
    rw [show E.quotientMap _ = F.map (D.quotientMap g) from Quotient.out_eq _]
    simpa only [CategoryData.quotientMap_comp] using
      F.map_comp (D.quotientMap f) (D.quotientMap g)

/-- Lifting a native functor and descending again retains it as a functor. -/
@[simp] theorem ofQuotient_toQuotient (F : D.QuotientCat ⥤ E.QuotientCat) :
    (ofQuotient D E F).toQuotient = F := by
  refine Functor.ext (fun A => rfl) ?_
  intro A B f
  refine Quotient.inductionOn f (fun f => ?_)
  change E.quotientMap ((F.map (D.quotientMap f)).out) =
    𝟙 _ ≫ F.map (D.quotientMap f) ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]
  exact Quotient.out_eq (F.map (D.quotientMap f))

/-- Reifying a raw interpretation may change representatives, but preserves their relation. -/
theorem ofQuotient_toQuotient_map_rel (F : RawFunctor D E)
    {A B : C} (f : D.Hom A B) :
    E.Rel ((ofQuotient D E F.toQuotient).map f) (F.map f) := by
  apply (E.quotientMap_eq_iff _ _).1
  exact Quotient.out_eq (F.toQuotient.map (D.quotientMap f))

end RawFunctor

instance : (rawFunctorCategoryComparison D E).EssSurj where
  mem_essImage F := ⟨⟨RawFunctor.ofQuotient D E F⟩,
    ⟨eqToIso (RawFunctor.ofQuotient_toQuotient D E F)⟩⟩

instance : (rawFunctorCategoryComparison D E).IsEquivalence := {}

/-- Raw transformations modulo target equivalence recover the native functor category. -/
noncomputable def rawFunctorCategoryEquivalence :
    (rawFunctorCategory D E).QuotientCat ≌ (D.QuotientCat ⥤ E.QuotientCat) :=
  (rawFunctorCategoryComparison D E).asEquivalence

end ViCAR
