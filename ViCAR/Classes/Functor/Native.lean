/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ViCAR.Classes.Functor

/-!
# Interpretation of the exact raw hom quotient

Functors into an ordinary category are exactly relation-respecting interpretations
of the raw operations. The equivalence below uses the given hom relation itself;
it never replaces it by a generated congruence. Transformations and isomorphisms
also lift, so the interpretation boundary retains naturality.
-/

@[expose] public section

universe u v u' v'

namespace ViCAR

open CategoryTheory

namespace CategoryData

variable {Obj : Type u} (D : CategoryData.{u,v} Obj) [CategoryLaws D]

/-- Composing a semantic equality with a fixed arrow on its left preserves it. -/
theorem rel_comp_left {A B C : Obj} (f : D.Hom A B) {g h : D.Hom B C}
    (hgh : D.Rel g h) : D.Rel (D.comp f g) (D.comp f h) :=
  CategoryLaws.comp_congr ((CategoryLaws.equiv A B).refl f) hgh

/-- Composing a semantic equality with a fixed arrow on its right preserves it. -/
theorem rel_comp_right {A B C : Obj} {f g : D.Hom A B} (hfg : D.Rel f g)
    (h : D.Hom B C) : D.Rel (D.comp f h) (D.comp g h) :=
  CategoryLaws.comp_congr hfg ((CategoryLaws.equiv B C).refl h)

/-- Eliminate a quotient morphism by checking its actual raw representatives. -/
@[elab_as_elim] theorem quotientHom_induction {A B : D.QuotientCat}
    {P : (A ⟶ B) → Prop} (h : ∀ f : D.Hom A.obj B.obj, P (D.quotientMap f))
    (f : A ⟶ B) : P f := Quotient.inductionOn f h

end CategoryData

namespace RawFunctor

variable {Obj : Type u} {D : CategoryData.{u,v} Obj} [CategoryLaws D]
  {C : Type u'} [Category.{v'} C]

/-- Interpret the exact quotient directly in a native category. -/
def quotientLift (F : RawFunctor D (CategoryData.ofCategory C)) : D.QuotientCat ⥤ C where
  obj A := F.obj A.obj
  map f := Quotient.liftOn f (fun f => F.map f) (fun _ _ h => F.map_rel h)
  map_id A := F.map_id A.obj
  map_comp f g := by
    refine Quotient.inductionOn₂ f g (fun f g => ?_)
    exact F.map_comp f g

@[simp] theorem quotientLift_obj (F : RawFunctor D (CategoryData.ofCategory C)) (A : Obj) :
    F.quotientLift.obj ⟨A⟩ = F.obj A := rfl

@[simp] theorem quotientLift_map (F : RawFunctor D (CategoryData.ofCategory C))
    {A B : Obj} (f : D.Hom A B) : F.quotientLift.map (D.quotientMap f) = F.map f := rfl

/-- Restrict an ordinary interpretation to the raw operations. -/
def quotientRestrict (G : D.QuotientCat ⥤ C) : RawFunctor D (CategoryData.ofCategory C) where
  obj A := G.obj ⟨A⟩
  map f := G.map (D.quotientMap f)
  map_rel h := congrArg G.map ((D.quotientMap_eq_iff _ _).2 h)
  map_id A := G.map_id ⟨A⟩
  map_comp f g := G.map_comp (D.quotientMap f) (D.quotientMap g)

@[simp] theorem quotientLift_restrict (G : D.QuotientCat ⥤ C) :
    quotientLift (quotientRestrict G) = G := by
  fapply Functor.hext
  · rintro ⟨A⟩
    rfl
  · rintro ⟨A⟩ ⟨B⟩ f
    refine Quotient.inductionOn f (fun f => ?_)
    rfl

@[simp] theorem quotientRestrict_lift (F : RawFunctor D (CategoryData.ofCategory C)) :
    quotientRestrict (quotientLift F) = F := by
  cases F
  rfl

/-- Universal property of the exact semantic quotient, including both round trips. -/
def quotientUniversalEquiv : RawFunctor D (CategoryData.ofCategory C) ≃ (D.QuotientCat ⥤ C) where
  toFun := quotientLift
  invFun := quotientRestrict
  left_inv := quotientRestrict_lift
  right_inv := quotientLift_restrict

/-- A quotient interpretation is determined by its restriction to raw arrows. -/
theorem quotient_ext {G H : D.QuotientCat ⥤ C}
    (h : quotientRestrict G = quotientRestrict H) : G = H :=
  quotientUniversalEquiv.symm.injective h

/-- The lift is the unique native interpretation with the prescribed restriction. -/
theorem quotientLift_unique (F : RawFunctor D (CategoryData.ofCategory C))
    (G : D.QuotientCat ⥤ C) (h : quotientRestrict G = F) : G = F.quotientLift := by
  apply quotient_ext
  simpa using h

end RawFunctor

namespace RawNatTrans

variable {Obj : Type u} {D : CategoryData.{u,v} Obj} [CategoryLaws D]
  {C : Type u'} [Category.{v'} C]
  {F G : RawFunctor D (CategoryData.ofCategory C)}

/-- Lift a raw naturality square through the exact hom quotient. -/
def quotientLift (α : RawNatTrans F G) : F.quotientLift ⟶ G.quotientLift where
  app A := α.app A.obj
  naturality := by
    intro A B f
    refine Quotient.inductionOn f (fun f => ?_)
    exact α.naturality f

/-- Restrict a transformation between interpretations to its original components. -/
def quotientRestrict (α : F.quotientLift ⟶ G.quotientLift) : RawNatTrans F G where
  app A := α.app ⟨A⟩
  naturality f := α.naturality (D.quotientMap f)

@[simp] theorem quotientLift_app (α : RawNatTrans F G) (A : Obj) :
    α.quotientLift.app ⟨A⟩ = α.app A := rfl

/-- Natural transformations are preserved and reflected by interpretation. -/
def quotientUniversalEquiv : RawNatTrans F G ≃ (F.quotientLift ⟶ G.quotientLift) where
  toFun := quotientLift
  invFun := quotientRestrict
  left_inv α := by cases α; rfl
  right_inv α := by apply NatTrans.ext; rfl

end RawNatTrans

namespace RawNatIso

variable {Obj : Type u} {D : CategoryData.{u,v} Obj} [CategoryLaws D]
  {C : Type u'} [Category.{v'} C]
  {F G : RawFunctor D (CategoryData.ofCategory C)}

/-- Interpret a raw natural isomorphism as an ordinary natural isomorphism. -/
def quotientLift (α : RawNatIso F G) : F.quotientLift ≅ G.quotientLift :=
  NatIso.ofComponents (fun A =>
    { hom := (α.app A.obj).hom
      inv := (α.app A.obj).inv
      hom_inv_id := (α.app_laws A.obj).hom_inv_id
      inv_hom_id := (α.app_laws A.obj).inv_hom_id }) (by
        intro A B f
        refine Quotient.inductionOn f (fun f => ?_)
        exact α.naturality f)

/-- Recover the specified inverse components of a native natural isomorphism. -/
def quotientRestrict (α : F.quotientLift ≅ G.quotientLift) : RawNatIso F G where
  app A := IsoData.ofIso (α.app ⟨A⟩)
  app_laws A := IsoData.ofIso_laws (α.app ⟨A⟩)
  naturality f := α.hom.naturality (D.quotientMap f)

@[simp] theorem quotientLift_hom_app (α : RawNatIso F G) (A : Obj) :
    α.quotientLift.hom.app ⟨A⟩ = (α.app A).hom := rfl

/-- Chosen raw inverse data and native natural isomorphisms correspond exactly. -/
def quotientUniversalEquiv : RawNatIso F G ≃ (F.quotientLift ≅ G.quotientLift) where
  toFun := quotientLift
  invFun := quotientRestrict
  left_inv α := by cases α; rfl
  right_inv α := by ext A; rfl

end RawNatIso

end ViCAR
