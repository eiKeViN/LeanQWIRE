/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.CategoryTheory.Category.Cat
public import Mathlib.CategoryTheory.Quotient
public import Mathlib.CategoryTheory.Pi.Basic
public import Mathlib.CategoryTheory.Whiskering
public import ViCAR.Classes.Category

/-! # Categories and functors modulo natural isomorphism

The source's category of categories identifies functors when they are naturally
isomorphic. This module uses Mathlib's category of categories and its congruence
quotient; it does not replace natural isomorphism by equality of functors.
Functor categories and indexed products retain their pointwise morphism laws.
-/

@[expose] public section

namespace ViCAR.Models

open CategoryTheory

universe v u v₁ v₂ u₁ u₂ w

/-- The source relation on functors: there exists a natural isomorphism. -/
def naturallyIsomorphic {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] (F G : C ⥤ D) : Prop := Nonempty (F ≅ G)

/-- Natural isomorphism is an equivalence relation, with no choice of a witness required. -/
theorem naturallyIsomorphic_equivalence {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] :
    Equivalence (naturallyIsomorphic (C := C) (D := D)) where
  refl F := ⟨Iso.refl F⟩
  symm := fun ⟨e⟩ => ⟨e.symm⟩
  trans := fun ⟨e⟩ ⟨e'⟩ => ⟨e ≪≫ e'⟩

/-- The source relation, on the bundled functors used by Mathlib's `Cat`. -/
def catNatIsoRel : HomRel Cat.{v, u} :=
  fun _ _ F G => naturallyIsomorphic F.toFunctor G.toFunctor

/-- Natural isomorphism is stable under pre- and postcomposition of functors. -/
instance catNatIsoRel_congruence : Congruence (catNatIsoRel.{v, u}) where
  equivalence := {
    refl := fun F => ⟨Iso.refl F.toFunctor⟩
    symm := fun ⟨e⟩ => ⟨e.symm⟩
    trans := fun ⟨e⟩ ⟨e'⟩ => ⟨e ≪≫ e'⟩ }
  comp_left := by
    intro X Y Z F G H h
    obtain ⟨e⟩ := h
    exact ⟨CategoryTheory.Functor.isoWhiskerLeft F.toFunctor e⟩
  comp_right := by
    intro X Y Z F G H h
    obtain ⟨e⟩ := h
    exact ⟨CategoryTheory.Functor.isoWhiskerRight e H.toFunctor⟩

/-- The same source relation as raw ViCAR data, using Mathlib's proved congruence. -/
def catData : CategoryData Cat.{v, u} :=
  CategoryData.ofCongruence Cat catNatIsoRel

instance catData_laws : ViCAR.CategoryLaws (catData.{v, u}) :=
  CategoryData.ofCongruence_laws Cat catNatIsoRel

/-- The raw ViCAR quotient also preserves and reflects natural isomorphism. -/
theorem catData_map_eq_iff {C D : Cat.{v, u}} (F G : C ⟶ D) :
    catData.quotientMap F = catData.quotientMap G ↔
      naturallyIsomorphic F.toFunctor G.toFunctor := catData.quotientMap_eq_iff F G

set_option linter.checkUnivs false in
/-- Categories with functors identified precisely up to natural isomorphism.
The universe parameters deliberately match the two explicit universes of `Cat`. -/
abbrev CatModuloNatIso := CategoryTheory.Quotient (catNatIsoRel.{v, u})

/-- Map categories and functors to the source's natural-isomorphism quotient. -/
def catProjection : Cat.{v, u} ⥤ CatModuloNatIso.{v, u} :=
  CategoryTheory.Quotient.functor catNatIsoRel

/-- The quotient makes exactly the identifications required by the source relation. -/
theorem catProjection_map_eq_iff {C D : Cat.{v, u}} (F G : C ⟶ D) :
    catProjection.map F = catProjection.map G ↔ naturallyIsomorphic F.toFunctor G.toFunctor :=
  CategoryTheory.Quotient.functor_map_eq_iff catNatIsoRel F G

/-- Source-facing variant of quotient reflection, with unbundled functor arguments. -/
theorem functor_class_eq_iff {C : Type u} [Category.{v} C]
    {D : Type u} [Category.{v} D] (F G : C ⥤ D) :
    catProjection.map F.toCatHom = catProjection.map G.toCatHom ↔ naturallyIsomorphic F G :=
  catProjection_map_eq_iff F.toCatHom G.toCatHom

/-- On ordinary Mathlib categories, the source's componentwise natural-transformation
relation is exactly equality; `NatTrans.ext` supplies the reverse implication. -/
theorem natTrans_eq_iff_components {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] {F G : C ⥤ D} (α β : F ⟶ G) :
    α = β ↔ ∀ X, α.app X = β.app X := by
  constructor
  · rintro rfl X
    rfl
  · intro h
    exact NatTrans.ext (funext h)

/-- Composition in the reused functor category is composition of components. -/
theorem natTrans_comp_component {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] {F G H : C ⥤ D}
    (α : F ⟶ G) (β : G ⟶ H) (X : C) :
    (α ≫ β).app X = α.app X ≫ β.app X := rfl

/-- Indexed product categories use componentwise arrows for every index type,
including empty and infinite index types. -/
theorem pi_morphism_eq_iff {I : Type w} {C : I → Type u} [∀ i, Category.{v} (C i)]
    {X Y : ∀ i, C i} (f g : X ⟶ Y) : f = g ↔ ∀ i, f i = g i := by
  exact ⟨fun h i => congrFun h i, fun h => funext h⟩

/-- Source component projection is Mathlib's evaluation functor. -/
def productComponent {I : Type w} (C : I → Type u) [∀ i, Category.{v} (C i)]
    (i : I) : (∀ i, C i) ⥤ C i := CategoryTheory.Pi.eval C i

/-- Assemble an arbitrary indexed family of functors into the source product functor. -/
def productFunctor {I : Type w} {C : I → Type u} [∀ i, Category.{v} (C i)]
    {A : Type u₁} [Category.{v₁} A] (F : ∀ i, A ⥤ C i) :
    A ⥤ ∀ i, C i := Functor.pi' F

/-- Projection of the assembled functor recovers its component, up to natural isomorphism. -/
def productFunctorComponent {I : Type w} {C : I → Type u} [∀ i, Category.{v} (C i)]
    {A : Type u₁} [Category.{v₁} A] (F : ∀ i, A ⥤ C i) (i : I) :
    productFunctor F ⋙ productComponent C i ≅ F i := Functor.pi'CompEval F i

/-- The source's isomorphism of indexed objects is assembled componentwise. -/
def productIso {I : Type w} {C : I → Type u} [∀ i, Category.{v} (C i)]
    {X Y : ∀ i, C i} (e : ∀ i, X i ≅ Y i) : X ≅ Y := CategoryTheory.Pi.isoMk e

section RawFunctorCategory

variable {C : Type u₁} {D : Type u₂}
  (cC : CategoryData.{u₁,v₁} C) (cD : CategoryData.{u₂,v₂} D)
  [CategoryLaws cC] [CategoryLaws cD]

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
    apply (cD.quotientMap_eq_iff _ _).1
    change F.toQuotient.map (cC.quotientMap f) ≫
        ((α.toQuotient ≫ β.toQuotient).app ⟨B⟩) =
      (α.toQuotient ≫ β.toQuotient).app ⟨A⟩ ≫
        H.toQuotient.map (cC.quotientMap f)
    exact (α.toQuotient ≫ β.toQuotient).naturality _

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

/-- Evaluation is the source component functor, without quotienting its output early. -/
def rawProductComponent [∀ i, CategoryLaws (cC i)] (i : I) :
    RawFunctor (rawProductCategory cC) (cC i) where
  obj X := X i
  map f := f i
  map_rel h := h i
  map_id _ := (CategoryLaws.equiv _ _).refl _
  map_comp _ _ := (CategoryLaws.equiv _ _).refl _

/-- Assemble a family of raw functors; each target retains its own semantic relation. -/
def rawProductFunctor [∀ i, CategoryLaws (cC i)] {A : Type u₁}
    (cA : CategoryData.{u₁,v₁} A) (F : ∀ i, RawFunctor cA (cC i)) :
    RawFunctor cA (rawProductCategory cC) where
  obj X i := (F i).obj X
  map f i := (F i).map f
  map_rel h i := (F i).map_rel h
  map_id X i := (F i).map_id X
  map_comp f g i := (F i).map_comp f g

end RawProducts

end ViCAR.Models
