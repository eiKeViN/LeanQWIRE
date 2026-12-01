/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ForMathlib.CategoryTheory.Category.Cat.NatIso
public import ViCAR.Classes.Category.Native
public import ViCAR.Classes.Category.Pi
public import ViCAR.Classes.Functor.Quotient

/-!
# Categories and functors modulo natural isomorphism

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
abbrev naturallyIsomorphic {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] (F G : C ⥤ D) : Prop := IsIsomorphic F G

/-- Natural isomorphism is an equivalence relation, with no choice of a witness required. -/
theorem naturallyIsomorphic_equivalence {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] :
    Equivalence (naturallyIsomorphic (C := C) (D := D)) :=
  (isIsomorphicSetoid (C ⥤ D)).iseqv

/-- The source relation, on the bundled functors used by Mathlib's `Cat`. -/
abbrev catNatIsoRel : HomRel Cat.{v, u} := Cat.natIsoRel

/-- Natural isomorphism is stable under pre- and postcomposition of functors. -/
instance catNatIsoRel_congruence : Congruence (catNatIsoRel.{v, u}) :=
  Cat.natIsoRel_congruence

/-- The same source relation as raw ViCAR data, using Mathlib's proved congruence. -/
def catData : CategoryData Cat.{v, u} :=
  CategoryData.ofCongruence Cat catNatIsoRel

instance catData_laws : ViCAR.CategoryLaws (catData.{v, u}) :=
  CategoryData.ofCongruence_laws Cat catNatIsoRel

/-- The raw ViCAR quotient also preserves and reflects natural isomorphism. -/
theorem catData_map_eq_iff {C D : Cat.{v, u}} (F G : C ⟶ D) :
    catData.quotientMap F = catData.quotientMap G ↔
      naturallyIsomorphic F.toFunctor G.toFunctor := catData.quotientMap_eq_iff F G

/-- The source's raw congruence quotient agrees with the native quotient. -/
noncomputable def catDataEquivalence :
    catData.{v, u}.QuotientCat ≌ Cat.ModuloNatIso.{v, u} :=
  CategoryData.congruenceEquivalence Cat catNatIsoRel

set_option linter.checkUnivs false in
/-- Categories with functors identified precisely up to natural isomorphism.
The universe parameters deliberately match the two explicit universes of `Cat`. -/
abbrev CatModuloNatIso := Cat.ModuloNatIso.{v, u}

/-- Map categories and functors to the source's natural-isomorphism quotient. -/
def catProjection : Cat.{v, u} ⥤ CatModuloNatIso.{v, u} :=
  Cat.natIsoProjection

instance : catProjection.{v, u}.Full := inferInstanceAs Cat.natIsoProjection.Full

instance : catProjection.{v, u}.EssSurj := inferInstanceAs Cat.natIsoProjection.EssSurj

/-- Source-facing object semantics: quotient isomorphism is category equivalence. -/
theorem nonempty_catProjection_obj_iso_iff (C D : Cat.{v, u}) :
    Nonempty (catProjection.obj C ≅ catProjection.obj D) ↔ Nonempty (C ≌ D) :=
  Cat.nonempty_natIsoProjection_obj_iso_iff C D

/-- Send category equivalences to source quotient isomorphisms. -/
abbrev equivalenceToCatQuotientIso := @Cat.equivalenceToNatIsoQuotientIso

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

/- The source-facing names remain available here for the Cat port. Their
implementations belong to the generic raw category interfaces. -/
abbrev rawNatIdentity := @ViCAR.rawNatIdentity
abbrev rawNatCompose := @ViCAR.rawNatCompose
abbrev rawFunctorCategory := @ViCAR.rawFunctorCategory
abbrev rawFunctorCategory_laws := @ViCAR.rawFunctorCategory_laws
abbrev rawFunctorCategory_map_eq_iff := @ViCAR.rawFunctorCategory_map_eq_iff
abbrev rawProductCategory := @ViCAR.rawProductCategory
abbrev rawProductCategory_laws := @ViCAR.rawProductCategory_laws
abbrev rawProductComponent := @ViCAR.rawProductComponent
abbrev rawProductFunctor := @ViCAR.rawProductFunctor

end ViCAR.Models
