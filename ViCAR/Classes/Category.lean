/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.CategoryTheory.Quotient

/-!
# Raw categorical data and its lawful quotient

The source's morphism relation need not be Lean equality. Operations remain
available without laws; only `CategoryLaws` permits forming a Mathlib category.
Composition executes the left operand first, as does Mathlib's `≫`.
-/

@[expose] public section

universe u v u' v'

namespace ViCAR

/-- Operations and a chosen relation on raw morphisms, without assumed laws. -/
structure CategoryData (Obj : Type u) where
  /-- Raw typed morphisms, retaining their original representation. -/
  Hom : Obj → Obj → Type v
  /-- The consumer's semantic relation; it need not be raw equality. -/
  Rel : {A B : Obj} → Hom A B → Hom A B → Prop
  /-- Identity operation at each object. -/
  id : (A : Obj) → Hom A A
  /-- Sequential composition, executing its left operand first. -/
  comp : {A B C : Obj} → Hom A B → Hom B C → Hom A C

/-- Exactly the laws needed to quotient raw data into a category. -/
class CategoryLaws {Obj : Type u} (D : CategoryData.{u,v} Obj) : Prop where
  /-- The chosen relation is an equivalence on each hom type. -/
  equiv (A B : Obj) : Equivalence (@D.Rel A B)
  /-- Composition respects both operands' semantic equivalence. -/
  comp_congr {A B C : Obj} {f f' : D.Hom A B} {g g' : D.Hom B C} :
    D.Rel f f' → D.Rel g g' → D.Rel (D.comp f g) (D.comp f' g')
  /-- Left identity modulo the chosen relation. -/
  id_comp {A B : Obj} (f : D.Hom A B) : D.Rel (D.comp (D.id A) f) f
  /-- Right identity modulo the chosen relation. -/
  comp_id {A B : Obj} (f : D.Hom A B) : D.Rel (D.comp f (D.id B)) f
  /-- Associativity modulo the chosen relation. -/
  assoc {A B C E : Obj} (f : D.Hom A B) (g : D.Hom B C) (h : D.Hom C E) :
    D.Rel (D.comp (D.comp f g) h) (D.comp f (D.comp g h))

namespace CategoryData

variable {Obj : Type u} (D : CategoryData.{u,v} Obj)

/-- Objects of the quotient category, tagged by the selected raw data. -/
structure QuotientCat (D : CategoryData.{u,v} Obj) where
  /-- The underlying object, unchanged by the morphism quotient. -/
  obj : Obj

variable [CategoryLaws D]

/-- The original equivalence relation, without adding any identifications. -/
def homSetoid (A B : Obj) : Setoid (D.Hom A B) where
  r := D.Rel
  iseqv := CategoryLaws.equiv A B

open CategoryTheory

/-- Quotient composition is well-defined precisely because the raw laws hold. -/
instance quotientCategory : Category.{v} D.QuotientCat where
  Hom A B := Quotient (D.homSetoid A.obj B.obj)
  id A := Quotient.mk _ (D.id A.obj)
  comp f g := Quotient.liftOn₂ f g (fun f g => Quotient.mk _ (D.comp f g))
    (fun _ _ _ _ hf hg => Quotient.sound (CategoryLaws.comp_congr hf hg))
  id_comp := by
    intro A B f
    refine Quotient.inductionOn f (fun f => ?_)
    exact Quotient.sound (CategoryLaws.id_comp f)
  comp_id := by
    intro A B f
    refine Quotient.inductionOn f (fun f => ?_)
    exact Quotient.sound (CategoryLaws.comp_id f)
  assoc := by
    intro A B C E f g h
    refine Quotient.inductionOn₃ f g h (fun f g h => ?_)
    exact Quotient.sound (CategoryLaws.assoc f g h)

/-- Embed a raw morphism without discarding its chosen semantic relation. -/
def quotientMap {A B : Obj} (f : D.Hom A B) :
    (⟨A⟩ : D.QuotientCat) ⟶ ⟨B⟩ := Quotient.mk _ f

/-- Equality in the quotient preserves and reflects the original relation. -/
@[simp] theorem quotientMap_eq_iff {A B : Obj} (f g : D.Hom A B) :
    D.quotientMap f = D.quotientMap g ↔ D.Rel f g := Quotient.eq

@[simp] theorem quotientMap_id (A : Obj) :
    D.quotientMap (D.id A) = 𝟙 (⟨A⟩ : D.QuotientCat) := rfl

@[simp] theorem quotientMap_comp {A B C : Obj} (f : D.Hom A B) (g : D.Hom B C) :
    D.quotientMap (D.comp f g) = D.quotientMap f ≫ D.quotientMap g := rfl

/-- Every quotient morphism still has a raw representative. -/
theorem quotientMap_surjective (A B : Obj) :
    Function.Surjective (fun f : D.Hom A B => D.quotientMap f) := Quotient.mk_surjective

/-- A Mathlib category supplies raw data with equality as its relation. -/
def ofCategory (C : Type u) [CategoryTheory.Category.{v} C] : CategoryData C where
  Hom A B := A ⟶ B
  Rel f g := f = g
  id A := 𝟙 A
  comp f g := f ≫ g

/-- Reuse the existing Mathlib laws instead of requesting them from the user. -/
instance ofCategory_laws (C : Type u) [CategoryTheory.Category.{v} C] :
    CategoryLaws (ofCategory C) where
  equiv _ _ := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩
  comp_congr := by intros; subst_vars; rfl
  id_comp := CategoryTheory.Category.id_comp
  comp_id := CategoryTheory.Category.comp_id
  assoc := CategoryTheory.Category.assoc

/-- A congruence on an existing Mathlib category needs no new categorical proofs. -/
def ofCongruence (C : Type u) [CategoryTheory.Category.{v} C] (r : HomRel C) :
    CategoryData C where
  Hom A B := A ⟶ B
  Rel := fun {A B} f g => @r A B f g
  id A := 𝟙 A
  comp f g := f ≫ g

set_option backward.isDefEq.respectTransparency false in
instance ofCongruence_laws (C : Type u) [CategoryTheory.Category.{v} C]
    (r : HomRel C) [CategoryTheory.Congruence r] : CategoryLaws (ofCongruence C r) where
  equiv _ _ := CategoryTheory.Congruence.equivalence (r := r)
  comp_congr hf hg :=
    (CategoryTheory.Congruence.equivalence (r := r)).trans
      (CategoryTheory.HomRel.comp_right (r := r) _ hf)
      (CategoryTheory.HomRel.comp_left (r := r) _ hg)
  id_comp f := by
    change r (𝟙 _ ≫ f) f
    rw [CategoryTheory.Category.id_comp]
    exact
      (CategoryTheory.Congruence.equivalence (r := r)).refl f
  comp_id f := by
    change r (f ≫ 𝟙 _) f
    rw [CategoryTheory.Category.comp_id]
    exact
      (CategoryTheory.Congruence.equivalence (r := r)).refl f
  assoc f g h := by
    change r ((f ≫ g) ≫ h) (f ≫ g ≫ h)
    rw [CategoryTheory.Category.assoc]
    exact
      (CategoryTheory.Congruence.equivalence (r := r)).refl (f ≫ g ≫ h)

end CategoryData

/-- A functor on raw operations, whose laws and congruence are explicit. -/
structure RawFunctor {Obj : Type u} {Obj' : Type u'}
    (D : CategoryData.{u,v} Obj) (E : CategoryData.{u',v'} Obj') where
  /-- Object mapping. -/
  obj : Obj → Obj'
  /-- Morphism mapping. -/
  map : {A B : Obj} → D.Hom A B → E.Hom (obj A) (obj B)
  /-- Semantic equivalence is respected. -/
  map_rel {A B : Obj} {f g : D.Hom A B} : D.Rel f g → E.Rel (map f) (map g)
  /-- Identity preservation modulo the target relation. -/
  map_id (A : Obj) : E.Rel (map (D.id A)) (E.id (obj A))
  /-- Composition preservation modulo the target relation. -/
  map_comp {A B C : Obj} (f : D.Hom A B) (g : D.Hom B C) :
    E.Rel (map (D.comp f g)) (E.comp (map f) (map g))

namespace RawFunctor

open CategoryTheory

variable {Obj : Type u} {Obj' : Type u'}
  {D : CategoryData.{u,v} Obj} {E : CategoryData.{u',v'} Obj'}
  [CategoryLaws D] [CategoryLaws E]

/-- Descend a raw functor to the corresponding Mathlib categories. -/
def toQuotient (F : RawFunctor D E) : D.QuotientCat ⥤ E.QuotientCat where
  obj A := ⟨F.obj A.obj⟩
  map f := Quotient.liftOn f (fun f => E.quotientMap (F.map f))
    (fun _ _ h => (E.quotientMap_eq_iff _ _).2 (F.map_rel h))
  map_id A := (E.quotientMap_eq_iff _ _).2 (F.map_id A.obj)
  map_comp f g := by
    refine Quotient.inductionOn₂ f g (fun f g => ?_)
    exact (E.quotientMap_eq_iff _ _).2 (F.map_comp f g)

@[simp] theorem toQuotient_map (F : RawFunctor D E) {A B : Obj} (f : D.Hom A B) :
    F.toQuotient.map (D.quotientMap f) = E.quotientMap (F.map f) := rfl

end RawFunctor

/-- Naturality expressed in the actual target relation of raw functors. -/
structure RawNatTrans {Obj : Type u} {Obj' : Type u'}
    {D : CategoryData.{u,v} Obj} {E : CategoryData.{u',v'} Obj'}
    (F G : RawFunctor D E) where
  /-- Component at an object. -/
  app (A : Obj) : E.Hom (F.obj A) (G.obj A)
  /-- The naturality square commutes modulo the target relation. -/
  naturality {A B : Obj} (f : D.Hom A B) :
    E.Rel (E.comp (F.map f) (app B)) (E.comp (app A) (G.map f))

namespace RawNatTrans

open CategoryTheory

variable {Obj : Type u} {Obj' : Type u'}
  {D : CategoryData.{u,v} Obj} {E : CategoryData.{u',v'} Obj'}
  [CategoryLaws D] [CategoryLaws E] {F G : RawFunctor D E}

/-- Descend a raw natural transformation, retaining its component semantics. -/
def toQuotient (α : RawNatTrans F G) : F.toQuotient ⟶ G.toQuotient where
  app A := E.quotientMap (α.app A.obj)
  naturality := by
    intro A B f
    refine Quotient.inductionOn f (fun f => ?_)
    exact (E.quotientMap_eq_iff _ _).2 (α.naturality f)

/-- Pointwise target equivalence is exactly equality after descent. -/
theorem toQuotient_eq_iff (α β : RawNatTrans F G) :
    α.toQuotient = β.toQuotient ↔ ∀ A, E.Rel (α.app A) (β.app A) := by
  constructor
  · intro h A
    exact (E.quotientMap_eq_iff _ _).1 (congrArg (fun t => t.app ⟨A⟩) h)
  · intro h
    apply NatTrans.ext
    funext A
    exact (E.quotientMap_eq_iff _ _).2 (h A.obj)

end RawNatTrans

end ViCAR
