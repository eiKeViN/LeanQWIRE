/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ViCAR.Classes.Monoidal
public import Mathlib.CategoryTheory.Products.Basic
public import Mathlib.CategoryTheory.Opposites
public import Mathlib.CategoryTheory.Equivalence

/-! # Opposite categories and bifunctors over raw relations

Opposite operations retain the original relation with arrow direction reversed.
Raw bifunctors and their transformations descend to Mathlib functors from product
categories. Equality of descended components reflects the actual target relation;
it does not require equality of raw representatives.
-/

@[expose] public section

universe u v u₁ v₁ u₂ v₂

namespace ViCAR

open CategoryTheory

namespace CategoryData

/-- Reverse arrows and composition while retaining the original semantic relation. -/
def opposite {Obj : Type u} (D : CategoryData.{u,v} Obj) : CategoryData Objᵒᵖ where
  Hom A B := D.Hom B.unop A.unop
  Rel f g := D.Rel f g
  id A := D.id A.unop
  comp f g := D.comp g f

/-- Every opposite law is the corresponding original law, with directions reversed. -/
instance opposite_laws {Obj : Type u} (D : CategoryData.{u,v} Obj) [CategoryLaws D] :
    CategoryLaws D.opposite where
  equiv A B := CategoryLaws.equiv (D := D) B.unop A.unop
  comp_congr hf hg := CategoryLaws.comp_congr (D := D) hg hf
  id_comp f := CategoryLaws.comp_id (D := D) f
  comp_id f := CategoryLaws.id_comp (D := D) f
  assoc f g h := (CategoryLaws.equiv (D := D) _ _).symm (CategoryLaws.assoc (D := D) h g f)

variable {Obj : Type u} (D : CategoryData.{u,v} Obj) [CategoryLaws D]

/-- Quotienting the raw opposite agrees with taking the native opposite quotient. -/
def oppositeQuotientFunctor : D.opposite.QuotientCat ⥤ D.QuotientCatᵒᵖ where
  obj A := Opposite.op ⟨A.obj.unop⟩
  map f := Quiver.Hom.op f
  map_id _ := rfl
  map_comp f g := by
    refine Quotient.inductionOn₂ f g (fun f g => ?_)
    rfl

/-- The reverse comparison retains exactly the same raw representative. -/
def quotientOppositeFunctor : D.QuotientCatᵒᵖ ⥤ D.opposite.QuotientCat where
  obj A := ⟨Opposite.op A.unop.obj⟩
  map f := f.unop
  map_id _ := rfl
  map_comp f g := by
    change (g.unop ≫ f.unop) = _
    refine Quotient.inductionOn₂ f.unop g.unop (fun f g => ?_)
    rfl

/-- Opposite and raw hom-setoid quotient commute as categories. -/
def oppositeQuotientEquivalence : D.opposite.QuotientCat ≌ D.QuotientCatᵒᵖ where
  functor := D.oppositeQuotientFunctor
  inverse := D.quotientOppositeFunctor
  unitIso := NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro X Y f
    change f ≫ 𝟙 Y = 𝟙 X ≫ f
    rw [Category.comp_id, Category.id_comp])
  counitIso := NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro X Y f
    change f ≫ 𝟙 Y = 𝟙 X ≫ f
    rw [Category.comp_id, Category.id_comp])
  functor_unitIso_comp _ := by
    simp [oppositeQuotientFunctor, quotientOppositeFunctor]

end CategoryData

/-- A contravariant raw functor is an ordinary raw functor out of the raw opposite. -/
abbrev RawContraFunctor {Obj : Type u} {Obj' : Type u₁}
    (D : CategoryData.{u,v} Obj) (E : CategoryData.{u₁,v₁} Obj') :=
  RawFunctor D.opposite E

namespace RawContraFunctor

/-- A raw contrafunctor becomes an ordinary Mathlib functor on the native opposite. -/
def toQuotient {Obj : Type u} {Obj' : Type u₁}
    {D : CategoryData.{u,v} Obj} {E : CategoryData.{u₁,v₁} Obj'}
    [CategoryLaws D] [CategoryLaws E] (F : RawContraFunctor D E) :
    D.QuotientCatᵒᵖ ⥤ E.QuotientCat :=
  D.quotientOppositeFunctor ⋙ RawFunctor.toQuotient F

end RawContraFunctor

/-- A natural isomorphism whose raw components are inverse only modulo the target relation. -/
structure RawNatIso {Obj : Type u} {Obj' : Type u₁}
    {D : CategoryData.{u,v} Obj} {E : CategoryData.{u₁,v₁} Obj'}
    (F G : RawFunctor D E) where
  /-- Specified forward and inverse arrows at each source object. -/
  app (A : Obj) : IsoData E (F.obj A) (G.obj A)
  /-- Both inverse equations hold in the actual target relation. -/
  app_laws (A : Obj) : IsoLaws (app A)
  /-- The forward naturality square commutes modulo that same relation. -/
  naturality {A B : Obj} (f : D.Hom A B) :
    E.Rel (E.comp (F.map f) (app B).hom) (E.comp (app A).hom (G.map f))

namespace RawNatIso

variable {Obj : Type u} {Obj' : Type u₁}
  {D : CategoryData.{u,v} Obj} {E : CategoryData.{u₁,v₁} Obj'}
  {F G : RawFunctor D E}

/-- Forget inverse data, keeping the source's forward natural transformation. -/
def hom (α : RawNatIso F G) : RawNatTrans F G where
  app A := (α.app A).hom
  naturality := α.naturality

variable [CategoryLaws E]

/-- The specified inverse components are natural using only the target's laws.

For each raw arrow, cancel the component isomorphisms in the target quotient and
reflect the square back to its original relation. No source law is required.
-/
def inv (α : RawNatIso F G) : RawNatTrans G F where
  app A := (α.app A).inv
  naturality {A B} f := by
    apply (E.quotientMap_eq_iff _ _).1
    let IA := (α.app A).toQuotientIso (α.app_laws A)
    let IB := (α.app B).toQuotientIso (α.app_laws B)
    have h : E.quotientMap (F.map f) ≫ IB.hom =
        IA.hom ≫ E.quotientMap (G.map f) :=
      (E.quotientMap_eq_iff _ _).2 (α.naturality f)
    change E.quotientMap (G.map f) ≫ IB.inv = IA.inv ≫ E.quotientMap (F.map f)
    symm
    apply (Iso.inv_comp_eq IA).2
    simpa only [Category.assoc, IB.hom_inv_id, Category.comp_id] using
      congrArg (fun k => k ≫ IB.inv) h

variable [CategoryLaws D]

/-- A raw natural isomorphism descends to an actual Mathlib natural isomorphism. -/
def toQuotient (α : RawNatIso F G) : F.toQuotient ≅ G.toQuotient :=
  NatIso.ofComponents
    (fun A => (α.app A.obj).toQuotientIso (α.app_laws A.obj)) (by
      intro A B f
      refine Quotient.inductionOn f (fun f => ?_)
      exact (E.quotientMap_eq_iff _ _).2 (α.naturality f))

@[simp] theorem toQuotient_hom_app (α : RawNatIso F G) (A : Obj) :
    α.toQuotient.hom.app ⟨A⟩ = E.quotientMap (α.app A).hom := rfl

@[simp] theorem toQuotient_inv_app (α : RawNatIso F G) (A : Obj) :
    α.toQuotient.inv.app ⟨A⟩ = E.quotientMap (α.app A).inv := rfl

/-- Forward transformation descent agrees with the native isomorphism's forward map. -/
@[simp] theorem hom_toQuotient (α : RawNatIso F G) :
    α.hom.toQuotient = α.toQuotient.hom := rfl

/-- Inverse transformation descent agrees with the native isomorphism's inverse map. -/
@[simp] theorem inv_toQuotient (α : RawNatIso F G) :
    α.inv.toQuotient = α.toQuotient.inv := rfl

/-- A natural isomorphism is determined after descent by its forward component relations. -/
theorem toQuotient_eq_iff (α β : RawNatIso F G) :
    α.toQuotient = β.toQuotient ↔
      ∀ A, E.Rel (α.app A).hom (β.app A).hom := by
  constructor
  · intro h A
    exact (E.quotientMap_eq_iff _ _).1
      (congrArg (fun η => η.hom.app ⟨A⟩) h)
  · intro h
    apply Iso.ext
    apply NatTrans.ext
    funext A
    exact (E.quotientMap_eq_iff _ _).2 (h A.obj)

end RawNatIso

/-- A two-variable functor, preserving identities/composition modulo the target relation. -/
structure RawBifunctor {Obj : Type u} {Obj₁ : Type u₁} {Obj₂ : Type u₂}
    (D : CategoryData.{u,v} Obj) (E : CategoryData.{u₁,v₁} Obj₁)
    (T : CategoryData.{u₂,v₂} Obj₂) where
  /-- Object mapping in two arguments. -/
  obj : Obj → Obj₁ → Obj₂
  /-- Map a pair of raw arrows. -/
  map : {A B : Obj} → {A' B' : Obj₁} → D.Hom A B → E.Hom A' B' →
    T.Hom (obj A A') (obj B B')
  /-- Both source relations are respected. -/
  map_rel {A B : Obj} {A' B' : Obj₁}
      {f g : D.Hom A B} {f' g' : E.Hom A' B'} :
    D.Rel f g → E.Rel f' g' → T.Rel (map f f') (map g g')
  /-- Identity preservation in the actual target relation. -/
  map_id (A : Obj) (A' : Obj₁) :
    T.Rel (map (D.id A) (E.id A')) (T.id (obj A A'))
  /-- Joint composition preservation in the actual target relation. -/
  map_comp {A B C : Obj} {A' B' C' : Obj₁}
      (f : D.Hom A B) (g : D.Hom B C) (f' : E.Hom A' B') (g' : E.Hom B' C') :
    T.Rel (map (D.comp f g) (E.comp f' g'))
      (T.comp (map f f') (map g g'))

namespace RawBifunctor

variable {Obj : Type u} {Obj₁ : Type u₁} {Obj₂ : Type u₂}
  {D : CategoryData.{u,v} Obj} {E : CategoryData.{u₁,v₁} Obj₁}
  {T : CategoryData.{u₂,v₂} Obj₂}

/-- Exchange the two inputs without changing the target relation. -/
def commute (F : RawBifunctor D E T) : RawBifunctor E D T where
  obj A B := F.obj B A
  map f g := F.map g f
  map_rel hf hg := F.map_rel hg hf
  map_id A B := F.map_id B A
  map_comp f g f' g' := F.map_comp f' g' f g

variable [CategoryLaws D] [CategoryLaws E] [CategoryLaws T]

/-- Descend to a native functor from the product of the quotient categories. -/
def toQuotient (F : RawBifunctor D E T) : D.QuotientCat × E.QuotientCat ⥤ T.QuotientCat where
  obj A := ⟨F.obj A.1.obj A.2.obj⟩
  map f := Quotient.liftOn₂ f.1 f.2
    (fun f g => T.quotientMap (F.map f g))
    (fun _ _ _ _ hf hg => (T.quotientMap_eq_iff _ _).2 (F.map_rel hf hg))
  map_id A := (T.quotientMap_eq_iff _ _).2 (F.map_id A.1.obj A.2.obj)
  map_comp := by
    intro A B C f g
    rcases f with ⟨f, f'⟩
    rcases g with ⟨g, g'⟩
    refine Quotient.inductionOn₂ f f' (fun f f' => ?_)
    refine Quotient.inductionOn₂ g g' (fun g g' => ?_)
    exact (T.quotientMap_eq_iff _ _).2 (F.map_comp f g f' g')

/-- Reification of a representative pair is definitionally the raw bimap. -/
@[simp] theorem toQuotient_map (F : RawBifunctor D E T)
    {A B : Obj} {A' B' : Obj₁} (f : D.Hom A B) (g : E.Hom A' B') :
    F.toQuotient.map (Prod.mkHom (D.quotientMap f) (E.quotientMap g)) =
      T.quotientMap (F.map f g) := rfl

end RawBifunctor

/-- Naturality of components of a bifunctor, modulo the target raw relation. -/
structure RawBiNatTrans {Obj : Type u} {Obj₁ : Type u₁} {Obj₂ : Type u₂}
    {D : CategoryData.{u,v} Obj} {E : CategoryData.{u₁,v₁} Obj₁}
    {T : CategoryData.{u₂,v₂} Obj₂} (F G : RawBifunctor D E T) where
  /-- Component for a pair of objects. -/
  app (A : Obj) (A' : Obj₁) : T.Hom (F.obj A A') (G.obj A A')
  /-- The square commutes in the selected target equivalence. -/
  naturality {A B : Obj} {A' B' : Obj₁} (f : D.Hom A B) (g : E.Hom A' B') :
    T.Rel (T.comp (F.map f g) (app B B')) (T.comp (app A A') (G.map f g))

namespace RawBiNatTrans

variable {Obj : Type u} {Obj₁ : Type u₁} {Obj₂ : Type u₂}
  {D : CategoryData.{u,v} Obj} {E : CategoryData.{u₁,v₁} Obj₁}
  {T : CategoryData.{u₂,v₂} Obj₂}
  [CategoryLaws D] [CategoryLaws E] [CategoryLaws T] {F G : RawBifunctor D E T}

/-- Raw natural bitransformations descend to Mathlib natural transformations. -/
def toQuotient (α : RawBiNatTrans F G) : F.toQuotient ⟶ G.toQuotient where
  app A := T.quotientMap (α.app A.1.obj A.2.obj)
  naturality := by
    intro A B f
    rcases f with ⟨f, g⟩
    refine Quotient.inductionOn₂ f g (fun f g => ?_)
    exact (T.quotientMap_eq_iff _ _).2 (α.naturality f g)

/-- Equality after descent is precisely componentwise target equivalence. -/
theorem toQuotient_eq_iff (α β : RawBiNatTrans F G) :
    α.toQuotient = β.toQuotient ↔ ∀ A A', T.Rel (α.app A A') (β.app A A') := by
  constructor
  · intro h A A'
    exact (T.quotientMap_eq_iff _ _).1
      (congrArg (fun t => t.app (⟨A⟩, ⟨A'⟩)) h)
  · intro h
    apply NatTrans.ext
    funext A
    exact (T.quotientMap_eq_iff _ _).2 (h A.1.obj A.2.obj)

end RawBiNatTrans

/-- A raw natural bi-isomorphism with explicit inverse laws for every component. -/
structure RawBiNatIso {Obj : Type u} {Obj₁ : Type u₁} {Obj₂ : Type u₂}
    {D : CategoryData.{u,v} Obj} {E : CategoryData.{u₁,v₁} Obj₁}
    {T : CategoryData.{u₂,v₂} Obj₂} (F G : RawBifunctor D E T) where
  /-- Raw inverse pairs at object pairs. -/
  app (A : Obj) (A' : Obj₁) : IsoData T (F.obj A A') (G.obj A A')
  /-- The specified raw inverse pairs are inverse modulo the target relation. -/
  app_laws (A : Obj) (A' : Obj₁) : IsoLaws (app A A')
  /-- Forward-component naturality in the actual target relation. -/
  naturality {A B : Obj} {A' B' : Obj₁} (f : D.Hom A B) (g : E.Hom A' B') :
    T.Rel (T.comp (F.map f g) (app B B').hom)
      (T.comp (app A A').hom (G.map f g))

namespace RawBiNatIso

variable {Obj : Type u} {Obj₁ : Type u₁} {Obj₂ : Type u₂}
  {D : CategoryData.{u,v} Obj} {E : CategoryData.{u₁,v₁} Obj₁}
  {T : CategoryData.{u₂,v₂} Obj₂}
  [CategoryLaws D] [CategoryLaws E] [CategoryLaws T] {F G : RawBifunctor D E T}

/-- Descend the specified components to an actual native natural isomorphism. -/
def toQuotient (α : RawBiNatIso F G) : F.toQuotient ≅ G.toQuotient :=
  NatIso.ofComponents (fun A => (α.app A.1.obj A.2.obj).toQuotientIso
      (α.app_laws A.1.obj A.2.obj)) (by
    intro A B f
    rcases f with ⟨f, g⟩
    refine Quotient.inductionOn₂ f g (fun f g => ?_)
    exact (T.quotientMap_eq_iff _ _).2 (α.naturality f g))

/-- The forward transformation preserves the supplied raw components. -/
def hom (α : RawBiNatIso F G) : RawBiNatTrans F G where
  app A B := (α.app A B).hom
  naturality := α.naturality

@[simp] theorem toQuotient_hom_app (α : RawBiNatIso F G) (A : Obj) (A' : Obj₁) :
    α.toQuotient.hom.app (⟨A⟩, ⟨A'⟩) = T.quotientMap (α.app A A').hom := rfl

end RawBiNatIso

end ViCAR

