/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ViCAR.Models.Setoids
public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Limits.Types.Limits
public import Mathlib.CategoryTheory.Limits.Types.Colimits

/-! # Interpreting representative setoids as ordinary quotient types

The raw model keeps representatives and lawless indexing data. Its morphism
quotient nevertheless has a fully faithful interpretation into `Type`, with an
explicit equivalence and compatibility maps for product and sum constructions.
-/

@[expose] public section

universe u v

namespace ViCAR.Setoids

open CategoryTheory

/-- The ordinary type represented by a setoid object. -/
abbrev quotientType (A : Obj.{u}) := Quotient A.setoid

/-- Semantic interpretation of the source's quotient category. -/
def quotientFunctor : Cat.{u} ⥤ Type u where
  obj A := quotientType A.obj
  map f := Quotient.liftOn f (fun f => ↾f.quotientMap) (by
    intro f g h
    exact congrArg TypeCat.ofHom ((Setoid.Hom.quotientMap_eq_iff f g).2 h))
  map_id A := by
    ext q
    induction q using Quotient.inductionOn
    rfl
  map_comp f g := by
    refine Quotient.inductionOn₂ f g (fun f g => ?_)
    ext q
    induction q using Quotient.inductionOn
    rfl

@[simp] theorem quotientFunctor_map {A B : Obj.{u}} (f : Map A B) :
    quotientFunctor.map (map f) = ↾f.quotientMap := rfl

instance : quotientFunctor.{u}.Faithful where
  map_injective {X Y} {f g} h := by
    revert h
    refine Quotient.inductionOn₂ f g (fun f g h => ?_)
    apply Quotient.sound
    apply (Setoid.Hom.quotientMap_eq_iff f g).1
    funext q
    exact congrArg (fun k : quotientType X.obj ⟶ quotientType Y.obj => k q) h

instance : quotientFunctor.{u}.Full where
  map_surjective {X Y} f := by
    refine ⟨map (Setoid.Hom.ofQuotient f), ?_⟩
    apply ConcreteCategory.hom_ext
    intro q
    exact congrFun (Setoid.Hom.quotientMap_ofQuotient f) q

instance : quotientFunctor.{u}.EssSurj where
  mem_essImage X :=
    ⟨object (discrete X), ⟨(Setoid.quotientTrivialEquiv _ (fun {_ _} h => h)).toIso⟩⟩

instance : quotientFunctor.{u}.IsEquivalence := {}

/-- After quotienting maps, the representative model is equivalent to ordinary types. -/
noncomputable def quotientEquivalence : Cat.{u} ≌ Type u := quotientFunctor.asEquivalence

/-- Ordinary small diagrams have limits, transferred through the quotient interpretation. -/
instance : Limits.HasLimitsOfSize.{u, u} Cat.{u} :=
  Adjunction.has_limits_of_equivalence quotientFunctor

/-- The same interpretation transfers colimits of ordinary small diagrams. -/
instance : Limits.HasColimitsOfSize.{u, u} Cat.{u} :=
  Adjunction.has_colimits_of_equivalence quotientFunctor

/-- Binary product compatibility reuses Mathlib's product quotient equivalence. -/
def quotientProdEquiv (A B : Obj.{u}) :
    quotientType (prod A B) ≃ quotientType A × quotientType B :=
  (Setoid.prodQuotientEquiv A.setoid B.setoid).symm

@[simp] theorem quotientProdEquiv_mk (A B : Obj.{u}) (a : A) (b : B) :
    quotientProdEquiv A B (Quotient.mk _ (a, b)) =
      (Quotient.mk A.setoid a, Quotient.mk B.setoid b) := rfl

/-- Arbitrary product compatibility reuses Mathlib's dependent-product equivalence. -/
noncomputable def quotientPiEquiv {I : Type v} (F : I → Obj.{u}) :
    quotientType (pi F) ≃ (∀ i : I, quotientType (F i)) :=
  (Setoid.piQuotientEquiv (fun i => (F i).setoid)).symm

@[simp] theorem quotientPiEquiv_mk {I : Type v} (F : I → Obj.{u}) (f : ∀ i, F i) (i : I) :
    quotientPiEquiv F (Quotient.mk _ f) i = Quotient.mk (F i).setoid (f i) := rfl

/-- Binary coproduct compatibility uses the general disjoint-sum setoid construction. -/
def quotientSumEquiv (A B : Obj.{u}) :
    quotientType (sum A B) ≃ quotientType A ⊕ quotientType B :=
  Setoid.sumQuotientEquiv A.setoid B.setoid

/-- Indexed coproduct compatibility preserves its original summand tags. -/
def quotientSigmaEquiv {I : Type u} (F : I → Obj.{u}) :
    quotientType (sigma F) ≃ Σ i, quotientType (F i) :=
  Setoid.sigmaQuotientEquiv (fun i => (F i).setoid)

/-- Exponential classes are exactly functions on the represented quotient types. -/
noncomputable def quotientExponentialEquiv (A B : Obj.{u}) :
    quotientType (exponential A B) ≃ (quotientType A → quotientType B) :=
  Setoid.Hom.quotientHomEquiv A.setoid B.setoid

@[simp] theorem quotientExponentialEquiv_mk (A B : Obj.{u}) (f : Map A B) :
    quotientExponentialEquiv A B (Quotient.mk _ f) = f.quotientMap := rfl

end ViCAR.Setoids
