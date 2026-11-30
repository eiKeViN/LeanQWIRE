/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ViCAR.Classes.Category
public import Mathlib.CategoryTheory.Equivalence

/-! # Native categorical interpretations of the raw adapters

Raw operations whose laws hold only semantically retain their own interface.
For the adapters from ordinary categories and congruences, the resulting quotient
is equivalent to the original category or its native Mathlib quotient.
-/

@[expose] public section

namespace ViCAR.CategoryData

open CategoryTheory

universe u v
variable (C : Type u) [Category.{v} C]

/-- Interpret the equality-relation adapter in the original category. -/
def equalityFunctor : (ofCategory C).QuotientCat ⥤ C where
  obj X := X.obj
  map f := Quotient.liftOn f (fun f => f) (fun _ _ h => h)
  map_id _ := rfl
  map_comp f g := by
    refine Quotient.inductionOn₂ f g (fun _ _ => rfl)

@[simp] theorem equalityFunctor_map {X Y : C} (f : X ⟶ Y) :
    (equalityFunctor C).map ((ofCategory C).quotientMap f) = f := rfl

instance : (equalityFunctor C).Faithful where
  map_injective {X Y} {f g} h := by
    revert h
    refine Quotient.inductionOn₂ f g (fun f g h => Quotient.sound h)

instance : (equalityFunctor C).Full where
  map_surjective f := ⟨(ofCategory C).quotientMap f, rfl⟩

instance : (equalityFunctor C).EssSurj where
  mem_essImage X := ⟨⟨X⟩, ⟨Iso.refl X⟩⟩

instance : (equalityFunctor C).IsEquivalence := {}

/-- The equality adapter changes representation but not the underlying category. -/
noncomputable def equalityEquivalence : (ofCategory C).QuotientCat ≌ C :=
  (equalityFunctor C).asEquivalence

variable (r : HomRel C) [Congruence r]

/-- Compare the raw congruence adapter with Mathlib's congruence quotient. -/
def congruenceFunctor : (ofCongruence C r).QuotientCat ⥤ CategoryTheory.Quotient r where
  obj X := ⟨X.obj⟩
  map f := Quotient.liftOn f (fun f => (CategoryTheory.Quotient.functor r).map f)
    (fun _ _ h => CategoryTheory.Quotient.sound r h)
  map_id _ := rfl
  map_comp f g := by
    refine Quotient.inductionOn₂ f g (fun _ _ => rfl)

@[simp] theorem congruenceFunctor_map {X Y : C} (f : X ⟶ Y) :
    (congruenceFunctor C r).map ((ofCongruence C r).quotientMap f) =
      (CategoryTheory.Quotient.functor r).map f := rfl

instance : (congruenceFunctor C r).Faithful where
  map_injective {X Y} {f g} h := by
    revert h
    refine Quotient.inductionOn₂ f g (fun f g h => ?_)
    exact Quotient.sound ((CategoryTheory.Quotient.functor_map_eq_iff r f g).1 h)

instance : (congruenceFunctor C r).Full where
  map_surjective f := by
    refine Quot.inductionOn f (fun f => ?_)
    exact ⟨(ofCongruence C r).quotientMap f, rfl⟩

instance : (congruenceFunctor C r).EssSurj where
  mem_essImage X := ⟨⟨X.as⟩, ⟨Iso.refl X⟩⟩

instance : (congruenceFunctor C r).IsEquivalence := {}

/-- Both congruence quotient presentations retain exactly the same morphisms. -/
noncomputable def congruenceEquivalence :
    (ofCongruence C r).QuotientCat ≌ CategoryTheory.Quotient r :=
  (congruenceFunctor C r).asEquivalence

end ViCAR.CategoryData
