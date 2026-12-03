/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ViCAR.Classes.Functor
public import ViCAR.Classes.Functor.Quotient
public import ViCAR.Classes.Category.Rewrite
public import Mathlib.CategoryTheory.Functor.Currying

/-!
# Uncurrying a raw functor

A functor into the raw functor category determines a raw bifunctor. Only the
final target needs category laws: neither indexing data is assumed lawful.
When both indices are lawful, descent agrees with native Mathlib uncurrying.
-/

@[expose] public section

namespace ViCAR.RawBifunctor

open CategoryTheory

universe u v u₁ v₁ u₂ v₂

variable {Obj : Type u} {Obj₁ : Type u₁} {Obj₂ : Type u₂}
  {D : CategoryData.{u, v} Obj} {E : CategoryData.{u₁, v₁} Obj₁}
  {T : CategoryData.{u₂, v₂} Obj₂} [CategoryLaws T]

/-- Uncurry a raw functor without imposing category laws on either index. -/
def ofCurried (F : RawFunctor D (rawFunctorCategory E T)) : RawBifunctor D E T where
  obj A A' := (F.obj A).obj A'
  map {A B} {_ B'} f g := T.comp ((F.obj A).map g) ((F.map f).app B')
  map_rel {A B} {A' B'} {f g} {f' g'} hf hg :=
    CategoryLaws.comp_congr ((F.obj A).map_rel hg) (F.map_rel hf B')
  map_id A A' :=
    T.rel_trans (CategoryLaws.comp_congr ((F.obj A).map_id A') (F.map_id A A'))
      (CategoryLaws.id_comp _)
  map_comp {A B C} {A' B' C'} f g f' g' := by
    have mapped : T.Rel ((F.map (D.comp f g)).app C')
        (T.comp ((F.map f).app C') ((F.map g).app C')) := F.map_comp f g C'
    apply T.rel_trans
      (CategoryLaws.comp_congr ((F.obj A).map_comp f' g') mapped)
    apply (T.quotientMap_eq_iff _ _).1
    simp only [CategoryData.quotientMap_comp]
    have naturality := (T.quotientMap_eq_iff _ _).2 ((F.map f).naturality g')
    simp only [CategoryData.quotientMap_comp] at naturality
    rw [Category.assoc, ← Category.assoc (T.quotientMap ((F.obj A).map g')),
      naturality]
    simp only [Category.assoc]

/-- The two orders of applying the curried arrow agree by naturality. -/
theorem ofCurried_map_other_order (F : RawFunctor D (rawFunctorCategory E T))
    {A B : Obj} {A' B' : Obj₁} (f : D.Hom A B) (g : E.Hom A' B') :
    T.Rel ((ofCurried F).map f g)
      (T.comp ((F.map f).app A') ((F.obj B).map g)) :=
  (F.map f).naturality g

variable [CategoryLaws D] [CategoryLaws E]

/-- Lawful descent of raw uncurrying is native Mathlib uncurrying. -/
theorem ofCurried_toQuotient (F : RawFunctor D (rawFunctorCategory E T)) :
    (ofCurried F).toQuotient =
      Functor.uncurry.obj (F.toQuotient ⋙ rawFunctorCategoryComparison E T) := by
  refine Functor.ext (fun _ => rfl) ?_
  rintro ⟨A, A'⟩ ⟨B, B'⟩ ⟨f, g⟩
  refine Quotient.inductionOn₂ f g (fun f g => ?_)
  change T.quotientMap ((ofCurried F).map f g) =
    𝟙 _ ≫ (T.quotientMap ((F.map f).app A'.obj) ≫
      T.quotientMap ((F.obj B.obj).map g)) ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]
  change T.quotientMap ((ofCurried F).map f g) =
    T.quotientMap (T.comp ((F.map f).app A'.obj) ((F.obj B.obj).map g))
  exact (T.quotientMap_eq_iff _ _).2 (ofCurried_map_other_order F f g)

end ViCAR.RawBifunctor
