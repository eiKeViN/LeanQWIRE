/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ViCAR.Models.Types

/-!
# Function-model acceptance regressions

Both tensor choices coexist. The infinite product/coproduct and general-diagram
checks consume Mathlib's actual universal constructions rather than assuming
that an arbitrary finite collection of example values is a limit.
-/

@[expose] public section

open CategoryTheory MonoidalCategory Limits
noncomputable section
namespace ViCAR.Tests.Types

example : SymmetricCategory ProductTypes.{0} := inferInstance
example : SymmetricCategory SumTypes.{0} := inferInstance

example : ((↾Nat.succ : ℕ ⟶ ℕ) ⊗ₘ (↾fun n : ℕ => 2 * n)) (3, 4) = (4, 8) := rfl

example : (β_ (ℕ : ProductTypes) Bool).hom (7, false) = (false, 7) := rfl

example : SumTypes.tensor (X := ⟨ℕ⟩) (X' := ⟨ℕ⟩) (Y := ⟨ℕ⟩) (Y' := ⟨ℕ⟩)
    (fun n => n + 1) (fun n => 2 * n) (Sum.inr 4) = Sum.inr 8 := rfl

example : (β_ (⟨ℕ⟩ : SumTypes) ⟨Bool⟩).hom (Sum.inl 7) = Sum.inr 7 := rfl

example : ((α_ (⟨ℕ⟩ : SumTypes) ⟨Bool⟩ ⟨Unit⟩).hom)
    (Sum.inl (Sum.inr false)) = Sum.inr (Sum.inl false) := rfl

example : (TypesModel.leftDistrib ℕ Bool Unit).hom (2, Sum.inl true) =
    Sum.inl (2, true) := rfl

example : HasLimits (Type) := inferInstance
example : HasColimits (Type) := inferInstance
example : MonoidalClosed (Type) := inferInstance

example (c : Cone (Discrete.functor fun _ : ℕ => ℕ)) (n : c.pt) (i : ℕ) :
    ((CategoryTheory.Limits.Types.productLimitCone (fun _ : ℕ => ℕ)).isLimit.lift c n) i =
      c.π.app ⟨i⟩ n := rfl

example (c : Cocone (Discrete.functor fun _ : ℕ => ℕ)) (i n : ℕ) :
    (CategoryTheory.Limits.Types.coproductColimitCocone (fun _ : ℕ => ℕ)).isColimit.desc c ⟨i, n⟩ =
      c.ι.app ⟨i⟩ n := rfl

example (J : Type) [SmallCategory J] (F : J ⥤ Type) :
    IsLimit (CategoryTheory.Limits.Types.limitCone F) :=
  CategoryTheory.Limits.Types.limitConeIsLimit F

example : ((fun x : Empty => x.elim) : Empty → Empty) = id := funext fun x => x.elim

example (f g : ℕ → ℕ) (h : ∀ n, f n = g n) : f = g := (ViCAR.function_eq_iff f g).mpr h

example (X Y Z W : SumTypes) :
    (α_ X Y Z).hom ▷ W ≫ (α_ X (Y ⊗ Z) W).hom ≫ X ◁ (α_ Y Z W).hom =
      (α_ (X ⊗ Y) Z W).hom ≫ (α_ X Y (Z ⊗ W)).hom := MonoidalCategory.pentagon X Y Z W

end ViCAR.Tests.Types
