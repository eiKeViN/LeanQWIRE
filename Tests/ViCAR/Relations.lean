/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ViCAR.Models.Relations

/-!
# Relations: product tensor and native semantic bridge

Nondeterministic relations exercise existential composition. Structural laws
are checked on arbitrary objects, with concrete evaluations checking orientation.
-/

@[expose] public section

open CategoryTheory MonoidalCategory
namespace ViCAR.Tests.Relations
open ViCAR.Relations

abbrev N : ViCAR.Relations .product := ⟨ℕ⟩
abbrev B : ViCAR.Relations .product := ⟨Bool⟩
abbrev step : N ⟶ N := ofRel fun x y => y = x ∨ y = x + 1
abbrev double : N ⟶ N := ofRel fun x y => y = 2 * x

example : holds (step ≫ double) 3 8 := by
  change ∃ n, (n = 3 ∨ n = 4) ∧ 8 = 2 * n
  exact ⟨4, Or.inr rfl, rfl⟩

example : ¬ holds (double ≫ step) 3 8 := by
  change ¬ ∃ n, n = 6 ∧ (8 = n ∨ 8 = n + 1)
  simp

example : holds (step ⊗ₘ double) (3, 5) (4, 10) := by
  change (4 = 3 ∨ 4 = 4) ∧ 10 = 10
  exact ⟨Or.inr rfl, rfl⟩

example : holds (β_ N B).hom (3, false) (false, 3) := rfl

example (X Y : ViCAR.Relations .product) :
    (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y) := SymmetricCategory.symmetry X Y

example (W X Y Z : ViCAR.Relations .product) :
    (α_ W X Y).hom ▷ Z ≫ (α_ W (X ⊗ Y) Z).hom ≫ W ◁ (α_ X Y Z).hom =
      (α_ (W ⊗ X) Y Z).hom ≫ (α_ W X (Y ⊗ Z)).hom := MonoidalCategory.pentagon W X Y Z

example (X Y : ViCAR.Relations .product) (f g : X ⟶ Y)
    (h : ∀ x y, holds f x y ↔ holds g x y) : f = g := (eq_iff f g).mpr h

example (X Y : ViCAR.Relations .product) (f g : X ⟶ Y)
    (h : (toRelCat (t := .product)).map f = (toRelCat (t := .product)).map g) : f = g :=
  (toRelCat (t := .product)).map_injective h

example (X Y : ViCAR.Relations .product) :
    Function.Surjective ((toRelCat (t := .product)).map (X := X) (Y := Y)) :=
  toRelCat_map_surjective X Y

example : (retag (t := .product) .sum).map step = step := rfl

/-- The native bridge recovers every morphism, without choosing representatives. -/
example (t : RelationTensor) : (toRelCat (t := t)).Full := inferInstance

example (X Y : ViCAR.Relations .product) (f : X ⟶ Y) :
    (fromRelCat .product).map ((toRelCat (t := .product)).map f) = f := rfl

section NativeProduct

local instance : MonoidalCategory RelCat := RelCat.productMonoidal
local instance : SymmetricCategory RelCat := RelCat.productSymmetric

/-- Native tensor coherence is available through the actual semantic interpretation. -/
example : (toRelCat (t := .product)).Monoidal := inferInstance
example : (toRelCat (t := .product)).Braided := inferInstance

example {X X' Y Y' : ViCAR.Relations .product} (f : X ⟶ X') (g : Y ⟶ Y') :
    (toRelCat (t := .product)).map (f ⊗ₘ g) =
      MonoidalCategory.tensorHom (C := RelCat)
        ((toRelCat (t := .product)).map f) ((toRelCat (t := .product)).map g) :=
  toRelCat_map_product f g

end NativeProduct

end ViCAR.Tests.Relations
