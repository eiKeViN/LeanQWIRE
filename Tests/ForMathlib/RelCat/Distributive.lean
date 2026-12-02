/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ForMathlib.CategoryTheory.Category.RelCat.Distributive

/-!
# Distributing nondeterministic relation branches

These consumers use native coproduct preservation and its canonical distributor,
then check the exact bridge to tagged carrier sums. The sum tensor is separately
excluded from Cartesian distributivity.
-/

@[expose] public section

universe u

namespace Tests.ForMathlib.RelCat.Distributive

open CategoryTheory CategoryTheory.Limits CategoryTheory.RelCat MonoidalCategory
open scoped ZeroObject

section Product

attribute [local instance] productMonoidal productSymmetric productMonoidalDistrib

example : IsMonoidalDistrib RelCat.{u} := inferInstance

/-- Distribute a shared input into two arbitrary relation branches, then eliminate the tag. -/
noncomputable def branchRoute {X Y Z W : RelCat.{u}}
    (f : X ⊗ Y ⟶ W) (g : X ⊗ Z ⟶ W) : X ⊗ (Y ⨿ Z) ⟶ W :=
  (CategoryTheory.leftDistrib X Y Z).inv ≫ coprod.desc f g

example {X Y Z W : RelCat.{u}} (f : X ⊗ Y ⟶ W) (g : X ⊗ Z ⟶ W) :
    (X ◁ coprod.inl) ≫ branchRoute f g = f := by
  rw [branchRoute, ← Category.assoc,
    whiskerLeft_coprod_inl_leftDistrib_inv (C := RelCat) (X := X) (Y := Y) (Z := Z),
    coprod.inl_desc]

example {X Y Z W : RelCat.{u}} (f : X ⊗ Y ⟶ W) (g : X ⊗ Z ⟶ W) :
    (X ◁ coprod.inr) ≫ branchRoute f g = g := by
  rw [branchRoute, ← Category.assoc,
    whiskerLeft_coprod_inr_leftDistrib_inv (C := RelCat) (X := X) (Y := Y) (Z := Z),
    coprod.inr_desc]

/-- The selected native coproducts and the explicit sums give the same distributor. -/
example (X Y Z : RelCat.{u}) :
    (sumCoprodIso (X ⊗ Y) (X ⊗ Z)).hom ≫ (productLeftDistrib X Y Z).inv =
      (CategoryTheory.leftDistrib X Y Z).hom ≫ (X ◁ (sumCoprodIso Y Z).hom) :=
  leftDistrib_comparison X Y Z

example (X Y Z : RelCat.{u}) :
    (sumCoprodIso (X ⊗ Z) (Y ⊗ Z)).hom ≫ (productRightDistrib X Y Z).inv =
      (CategoryTheory.rightDistrib Z X Y).hom ≫ ((sumCoprodIso X Y).hom ▷ Z) :=
  rightDistrib_comparison X Y Z

/-- A finite family in a lower universe uses the preservation interface directly. -/
example (X : RelCat.{u}) : PreservesColimitsOfShape (Discrete (Fin 3)) (tensorLeft X) := by
  have := productTensorLeftPreservesFiniteCoproducts X
  infer_instance

example (X : RelCat.{u}) : PreservesColimitsOfShape (Discrete (Fin 3)) (tensorRight X) := by
  have := productTensorRightPreservesFiniteCoproducts X
  infer_instance

noncomputable example (X : RelCat.{u}) : X ⊗ (0 : RelCat.{u}) ≅ 0 := productTensorZeroIso X
noncomputable example (X : RelCat.{u}) : (0 : RelCat.{u}) ⊗ X ≅ 0 := productZeroTensorIso X

/-- Zero absorption of morphisms does not rely on a preadditive instance. -/
example {X X' Y Y' : RelCat.{u}} (f : Y ⟶ Y') :
    (0 : X ⟶ X') ⊗ₘ f = 0 := productHom_zero_left f

abbrev naturals : RelCat := Nat
abbrev booleans : RelCat := Bool
abbrev singleton : RelCat := PUnit

/-- This branch genuinely has two possible outputs. -/
def leftBranch : productObj naturals booleans ⟶ naturals :=
  Hom.ofRel {p | p.2 = p.1.1 ∨ p.2 = p.1.1 + 1}

def rightBranch : productObj naturals singleton ⟶ naturals :=
  Hom.ofRel {p | p.2 = 2 * p.1.1}

/-- Explicit carriers compute the same tagged interpretation without choosing coproduct elements. -/
def taggedRoute : productObj naturals (sumObj booleans singleton) ⟶ naturals :=
  (productLeftDistrib naturals booleans singleton).hom ≫ sumDesc leftBranch rightBranch

example : ((3, Sum.inl true), 3) ∈ taggedRoute.rel :=
  (graph_comp_rel (Equiv.prodSumDistrib naturals booleans singleton)
    (sumDesc leftBranch rightBranch) (3, .inl true) 3).mpr (Or.inl rfl)

example : ((3, Sum.inl true), 4) ∈ taggedRoute.rel :=
  (graph_comp_rel (Equiv.prodSumDistrib naturals booleans singleton)
    (sumDesc leftBranch rightBranch) (3, .inl true) 4).mpr (Or.inr rfl)

example : ((3, Sum.inr PUnit.unit), 6) ∈ taggedRoute.rel :=
  (graph_comp_rel (Equiv.prodSumDistrib naturals booleans singleton)
    (sumDesc leftBranch rightBranch) (3, .inr PUnit.unit) 6).mpr rfl

end Product

/-- One point cannot become two points through an arbitrary relational isomorphism. -/
example : ¬ Nonempty ((sumObj (PUnit : RelCat.{u}) (sumObj PEmpty PEmpty)) ≅
    sumObj (sumObj PUnit PEmpty) (sumObj PUnit PEmpty)) := not_sum_distrib_iso

section Sum

attribute [local instance] sumCartesian

example : ¬ IsCartesianDistributive RelCat.{u} := not_sumCartesianDistributive

end Sum

end Tests.ForMathlib.RelCat.Distributive
