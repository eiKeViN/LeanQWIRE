/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.CategoryTheory.Monoidal.Types.Basic
public import Mathlib.CategoryTheory.Monoidal.Closed.Types
public import Mathlib.CategoryTheory.Limits.Types.Limits
public import Mathlib.CategoryTheory.Limits.Types.Colimits
public import Mathlib.CategoryTheory.Limits.Types.Coproducts
public import Mathlib.Logic.Equiv.Sum

/-! # Functions with product and sum tensors

The product model reuses Mathlib's category of types and its Cartesian monoidal
structure. `SumTypes` is a separate object wrapper so both tensor structures can
be used in one environment without selecting a structure by instance priority.
-/
@[expose] public section

universe u
open CategoryTheory MonoidalCategory

namespace ViCAR

/-- Types and functions with the standard product tensor. -/
abbrev ProductTypes := Type u

/-- Types with disjoint sum as tensor. -/
structure SumTypes where
  /-- The underlying type. -/
  carrier : Type u

namespace SumTypes

instance : Category.{u} SumTypes.{u} where
  Hom X Y := X.carrier → Y.carrier
  id _ := id
  comp f g := g ∘ f

@[ext] theorem hom_ext {X Y : SumTypes.{u}} {f g : X ⟶ Y}
    (h : ∀ x, f x = g x) : f = g := funext h

/-- Turn a type equivalence into an isomorphism of sum-tensor objects. -/
def isoOfEquiv {X Y : SumTypes.{u}} (e : X.carrier ≃ Y.carrier) : X ≅ Y where
  hom := e
  inv := e.symm
  hom_inv_id := funext e.symm_apply_apply
  inv_hom_id := funext e.apply_symm_apply

/-- Apply two functions on the corresponding summands. -/
def tensor {X X' Y Y' : SumTypes.{u}} (f : X ⟶ X') (g : Y ⟶ Y') :
    (⟨X.carrier ⊕ Y.carrier⟩ : SumTypes) ⟶ ⟨X'.carrier ⊕ Y'.carrier⟩ := Sum.map f g

instance : MonoidalCategory SumTypes.{u} :=
  letI : MonoidalCategoryStruct SumTypes.{u} := {
    tensorObj X Y := ⟨X.carrier ⊕ Y.carrier⟩
    tensorHom := tensor
    whiskerLeft _ _ _ f := tensor id f
    whiskerRight {_ _} f _ := tensor f id
    tensorUnit := ⟨PEmpty⟩
    associator X Y Z := isoOfEquiv (Equiv.sumAssoc X.carrier Y.carrier Z.carrier)
    leftUnitor X := isoOfEquiv (Equiv.emptySum PEmpty X.carrier)
    rightUnitor X := isoOfEquiv (Equiv.sumEmpty X.carrier PEmpty)
  }
  .ofTensorHom
    (id_tensorHom_id := by intros; funext x; cases x <;> rfl)
    (id_tensorHom := by intros; rfl)
    (tensorHom_id := by intros; rfl)
    (tensorHom_comp_tensorHom := by intros; funext x; cases x <;> rfl)
    (associator_naturality := by
      intros; funext x; rcases x with (x | x) | x <;> rfl)
    (leftUnitor_naturality := by
      intros; funext x; rcases x with x | x; exact PEmpty.elim x; rfl)
    (rightUnitor_naturality := by
      intros; funext x; rcases x with x | x; rfl; exact PEmpty.elim x)
    (pentagon := by
      intros; funext x; rcases x with ((x | x) | x) | x <;> rfl)
    (triangle := by
      intros; funext x; rcases x with (x | x) | x; rfl; exact PEmpty.elim x; rfl)

instance : SymmetricCategory SumTypes.{u} where
  braiding X Y := isoOfEquiv (Equiv.sumComm X.carrier Y.carrier)
  braiding_naturality_left := by intros; funext x; cases x <;> rfl
  braiding_naturality_right := by intros; funext x; cases x <;> rfl
  hexagon_forward := by intros; funext x; rcases x with (x | x) | x <;> rfl
  hexagon_reverse := by intros; funext x; rcases x with x | (x | x) <;> rfl
  symmetry := by intros; funext x; cases x <;> rfl

@[simp] theorem tensor_apply_inl {X X' Y Y' : SumTypes.{u}}
    (f : X ⟶ X') (g : Y ⟶ Y') (x : X.carrier) :
    (f ⊗ₘ g) (Sum.inl x) = Sum.inl (f x) := rfl

@[simp] theorem tensor_apply_inr {X X' Y Y' : SumTypes.{u}}
    (f : X ⟶ X') (g : Y ⟶ Y') (y : Y.carrier) :
    (f ⊗ₘ g) (Sum.inr y) = Sum.inr (g y) := rfl

@[simp] theorem braiding_apply {X Y : SumTypes.{u}} (x : X.carrier ⊕ Y.carrier) :
    (β_ X Y).hom x = x.swap := rfl

end SumTypes

/-- The source's pointwise function relation is precisely Lean function equality. -/
theorem function_eq_iff {X Y : Type u} (f g : X → Y) :
    f = g ↔ ∀ x, f x = g x := ⟨fun h _ => congrFun h _, funext⟩

namespace TypesModel

/-- Source left distributivity, using Mathlib's concrete type equivalence. -/
def leftDistrib (A B C : Type u) : A × (B ⊕ C) ≅ (A × B) ⊕ (A × C) :=
  (Equiv.prodSumDistrib A B C).toIso

/-- Source right distributivity, using Mathlib's concrete type equivalence. -/
def rightDistrib (A B C : Type u) : (A ⊕ B) × C ≅ (A × C) ⊕ (B × C) :=
  (Equiv.sumProdDistrib A B C).toIso

/-- The empty type absorbs products on the left. -/
def leftAbsorption (A : Type u) : PEmpty × A ≅ PEmpty := (Equiv.pemptyProd A).toIso

/-- The empty type absorbs products on the right. -/
def rightAbsorption (A : Type u) : A × PEmpty ≅ PEmpty := (Equiv.prodPEmpty A).toIso

/-- Left distributivity is natural in each function operand. -/
theorem leftDistrib_natural {A A' B B' C C' : Type u}
    (f : A → A') (g : B → B') (h : C → C') :
    (Equiv.prodSumDistrib A' B' C') ∘ Prod.map f (Sum.map g h) =
      Sum.map (Prod.map f g) (Prod.map f h) ∘ (Equiv.prodSumDistrib A B C) := by
  funext x
  rcases x with ⟨a, b | c⟩ <;> rfl

/-- Right distributivity is natural in each function operand. -/
theorem rightDistrib_natural {A A' B B' C C' : Type u}
    (f : A → A') (g : B → B') (h : C → C') :
    (Equiv.sumProdDistrib A' B' C') ∘ Prod.map (Sum.map f g) h =
      Sum.map (Prod.map f h) (Prod.map g h) ∘ (Equiv.sumProdDistrib A B C) := by
  funext x
  rcases x with ⟨a | b, c⟩ <;> rfl

end TypesModel

end ViCAR
