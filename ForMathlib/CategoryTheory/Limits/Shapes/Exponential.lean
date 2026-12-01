/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryProducts
public import Mathlib.CategoryTheory.Yoneda

/-! # An exponential for one pair of objects

An `ExponentialWitness A B E` chooses products `X × A` and represents the
presheaf of maps from these products to `B`. It does not require a terminal
object, a monoidal structure or exponentials for other pairs. Its universal
property connects to Mathlib's `Functor.RepresentableBy`.
-/

@[expose] public section

namespace CategoryTheory.Limits

universe u v
variable {C : Type u} [Category.{v} C]

/-- A chosen exponential for a single input/output pair, in parameter-first order. -/
structure ExponentialWitness (A B E : C) where
  /-- The selected product of each parameter object with `A`. -/
  product (X : C) : BinaryFan X A
  /-- The product cones satisfy their universal property. -/
  productIsLimit (X : C) : IsLimit (product X)
  /-- Evaluate the function represented by `E` on an argument in `A`. -/
  evaluation : (product E).pt ⟶ B
  /-- Transpose a map from a parameter/argument product. -/
  transpose {X : C} (f : (product X).pt ⟶ B) : X ⟶ E
  /-- Evaluating a transposed map recovers the original map. -/
  beta {X : C} (f : (product X).pt ⟶ B) :
    BinaryFan.IsLimit.lift (productIsLimit E)
      ((product X).fst ≫ transpose f) (product X).snd ≫ evaluation = f
  /-- Evaluation uniquely determines the transpose. -/
  transpose_unique {X : C} (f : (product X).pt ⟶ B) (g : X ⟶ E)
    (h : BinaryFan.IsLimit.lift (productIsLimit E)
      ((product X).fst ≫ g) (product X).snd ≫ evaluation = f) : g = transpose f

namespace ExponentialWitness

variable {A B E : C} (W : ExponentialWitness A B E)

/-- Uncurrying through the chosen product and evaluation map. -/
def uncurry {X : C} (g : X ⟶ E) : (W.product X).pt ⟶ B :=
  BinaryFan.IsLimit.lift (W.productIsLimit E)
    ((W.product X).fst ≫ g) (W.product X).snd ≫ W.evaluation

/-- Transposition is a bijection for this pair. -/
def homEquiv {X : C} : ((W.product X).pt ⟶ B) ≃ (X ⟶ E) where
  toFun := W.transpose
  invFun := W.uncurry
  left_inv := W.beta
  right_inv g := (W.transpose_unique (W.uncurry g) g rfl).symm

@[simp] theorem uncurry_transpose {X : C} (f : (W.product X).pt ⟶ B) :
    W.uncurry (W.transpose f) = f := W.beta f

@[simp] theorem transpose_uncurry {X : C} (g : X ⟶ E) :
    W.transpose (W.uncurry g) = g := W.homEquiv.apply_symm_apply g

/-- The map on products induced by a map of parameter objects. -/
def productMap {X Y : C} (f : X ⟶ Y) : (W.product X).pt ⟶ (W.product Y).pt :=
  BinaryFan.IsLimit.lift (W.productIsLimit Y)
    ((W.product X).fst ≫ f) (W.product X).snd

@[reassoc (attr := simp)] theorem productMap_fst {X Y : C} (f : X ⟶ Y) :
    W.productMap f ≫ (W.product Y).fst = (W.product X).fst ≫ f :=
  BinaryFan.IsLimit.lift_fst _ _ _

@[reassoc (attr := simp)] theorem productMap_snd {X Y : C} (f : X ⟶ Y) :
    W.productMap f ≫ (W.product Y).snd = (W.product X).snd :=
  BinaryFan.IsLimit.lift_snd _ _ _

@[simp] theorem productMap_id (X : C) : W.productMap (𝟙 X) = 𝟙 (W.product X).pt := by
  apply BinaryFan.IsLimit.hom_ext (W.productIsLimit X) <;> simp

@[simp] theorem productMap_comp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    W.productMap (f ≫ g) = W.productMap f ≫ W.productMap g := by
  apply BinaryFan.IsLimit.hom_ext (W.productIsLimit Z) <;> simp [Category.assoc]

/-- The presheaf represented by this exponential. -/
def evaluationPresheaf : Cᵒᵖ ⥤ Type v where
  obj X := (W.product X.unop).pt ⟶ B
  map f := ↾fun h => W.productMap f.unop ≫ h
  map_id X := by ext h; simp
  map_comp f g := by ext h; simp [Category.assoc]

/-- Uncurrying is natural in the parameter object. -/
theorem uncurry_naturality {X Y : C} (f : X ⟶ Y) (g : Y ⟶ E) :
    W.productMap f ≫ W.uncurry g = W.uncurry (f ≫ g) := by
  dsimp only [uncurry]
  rw [← Category.assoc]
  congr 1
  apply BinaryFan.IsLimit.hom_ext (W.productIsLimit E) <;>
    simp [Category.assoc]

/-- The pair-specific specification supplies an ordinary Mathlib representation. -/
def toRepresentableBy : W.evaluationPresheaf.RepresentableBy E where
  homEquiv := W.homEquiv.symm
  homEquiv_comp f g := (W.uncurry_naturality f g).symm

/-- Currying is natural by the representable-functor API. -/
theorem transpose_naturality {X Y : C} (f : X ⟶ Y) (g : (W.product Y).pt ⟶ B) :
    W.transpose (W.productMap f ≫ g) = f ≫ W.transpose g :=
  (W.toRepresentableBy.comp_homEquiv_symm g f).symm

end ExponentialWitness
end CategoryTheory.Limits
