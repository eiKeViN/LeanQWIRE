/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ForMathlib.CategoryTheory.Category.RelCat.Products
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic

/-!
# Two symmetric monoidal structures on the category of relations

Cartesian products of carriers, with conjunction of relations, supply one tensor.
Disjoint sums supply a second tensor, induced by categorical products in `RelCat`.
Both structures are explicit values so applications select one locally.

## Main definitions

- `productMonoidal` and `productSymmetric` use Cartesian products of carriers.
- `sumCartesian`, `sumMonoidal` and `sumSymmetric` use disjoint-sum categorical products.
- `product_tensorHom`, `sum_tensorHom` and the braiding lemmas describe the selected operations.
-/

@[expose] public section

-- `RelCat` is a type synonym for `Type`; unfold it when checking carrier types.
-- Value-level transparency exceptions are confined to the structural declarations below.
set_option backward.isDefEq.respectTransparency.types false

universe u

namespace CategoryTheory.RelCat

open CategoryTheory MonoidalCategory

/-- The graph isomorphism induced by an equivalence of carriers. -/
def isoOfEquiv {X Y : RelCat.{u}} (e : X ≃ Y) : X ≅ Y :=
  graphFunctor.mapIso e.toIso

@[simp] theorem isoOfEquiv_hom_rel {X Y : RelCat.{u}} (e : X ≃ Y) (x : X) (y : Y) :
    (x, y) ∈ (isoOfEquiv e).hom.rel ↔ e x = y := .rfl

@[simp] theorem isoOfEquiv_inv_rel {X Y : RelCat.{u}} (e : X ≃ Y) (y : Y) (x : X) :
    (y, x) ∈ (isoOfEquiv e).inv.rel ↔ e.symm y = x := .rfl

/-- A graph before an arbitrary relation evaluates the function, eliminating its witness. -/
@[simp] theorem graph_comp_rel {X Y Z : RelCat.{u}} (f : X → Y) (r : Y ⟶ Z)
    (x : X) (z : Z) :
    (x, z) ∈ (graphFunctor.map (↾f) ≫ r).rel ↔ (f x, z) ∈ r.rel := by
  change (∃ y, f x = y ∧ (y, z) ∈ r.rel) ↔ _
  simp

/-- The product carrier, kept in `RelCat` for ordinary categorical notation. -/
def productObj (X Y : RelCat.{u}) : RelCat.{u} := X × Y

/-- Tensor two relations by pairing their inputs and outputs. -/
def productHom {X X' Y Y' : RelCat.{u}} (f : X ⟶ X') (g : Y ⟶ Y') :
    productObj X Y ⟶ productObj X' Y' :=
  Hom.ofRel {p | (p.1.1, p.2.1) ∈ f.rel ∧ (p.1.2, p.2.2) ∈ g.rel}

@[simp] theorem productHom_rel {X X' Y Y' : RelCat.{u}} (f : X ⟶ X') (g : Y ⟶ Y')
    (x : X × Y) (y : X' × Y') :
    (x, y) ∈ (productHom f g).rel ↔ (x.1, y.1) ∈ f.rel ∧ (x.2, y.2) ∈ g.rel := .rfl

/-- Tensor two relations within matching summands; cross-summand pairs are absent. -/
def sumHom {X X' Y Y' : RelCat.{u}} (f : X ⟶ X') (g : Y ⟶ Y') :
    sumObj X Y ⟶ sumObj X' Y' :=
  Hom.ofRel {p | match p.1, p.2 with
    | .inl x, .inl y => (x, y) ∈ f.rel
    | .inr x, .inr y => (x, y) ∈ g.rel
    | _, _ => False}

@[simp] theorem sumHom_rel_inl_inl {X X' Y Y' : RelCat.{u}}
    (f : X ⟶ X') (g : Y ⟶ Y') (x : X) (y : X') :
    (Sum.inl x, Sum.inl y) ∈ (sumHom f g).rel ↔ (x, y) ∈ f.rel := .rfl

@[simp] theorem sumHom_rel_inr_inr {X X' Y Y' : RelCat.{u}}
    (f : X ⟶ X') (g : Y ⟶ Y') (x : Y) (y : Y') :
    (Sum.inr x, Sum.inr y) ∈ (sumHom f g).rel ↔ (x, y) ∈ g.rel := .rfl

@[simp] theorem sumHom_rel_inl_inr {X X' Y Y' : RelCat.{u}}
    (f : X ⟶ X') (g : Y ⟶ Y') (x : X) (y : Y') :
    ¬ (Sum.inl x, Sum.inr y) ∈ (sumHom f g).rel := id

@[simp] theorem sumHom_rel_inr_inl {X X' Y Y' : RelCat.{u}}
    (f : X ⟶ X') (g : Y ⟶ Y') (x : Y) (y : X') :
    ¬ (Sum.inr x, Sum.inl y) ∈ (sumHom f g).rel := id

/-- Graphs preserve the conjunction tensor on relations. -/
theorem productHom_graph {X X' Y Y' : Type u} (f : X → X') (g : Y → Y') :
    productHom (graphFunctor.map (↾f)) (graphFunctor.map (↾g)) =
      graphFunctor.map (↾(Prod.map f g)) := by
  apply Hom.ext
  ext ⟨x, y⟩
  change (f x.1 = y.1 ∧ g x.2 = y.2) ↔ (f x.1, g x.2) = y
  constructor
  · rintro ⟨h₁, h₂⟩
    exact Prod.ext h₁ h₂
  · intro h
    cases h
    exact ⟨rfl, rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- Graphs preserve the summand-preserving tensor on relations. -/
theorem sumHom_graph {X X' Y Y' : Type u} (f : X → X') (g : Y → Y') :
    sumHom (graphFunctor.map (↾f)) (graphFunctor.map (↾g)) =
      graphFunctor.map (↾(Sum.map f g)) := by
  apply Hom.ext
  ext ⟨x, y⟩
  change (match x, y with
    | .inl x, .inl y => f x = y
    | .inr x, .inr y => g x = y
    | _, _ => False) ↔ Sum.map f g x = y
  cases x <;> cases y <;> simp

set_option backward.isDefEq.respectTransparency false in
/-- The conjunction tensor with unit the singleton carrier. -/
@[instance_reducible] def productMonoidal : MonoidalCategory RelCat.{u} :=
  letI : MonoidalCategoryStruct RelCat.{u} := {
    tensorObj := productObj
    tensorHom := productHom
    whiskerLeft _ _ _ f := productHom (𝟙 _) f
    whiskerRight {_ _} f _ := productHom f (𝟙 _)
    tensorUnit := PUnit
    associator X Y Z := isoOfEquiv (Equiv.prodAssoc X Y Z)
    leftUnitor X := isoOfEquiv (Equiv.punitProd X)
    rightUnitor X := isoOfEquiv (Equiv.prodPUnit X)
  }
  .ofTensorHom
    (id_tensorHom_id := by
      intro X Y
      apply Hom.ext
      ext ⟨x, y⟩
      change (x.1 = y.1 ∧ x.2 = y.2) ↔ x = y
      exact Prod.ext_iff.symm)
    (id_tensorHom := by intros; rfl)
    (tensorHom_id := by intros; rfl)
    (tensorHom_comp_tensorHom := by
      intro X Y Z X' Y' Z' f f' g g'
      apply Hom.ext
      ext ⟨x, y⟩
      change (∃ z : Y × Y',
        ((x.1, z.1) ∈ f.rel ∧ (x.2, z.2) ∈ f'.rel) ∧ ((z.1, y.1) ∈ g.rel ∧ (z.2, y.2) ∈ g'.rel)) ↔
        (∃ z, (x.1, z) ∈ f.rel ∧ (z, y.1) ∈ g.rel) ∧ (∃ z, (x.2, z) ∈ f'.rel ∧ (z, y.2) ∈ g'.rel)
      simp only [Prod.exists]
      aesop)
    (associator_naturality := by
      intro X Y Z X' Y' Z' f g h
      apply Hom.ext
      ext ⟨x, y⟩
      change (∃ z : (X' × Y') × Z',
        (((x.1.1, z.1.1) ∈ f.rel ∧ (x.1.2, z.1.2) ∈ g.rel) ∧ (x.2, z.2) ∈ h.rel) ∧
          (z.1.1, z.1.2, z.2) = y) ↔
        (∃ z : X × (Y × Z),
          (x.1.1, x.1.2, x.2) = z ∧
            ((z.1, y.1) ∈ f.rel ∧ ((z.2.1, y.2.1) ∈ g.rel ∧ (z.2.2, y.2.2) ∈ h.rel)))
      simp only [Prod.exists, Prod.mk.injEq]
      aesop)
    (leftUnitor_naturality := by
      intro X Y f
      apply Hom.ext
      ext ⟨x, y⟩
      change (∃ z : PUnit × Y, (x.1 = z.1 ∧ (x.2, z.2) ∈ f.rel) ∧ z.2 = y) ↔
        (∃ z : X, x.2 = z ∧ (z, y) ∈ f.rel)
      simp)
    (rightUnitor_naturality := by
      intro X Y f
      apply Hom.ext
      ext ⟨x, y⟩
      change (∃ z : Y × PUnit, ((x.1, z.1) ∈ f.rel ∧ x.2 = z.2) ∧ z.1 = y) ↔
        (∃ z : X, x.1 = z ∧ (z, y) ∈ f.rel)
      simp)
    (pentagon := by
      intro W X Y Z
      apply Hom.ext
      ext ⟨x, y⟩
      change (∃ a : ((W × (X × Y)) × Z),
        ((x.1.1.1, x.1.1.2, x.1.2) = a.1 ∧ x.2 = a.2) ∧
        ∃ b : W × ((X × Y) × Z),
          (a.1.1, a.1.2, a.2) = b ∧
          (b.1 = y.1 ∧ (b.2.1.1, b.2.1.2, b.2.2) = y.2)) ↔
        (∃ a : (W × X) × (Y × Z),
          (x.1.1, x.1.2, x.2) = a ∧ (a.1.1, a.1.2, a.2) = y)
      simp only [Prod.exists, Prod.mk.injEq]
      aesop)
    (triangle := by
      intro X Y
      apply Hom.ext
      ext ⟨x, y⟩
      change (∃ z : X × (PUnit × Y),
        (x.1.1, x.1.2, x.2) = z ∧ (z.1 = y.1 ∧ z.2.2 = y.2)) ↔
        (x.1.1 = y.1 ∧ x.2 = y.2)
      simp)

section Product

attribute [local instance] productMonoidal

set_option backward.isDefEq.respectTransparency false in
/-- Symmetry for the conjunction tensor. -/
@[instance_reducible] def productSymmetric : SymmetricCategory RelCat.{u} where
  braiding X Y := isoOfEquiv (Equiv.prodComm X Y)
  braiding_naturality_left := by
    intro X Y f Z
    apply Hom.ext
    ext ⟨x, y⟩
    change (∃ a : Y × Z,
      ((x.1, a.1) ∈ f.rel ∧ x.2 = a.2) ∧ (a.2, a.1) = y) ↔
      (∃ a : Z × X,
        (x.2, x.1) = a ∧ (a.1 = y.1 ∧ (a.2, y.2) ∈ f.rel))
    simp only [Prod.exists, Prod.mk.injEq]
    aesop
  braiding_naturality_right := by
    intro X Y Z f
    apply Hom.ext
    ext ⟨x, y⟩
    change (∃ a : X × Z,
      (x.1 = a.1 ∧ (x.2, a.2) ∈ f.rel) ∧ (a.2, a.1) = y) ↔
      (∃ a : Y × X,
        (x.2, x.1) = a ∧ ((a.1, y.1) ∈ f.rel ∧ a.2 = y.2))
    simp only [Prod.exists, Prod.mk.injEq]
    aesop
  hexagon_forward := by
    intro X Y Z
    apply Hom.ext
    ext ⟨x, y⟩
    change (∃ a : X × (Y × Z),
      (x.1.1, x.1.2, x.2) = a ∧ ∃ b : (Y × Z) × X,
        (a.2, a.1) = b ∧ (b.1.1, b.1.2, b.2) = y) ↔
      (∃ a : (Y × X) × Z,
        ((x.1.2, x.1.1) = a.1 ∧ x.2 = a.2) ∧
        ∃ b : Y × (X × Z),
          (a.1.1, a.1.2, a.2) = b ∧ (b.1 = y.1 ∧ (b.2.2, b.2.1) = y.2))
    simp only [Prod.exists, Prod.mk.injEq]
    aesop
  hexagon_reverse := by
    intro X Y Z
    apply Hom.ext
    ext ⟨x, y⟩
    change (∃ a : (X × Y) × Z,
      ((x.1, x.2.1), x.2.2) = a ∧ ∃ b : Z × (X × Y),
        (a.2, a.1) = b ∧ ((b.1, b.2.1), b.2.2) = y) ↔
      (∃ a : X × (Z × Y),
        (x.1 = a.1 ∧ (x.2.2, x.2.1) = a.2) ∧
        ∃ b : (X × Z) × Y,
          ((a.1, a.2.1), a.2.2) = b ∧ ((b.1.2, b.1.1) = y.1 ∧ b.2 = y.2))
    simp only [Prod.exists, Prod.mk.injEq]
    aesop
  symmetry := by
    intro X Y
    change graphFunctor.map (↾(Equiv.prodComm X Y)) ≫
      graphFunctor.map (↾(Equiv.prodComm Y X)) = graphFunctor.map (𝟙 (X × Y))
    rw [← Functor.map_comp]
    congr 1

attribute [local instance] productSymmetric

@[simp] theorem product_tensorObj (X Y : RelCat.{u}) : X ⊗ Y = productObj X Y := rfl

@[simp] theorem product_tensorHom {X X' Y Y' : RelCat.{u}}
    (f : X ⟶ X') (g : Y ⟶ Y') : f ⊗ₘ g = productHom f g := rfl

/-- Product symmetry is the graph of swapping the two components. -/
theorem product_braiding (X Y : RelCat.{u}) :
    (β_ X Y).hom = (isoOfEquiv (Equiv.prodComm X Y)).hom := rfl

end Product

/-- The disjoint-sum tensor is Cartesian for relational, rather than functional, morphisms. -/
@[instance_reducible] def sumCartesian : CartesianMonoidalCategory RelCat.{u} :=
  CartesianMonoidalCategory.ofChosenFiniteProducts
    ⟨Limits.asEmptyCone (PEmpty : RelCat), emptyIsTerminal⟩
    (fun X Y => ⟨sumProductFan X Y, sumProductIsLimit X Y⟩)

/-- The monoidal structure induced by disjoint-sum categorical products. -/
@[instance_reducible] def sumMonoidal : MonoidalCategory RelCat.{u} :=
  sumCartesian.toMonoidalCategory

section Sum

attribute [local instance] sumMonoidal

/-- The symmetry induced by disjoint-sum categorical products. -/
@[instance_reducible] def sumSymmetric : SymmetricCategory RelCat.{u} := by
  letI := sumCartesian.{u}
  letI := BraidedCategory.ofCartesianMonoidalCategory (C := RelCat.{u})
  exact CartesianMonoidalCategory.toSymmetricCategory

attribute [local instance] sumSymmetric

@[simp] theorem sum_tensorObj (X Y : RelCat.{u}) : X ⊗ Y = sumObj X Y := rfl

set_option backward.isDefEq.respectTransparency false in
/-- The derived categorical tensor preserves the summand and applies the corresponding relation. -/
theorem sum_tensorHom {X X' Y Y' : RelCat.{u}} (f : X ⟶ X') (g : Y ⟶ Y') :
    f ⊗ₘ g = sumHom f g := by
  change sumPair (sumFst X Y ≫ f) (sumSnd X Y ≫ g) = sumHom f g
  apply Hom.ext
  ext ⟨x, y⟩
  cases y with
  | inl a =>
    change (∃ z : X, x = .inl z ∧ (z, a) ∈ f.rel) ↔ _
    cases x <;> simp [sumHom, sumObj]
  | inr b =>
    change (∃ z : Y, x = .inr z ∧ (z, b) ∈ g.rel) ↔ _
    cases x <;> simp [sumHom, sumObj]

set_option backward.isDefEq.respectTransparency false in
/-- Sum symmetry is the graph of swapping the two summands. -/
theorem sum_braiding (X Y : RelCat.{u}) :
    (β_ X Y).hom = (isoOfEquiv (Equiv.sumComm X Y)).hom := by
  change sumPair (sumSnd X Y) (sumFst X Y) = _
  apply Hom.ext
  ext ⟨x, y⟩
  cases y <;> cases x <;>
    simp [sumObj, sumPair, sumSnd, sumFst, isoOfEquiv, graphFunctor, Equiv.toIso,
      Equiv.sumComm, eq_comm]

end Sum

end CategoryTheory.RelCat
