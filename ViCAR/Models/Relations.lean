/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.CategoryTheory.Category.RelCat
public import Mathlib.CategoryTheory.Functor.FullyFaithful
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.Logic.Equiv.Sum
public import Mathlib.Logic.Equiv.Prod

/-! # Relations with two independent tensor structures

Relations compose by existentially quantifying the intermediate value. The
product tensor combines two relations conjunctively; the sum tensor preserves
the summand. Separate tagged objects keep the two lawful structures unambiguous.
-/
@[expose] public section

universe u

open CategoryTheory MonoidalCategory
open scoped SetRel

namespace ViCAR

/-- A tag selecting a tensor without changing relation semantics. -/
inductive RelationTensor
  | product
  | sum

/-- Bundled types with relations as morphisms and the specified tensor tag. -/
structure Relations (t : RelationTensor) where
  /-- The underlying type. -/
  carrier : Type u

namespace Relations

section Raw
variable {t : RelationTensor}

/-- A typed relation in the source's curried representation. -/
@[ext] structure Hom (X Y : Type u) where
  /-- The relation predicate. -/
  rel : X → Y → Prop

namespace Hom
/-- Execute the first relation, then the second. -/
def comp {X Y Z : Type u} (f : Hom X Y) (g : Hom Y Z) : Hom X Z :=
  ⟨fun x z => ∃ y, f.rel x y ∧ g.rel y z⟩
/-- Product of two source relation predicates. -/
def product {X X' Y Y' : Type u} (f : Hom X X') (g : Hom Y Y') :
    Hom (X × Y) (X' × Y') := ⟨fun x y => f.rel x.1 y.1 ∧ g.rel x.2 y.2⟩
/-- Sum of two source relation predicates. -/
def sum {X X' Y Y' : Type u} (f : Hom X X') (g : Hom Y Y') :
    Hom (X ⊕ Y) (X' ⊕ Y') := ⟨fun x y => match x, y with
      | .inl x, .inl y => f.rel x y
      | .inr x, .inr y => g.rel x y
      | _, _ => False⟩
/-- The deterministic relation represented by a function. -/
def graph {X Y : Type u} (f : X → Y) : Hom X Y := ⟨fun x y => f x = y⟩
end Hom

instance : Category.{u} (Relations.{u} t) where
  Hom X Y := Hom X.carrier Y.carrier
  id _ := ⟨Eq⟩
  comp f g := Hom.comp f g
  id_comp f := by ext x y; simp [Hom.comp]
  comp_id f := by ext x y; simp [Hom.comp]
  assoc f g h := by ext x y; simp only [Hom.comp]; aesop

/-- A curried source relation as a native Mathlib relation morphism. -/
def ofRel {X Y : Relations.{u} t} (r : X.carrier → Y.carrier → Prop) : X ⟶ Y :=
  ⟨r⟩

/-- Evaluate the relation underlying a morphism. -/
def holds {X Y : Type u} (f : Hom X Y) (x : X) (y : Y) : Prop :=
  f.rel x y

@[simp] theorem holds_ofRel {X Y : Relations.{u} t}
    (r : X.carrier → Y.carrier → Prop) (x y) : holds (ofRel r) x y ↔ r x y := .rfl

@[simp] theorem holds_id {X : Relations.{u} t} (x y) :
    holds (𝟙 X) x y ↔ x = y := .rfl

@[simp] theorem holds_comp {X Y Z : Relations.{u} t}
    (f : X ⟶ Y) (g : Y ⟶ Z) (x z) :
    holds (f ≫ g) x z ↔ ∃ y, holds f x y ∧ holds g y z := .rfl

@[ext] theorem hom_ext {X Y : Relations.{u} t} {f g : X ⟶ Y}
    (h : ∀ x y, holds f x y ↔ holds g x y) : f = g :=
  Hom.ext (funext fun x => funext fun y => propext (h x y))

/-- The source's logical equivalence of relations is native morphism equality. -/
theorem eq_iff {X Y : Relations.{u} t} (f g : X ⟶ Y) :
    f = g ↔ ∀ x y, holds f x y ↔ holds g x y :=
  ⟨fun h _ _ => h ▸ Iff.rfl, hom_ext⟩

/-- An equivalence of carriers induces its graph isomorphism. -/
def isoOfEquiv {X Y : Relations.{u} t} (e : X.carrier ≃ Y.carrier) : X ≅ Y where
  hom := ⟨fun x y => e x = y⟩
  inv := ⟨fun x y => e.symm x = y⟩
  hom_inv_id := by
    ext x y
    change (∃ z, e x = z ∧ e.symm z = y) ↔ x = y
    simp
  inv_hom_id := by
    ext x y
    change (∃ z, e.symm x = z ∧ e z = y) ↔ x = y
    simp


@[simp] theorem holds_isoOfEquiv_hom {X Y : Relations.{u} t}
    (e : X.carrier ≃ Y.carrier) (x y) :
    holds (isoOfEquiv e).hom x y ↔ e x = y := .rfl

@[simp] theorem holds_isoOfEquiv_inv {X Y : Relations.{u} t}
    (e : X.carrier ≃ Y.carrier) (x y) :
    holds (isoOfEquiv e).inv x y ↔ e.symm x = y := .rfl

/-- The faithful native interpretation, preserving all relation pairs exactly. -/
def toRelCat : Relations.{u} t ⥤ RelCat.{u} where
  obj X := X.carrier
  map f := RelCat.Hom.ofRel {p | f.rel p.1 p.2}

instance : (toRelCat (t := t)).Faithful where
  map_injective {X Y} {f g} h := by
    apply Hom.ext
    funext x y
    exact congrArg (fun k : RelCat.Hom X.carrier Y.carrier => (x, y) ∈ k.rel) h

/-- Every native relation has a source-curried representative. -/
theorem toRelCat_map_surjective (X Y : Relations.{u} t) :
    Function.Surjective ((toRelCat (t := t)).map (X := X) (Y := Y)) := by
  intro f
  exact ⟨⟨fun x y => (x, y) ∈ f.rel⟩, rfl⟩


/-- Change only the tensor tag, preserving every relation. -/
def retag (t' : RelationTensor) : Relations.{u} t ⥤ Relations.{u} t' where
  obj X := ⟨X.carrier⟩
  map f := f

/-- The product- and sum-tensor models have the same underlying category. -/
def retagEquivalence (t' : RelationTensor) : Relations.{u} t ≌ Relations.{u} t' where
  functor := retag t'
  inverse := retag t
  unitIso := Iso.refl _
  counitIso := Iso.refl _
  functor_unitIso_comp X := by
    change Hom.comp ⟨Eq⟩ ⟨Eq⟩ = (⟨Eq⟩ : Hom X.carrier X.carrier)
    ext x y
    change (∃ z, x = z ∧ z = y) ↔ x = y
    simp

/-- Distributivity on the shared underlying relation category. -/
def leftDistrib (A B C : Type u) :
    (⟨A × (B ⊕ C)⟩ : Relations t) ≅ ⟨(A × B) ⊕ (A × C)⟩ :=
  isoOfEquiv (Equiv.prodSumDistrib A B C)

/-- The other distributivity map on the shared relation category. -/
def rightDistrib (A B C : Type u) :
    (⟨(A ⊕ B) × C⟩ : Relations t) ≅ ⟨(A × C) ⊕ (B × C)⟩ :=
  isoOfEquiv (Equiv.sumProdDistrib A B C)

/-- The empty type absorbs products on the left. -/
def leftAbsorption (A : Type u) :
    (⟨PEmpty × A⟩ : Relations t) ≅ ⟨PEmpty⟩ := isoOfEquiv (Equiv.pemptyProd A)

/-- The empty type absorbs products on the right. -/
def rightAbsorption (A : Type u) :
    (⟨A × PEmpty⟩ : Relations t) ≅ ⟨PEmpty⟩ := isoOfEquiv (Equiv.prodPEmpty A)


end Raw

/-- The conjunction tensor on relations. -/
def product {X X' Y Y' : Relations.{u} .product} (f : X ⟶ X') (g : Y ⟶ Y') :
    (⟨X.carrier × Y.carrier⟩ : Relations .product) ⟶ ⟨X'.carrier × Y'.carrier⟩ :=
  ofRel fun x y => holds f x.1 y.1 ∧ holds g x.2 y.2

@[simp] theorem holds_product {X X' Y Y' : Relations.{u} .product}
    (f : X ⟶ X') (g : Y ⟶ Y') (x y) :
    holds (product f g) x y ↔ holds f x.1 y.1 ∧ holds g x.2 y.2 := .rfl

/-- The summand-preserving tensor on relations. -/
def sum {X X' Y Y' : Relations.{u} .sum} (f : X ⟶ X') (g : Y ⟶ Y') :
    (⟨X.carrier ⊕ Y.carrier⟩ : Relations .sum) ⟶ ⟨X'.carrier ⊕ Y'.carrier⟩ :=
  ofRel fun x y => match x, y with
    | .inl x, .inl y => holds f x y
    | .inr x, .inr y => holds g x y
    | _, _ => False

@[simp] theorem holds_sum_inl_inl {X X' Y Y' : Relations.{u} .sum}
    (f : X ⟶ X') (g : Y ⟶ Y') (x y) :
    holds (sum f g) (.inl x) (.inl y) ↔ holds f x y := .rfl
@[simp] theorem holds_sum_inr_inr {X X' Y Y' : Relations.{u} .sum}
    (f : X ⟶ X') (g : Y ⟶ Y') (x y) :
    holds (sum f g) (.inr x) (.inr y) ↔ holds g x y := .rfl
@[simp] theorem holds_sum_inl_inr {X X' Y Y' : Relations.{u} .sum}
    (f : X ⟶ X') (g : Y ⟶ Y') (x y) :
    ¬ holds (sum f g) (.inl x) (.inr y) := id
@[simp] theorem holds_sum_inr_inl {X X' Y Y' : Relations.{u} .sum}
    (f : X ⟶ X') (g : Y ⟶ Y') (x y) :
    ¬ holds (sum f g) (.inr x) (.inl y) := id


instance productMonoidal : MonoidalCategory (Relations.{u} .product) :=
  letI : MonoidalCategoryStruct (Relations.{u} .product) := {
    tensorObj X Y := ⟨X.carrier × Y.carrier⟩
    tensorHom := product
    whiskerLeft _ _ _ f := product (𝟙 _) f
    whiskerRight {_ _} f _ := product f (𝟙 _)
    tensorUnit := ⟨PUnit⟩
    associator X Y Z := isoOfEquiv (Equiv.prodAssoc X.carrier Y.carrier Z.carrier)
    leftUnitor X := isoOfEquiv (Equiv.punitProd X.carrier)
    rightUnitor X := isoOfEquiv (Equiv.prodPUnit X.carrier)
  }
  .ofTensorHom
    (id_tensorHom_id := by
      intro X Y
      ext x y
      change (x.1 = y.1 ∧ x.2 = y.2) ↔ x = y
      exact Prod.ext_iff.symm)
    (id_tensorHom := by intros; rfl)
    (tensorHom_id := by intros; rfl)
    (tensorHom_comp_tensorHom := by
      intro X Y Z X' Y' Z' f f' g g'
      ext x y
      change (∃ z : Y.carrier × Y'.carrier,
        (f.rel x.1 z.1 ∧ f'.rel x.2 z.2) ∧ (g.rel z.1 y.1 ∧ g'.rel z.2 y.2)) ↔
        (∃ z, f.rel x.1 z ∧ g.rel z y.1) ∧ (∃ z, f'.rel x.2 z ∧ g'.rel z y.2)
      simp only [Prod.exists]
      aesop)
    (associator_naturality := by
      intro X Y Z X' Y' Z' f g h
      ext x y
      change (∃ z : (X'.carrier × Y'.carrier) × Z'.carrier,
        ((f.rel x.1.1 z.1.1 ∧ g.rel x.1.2 z.1.2) ∧ h.rel x.2 z.2) ∧
          (z.1.1, z.1.2, z.2) = y) ↔
        (∃ z : X.carrier × (Y.carrier × Z.carrier),
          (x.1.1, x.1.2, x.2) = z ∧
            (f.rel z.1 y.1 ∧ (g.rel z.2.1 y.2.1 ∧ h.rel z.2.2 y.2.2)))
      simp only [Prod.exists, Prod.mk.injEq]
      aesop)
    (leftUnitor_naturality := by
      intro X Y f
      ext x y
      change (∃ z : PUnit × Y.carrier, (x.1 = z.1 ∧ f.rel x.2 z.2) ∧ z.2 = y) ↔
        (∃ z : X.carrier, x.2 = z ∧ f.rel z y)
      simp)
    (rightUnitor_naturality := by
      intro X Y f
      ext x y
      change (∃ z : Y.carrier × PUnit, (f.rel x.1 z.1 ∧ x.2 = z.2) ∧ z.1 = y) ↔
        (∃ z : X.carrier, x.1 = z ∧ f.rel z y)
      simp)
    (pentagon := by
      intro W X Y Z
      ext x y
      change (∃ a : ((W.carrier × (X.carrier × Y.carrier)) × Z.carrier),
        ((x.1.1.1, x.1.1.2, x.1.2) = a.1 ∧ x.2 = a.2) ∧
        ∃ b : W.carrier × ((X.carrier × Y.carrier) × Z.carrier),
          (a.1.1, a.1.2, a.2) = b ∧
          (b.1 = y.1 ∧ (b.2.1.1, b.2.1.2, b.2.2) = y.2)) ↔
        (∃ a : (W.carrier × X.carrier) × (Y.carrier × Z.carrier),
          (x.1.1, x.1.2, x.2) = a ∧ (a.1.1, a.1.2, a.2) = y)
      simp only [Prod.exists, Prod.mk.injEq]
      aesop)
    (triangle := by
      intro X Y
      ext x y
      change (∃ z : X.carrier × (PUnit × Y.carrier),
        (x.1.1, x.1.2, x.2) = z ∧ (z.1 = y.1 ∧ z.2.2 = y.2)) ↔
        (x.1.1 = y.1 ∧ x.2 = y.2)
      simp)

instance productSymmetric : SymmetricCategory (Relations.{u} .product) where
  braiding X Y := isoOfEquiv (Equiv.prodComm X.carrier Y.carrier)
  braiding_naturality_left := by
    intro X Y f Z
    ext x y
    change (∃ a : Y.carrier × Z.carrier,
      (f.rel x.1 a.1 ∧ x.2 = a.2) ∧ (a.2, a.1) = y) ↔
      (∃ a : Z.carrier × X.carrier,
        (x.2, x.1) = a ∧ (a.1 = y.1 ∧ f.rel a.2 y.2))
    simp only [Prod.exists, Prod.mk.injEq]
    aesop
  braiding_naturality_right := by
    intro X Y Z f
    ext x y
    change (∃ a : X.carrier × Z.carrier,
      (x.1 = a.1 ∧ f.rel x.2 a.2) ∧ (a.2, a.1) = y) ↔
      (∃ a : Y.carrier × X.carrier,
        (x.2, x.1) = a ∧ (f.rel a.1 y.1 ∧ a.2 = y.2))
    simp only [Prod.exists, Prod.mk.injEq]
    aesop
  hexagon_forward := by
    intro X Y Z
    ext x y
    change (∃ a : X.carrier × (Y.carrier × Z.carrier),
      (x.1.1, x.1.2, x.2) = a ∧ ∃ b : (Y.carrier × Z.carrier) × X.carrier,
        (a.2, a.1) = b ∧ (b.1.1, b.1.2, b.2) = y) ↔
      (∃ a : (Y.carrier × X.carrier) × Z.carrier,
        ((x.1.2, x.1.1) = a.1 ∧ x.2 = a.2) ∧
        ∃ b : Y.carrier × (X.carrier × Z.carrier),
          (a.1.1, a.1.2, a.2) = b ∧ (b.1 = y.1 ∧ (b.2.2, b.2.1) = y.2))
    simp only [Prod.exists, Prod.mk.injEq]
    aesop
  hexagon_reverse := by
    intro X Y Z
    ext x y
    change (∃ a : (X.carrier × Y.carrier) × Z.carrier,
      ((x.1, x.2.1), x.2.2) = a ∧ ∃ b : Z.carrier × (X.carrier × Y.carrier),
        (a.2, a.1) = b ∧ ((b.1, b.2.1), b.2.2) = y) ↔
      (∃ a : X.carrier × (Z.carrier × Y.carrier),
        (x.1 = a.1 ∧ (x.2.2, x.2.1) = a.2) ∧
        ∃ b : (X.carrier × Z.carrier) × Y.carrier,
          ((a.1, a.2.1), a.2.2) = b ∧ ((b.1.2, b.1.1) = y.1 ∧ b.2 = y.2))
    simp only [Prod.exists, Prod.mk.injEq]
    aesop
  symmetry := by
    intro X Y
    ext x y
    change (∃ a : Y.carrier × X.carrier, (x.2, x.1) = a ∧ (a.2, a.1) = y) ↔ x = y
    simp

/-- Naturality of left distributivity for arbitrary, potentially nondeterministic relations. -/
theorem leftDistrib_natural {A A' B B' C C' : Type u}
    (f : Hom A A') (g : Hom B B') (h : Hom C C') :
    Hom.comp (Hom.product f (Hom.sum g h)) (Hom.graph (Equiv.prodSumDistrib A' B' C')) =
      Hom.comp (Hom.graph (Equiv.prodSumDistrib A B C))
        (Hom.sum (Hom.product f g) (Hom.product f h)) := by
  apply Hom.ext
  funext x y
  apply propext
  rcases x with ⟨a, b | c⟩ <;> cases y <;>
    simp [Hom.comp, Hom.product, Hom.sum, Hom.graph, Prod.exists, Sum.exists,
      Equiv.prodSumDistrib] <;> aesop

/-- Naturality of right distributivity for arbitrary relations. -/
theorem rightDistrib_natural {A A' B B' C C' : Type u}
    (f : Hom A A') (g : Hom B B') (h : Hom C C') :
    Hom.comp (Hom.product (Hom.sum f g) h) (Hom.graph (Equiv.sumProdDistrib A' B' C')) =
      Hom.comp (Hom.graph (Equiv.sumProdDistrib A B C))
        (Hom.sum (Hom.product f h) (Hom.product g h)) := by
  apply Hom.ext
  funext x y
  apply propext
  rcases x with ⟨a | b, c⟩ <;> cases y <;>
    simp [Hom.comp, Hom.product, Hom.sum, Hom.graph, Prod.exists, Sum.exists,
      Equiv.sumProdDistrib] <;> aesop

end Relations
end ViCAR
