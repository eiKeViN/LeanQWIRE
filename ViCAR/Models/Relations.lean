/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ForMathlib.CategoryTheory.Category.RelCat.Distributive
public import Mathlib.CategoryTheory.Monoidal.Transport

/-!
# Relations with two independent tensor structures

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

/-- Interpretation sends a deterministic source relation to its native graph. -/
@[simp] theorem toRelCat_map_graph {X Y : Relations.{u} t} (f : X.carrier → Y.carrier) :
    (toRelCat (t := t)).map (Hom.graph f : X ⟶ Y) = RelCat.graphFunctor.map (↾f) := rfl

/-- Interpretation preserves the graph isomorphism associated to a carrier equivalence. -/
@[simp] theorem toRelCat_map_isoOfEquiv_hom {X Y : Relations.{u} t}
    (e : X.carrier ≃ Y.carrier) :
    (toRelCat (t := t)).map (isoOfEquiv e).hom = (RelCat.isoOfEquiv e).hom := rfl

@[simp] theorem toRelCat_map_isoOfEquiv_inv {X Y : Relations.{u} t}
    (e : X.carrier ≃ Y.carrier) :
    (toRelCat (t := t)).map (isoOfEquiv e).inv = (RelCat.isoOfEquiv e).inv := rfl

/-- The entire equivalence-induced isomorphism agrees across the representation boundary. -/
@[simp] theorem toRelCat_mapIso_isoOfEquiv {X Y : Relations.{u} t}
    (e : X.carrier ≃ Y.carrier) :
    (toRelCat (t := t)).mapIso (isoOfEquiv e) = RelCat.isoOfEquiv e := by
  ext
  rfl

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

instance : (toRelCat (t := t)).Full where
  map_surjective := toRelCat_map_surjective _ _

/-- The native interpretation has an explicit inverse on each hom-set. -/
def toRelCatFullyFaithful : (toRelCat (t := t)).FullyFaithful where
  preimage f := ⟨fun x y => (x, y) ∈ f.rel⟩
  map_preimage _ := rfl
  preimage_map _ := rfl

/-- Recover a source-curried relation on a selected tensor tag. -/
def fromRelCat (t : RelationTensor) : RelCat.{u} ⥤ Relations.{u} t where
  obj X := ⟨X⟩
  map f := ⟨fun x y => (x, y) ∈ f.rel⟩

set_option backward.isDefEq.respectTransparency false in
/-- Native relations and either source representation have equivalent categories. -/
def relCatEquivalence : Relations.{u} t ≌ RelCat.{u} where
  functor := toRelCat
  inverse := fromRelCat t
  unitIso := Iso.refl _
  counitIso := Iso.refl _
  functor_unitIso_comp X := by
    ext p
    change (∃ z : X.carrier, p.1 = z ∧ z = p.2) ↔ p.1 = p.2
    simp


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

/-- The source carrier distributivity is exactly the native graph isomorphism. -/
@[simp] theorem toRelCat_mapIso_leftDistrib (A B C : Type u) :
    (toRelCat (t := t)).mapIso (leftDistrib (t := t) A B C) =
      RelCat.productLeftDistrib A B C := by
  ext
  rfl

@[simp] theorem toRelCat_mapIso_rightDistrib (A B C : Type u) :
    (toRelCat (t := t)).mapIso (rightDistrib (t := t) A B C) =
      RelCat.productRightDistrib A B C := by
  ext
  rfl

/-- The source carrier map agrees with the canonical distributor of the native product tensor.
The tensor tag on the source does not enter this underlying-category comparison. -/
theorem toRelCat_leftDistrib_comparison (A B C : Type u) :
    letI := RelCat.productMonoidal.{u}
    letI := RelCat.productMonoidalDistrib.{u}
    (RelCat.sumCoprodIso (RelCat.productObj A B) (RelCat.productObj A C)).hom ≫
        (toRelCat (t := t)).map (leftDistrib (t := t) A B C).inv =
      (CategoryTheory.leftDistrib (C := RelCat) A B C).hom ≫
        MonoidalCategory.whiskerLeft (C := RelCat) A (RelCat.sumCoprodIso B C).hom := by
  let := RelCat.productMonoidal.{u}
  let := RelCat.productMonoidalDistrib.{u}
  exact RelCat.leftDistrib_comparison (A : RelCat) B C

/-- The source right distributor has the same compatibility with native coproduct preservation. -/
theorem toRelCat_rightDistrib_comparison (A B C : Type u) :
    letI := RelCat.productMonoidal.{u}
    letI := RelCat.productMonoidalDistrib.{u}
    (RelCat.sumCoprodIso (RelCat.productObj A C) (RelCat.productObj B C)).hom ≫
        (toRelCat (t := t)).map (rightDistrib (t := t) A B C).inv =
      (CategoryTheory.rightDistrib (C := RelCat) C A B).hom ≫
        MonoidalCategory.whiskerRight (C := RelCat) (RelCat.sumCoprodIso A B).hom C := by
  let := RelCat.productMonoidal.{u}
  let := RelCat.productMonoidalDistrib.{u}
  exact RelCat.rightDistrib_comparison (A : RelCat) B C

/-- The source absorption maps agree with native empty-carrier absorption. -/
@[simp] theorem toRelCat_mapIso_leftAbsorption (A : Type u) :
    (toRelCat (t := t)).mapIso (leftAbsorption (t := t) A) =
      RelCat.productLeftAbsorption A := by
  ext
  rfl

@[simp] theorem toRelCat_mapIso_rightAbsorption (A : Type u) :
    (toRelCat (t := t)).mapIso (rightAbsorption (t := t) A) =
      RelCat.productRightAbsorption A := by
  ext
  rfl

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

/-- The interpretation sends the source conjunction tensor to the native relation tensor. -/
@[simp] theorem toRelCat_map_product {X X' Y Y' : Relations.{u} .product}
    (f : X ⟶ X') (g : Y ⟶ Y') :
    (toRelCat (t := .product)).map (product f g) =
      RelCat.productHom ((toRelCat (t := .product)).map f)
        ((toRelCat (t := .product)).map g) := rfl

/-- The interpretation sends the source sum operation to the native sum of relations. -/
@[simp] theorem toRelCat_map_sum {X X' Y Y' : Relations.{u} .sum}
    (f : X ⟶ X') (g : Y ⟶ Y') :
    (toRelCat (t := .sum)).map (sum f g) =
      RelCat.sumHom ((toRelCat (t := .sum)).map f)
        ((toRelCat (t := .sum)).map g) := by
  apply RelCat.Hom.ext
  ext ⟨x, y⟩
  cases x <;> cases y <;> rfl


section ProductTensor

set_option backward.isDefEq.respectTransparency false

/-- The source tensor operations, before deriving their laws from native `RelCat`. -/
@[instance_reducible] def productStruct : MonoidalCategoryStruct (Relations.{u} .product) where
  tensorObj X Y := ⟨X.carrier × Y.carrier⟩
  tensorHom := product
  whiskerLeft _ _ _ f := product (𝟙 _) f
  whiskerRight {_ _} f _ := product f (𝟙 _)
  tensorUnit := ⟨PUnit⟩
  associator X Y Z := isoOfEquiv (Equiv.prodAssoc X.carrier Y.carrier Z.carrier)
  leftUnitor X := isoOfEquiv (Equiv.punitProd X.carrier)
  rightUnitor X := isoOfEquiv (Equiv.prodPUnit X.carrier)

/-- The native interpretation preserves the source product-tensor data exactly. -/
def productInducingData :
    letI := RelCat.productMonoidal.{u}
    letI := productStruct.{u}
    Monoidal.InducingFunctorData (toRelCat (t := .product)) := by
  letI := RelCat.productMonoidal.{u}
  letI := productStruct.{u}
  exact {
    μIso := fun X Y => Iso.refl (C := RelCat) (RelCat.productObj X.carrier Y.carrier)
    εIso := Iso.refl (C := RelCat) _
    -- Normalize the representation boundary, then use native identity laws.
    whiskerLeft_eq := by
      intro X Y₁ Y₂ f
      change RelCat.productHom (𝟙 (toRelCat.obj X)) (toRelCat.map f) =
        𝟙 _ ≫ RelCat.productHom (𝟙 (toRelCat.obj X)) (toRelCat.map f) ≫ 𝟙 _
      simp
    whiskerRight_eq := by
      intro X₁ X₂ f Y
      change RelCat.productHom (toRelCat.map f) (𝟙 (toRelCat.obj Y)) =
        𝟙 _ ≫ RelCat.productHom (toRelCat.map f) (𝟙 (toRelCat.obj Y)) ≫ 𝟙 _
      simp
    tensorHom_eq := by
      intro X₁ Y₁ X₂ Y₂ f g
      change RelCat.productHom (toRelCat.map f) (toRelCat.map g) =
        𝟙 _ ≫ RelCat.productHom (toRelCat.map f) (toRelCat.map g) ≫ 𝟙 _
      simp
    associator_eq := by
      intro X Y Z
      change toRelCat.map
        (isoOfEquiv (Equiv.prodAssoc X.carrier Y.carrier Z.carrier)).hom = _
      rw [toRelCat_map_isoOfEquiv_hom]
      simp only [Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, Iso.refl_inv, tensorIso_hom]
      change (α_ (toRelCat.obj X) (toRelCat.obj Y) (toRelCat.obj Z)).hom =
        (𝟙 ((toRelCat.obj X ⊗ toRelCat.obj Y) ⊗ toRelCat.obj Z) ≫
          (𝟙 (toRelCat.obj X ⊗ toRelCat.obj Y) ⊗ₘ 𝟙 (toRelCat.obj Z))) ≫
            (α_ (toRelCat.obj X) (toRelCat.obj Y) (toRelCat.obj Z)).hom ≫
              (𝟙 (toRelCat.obj X) ⊗ₘ 𝟙 (toRelCat.obj Y ⊗ toRelCat.obj Z)) ≫
                𝟙 (toRelCat.obj X ⊗ (toRelCat.obj Y ⊗ toRelCat.obj Z))
      simp
    leftUnitor_eq := by
      intro X
      change (λ_ (toRelCat.obj X)).hom = (𝟙 _ ≫ (𝟙 _ ⊗ₘ 𝟙 _)) ≫ (λ_ (toRelCat.obj X)).hom
      simp
    rightUnitor_eq := by
      intro X
      change (ρ_ (toRelCat.obj X)).hom = (𝟙 _ ≫ (𝟙 _ ⊗ₘ 𝟙 _)) ≫ (ρ_ (toRelCat.obj X)).hom
      simp
  }

/-- Product coherence is inherited from native `RelCat` through the faithful interpretation. -/
instance productMonoidal : MonoidalCategory (Relations.{u} .product) :=
  letI := RelCat.productMonoidal.{u}
  letI := productStruct.{u}
  Monoidal.induced (toRelCat (t := .product)) productInducingData

/-- The native interpretation is strong monoidal with identity comparison isomorphisms. -/
def toRelCatProductCoreMonoidal :
    letI := RelCat.productMonoidal.{u}
    (toRelCat (t := .product)).CoreMonoidal :=
  letI := RelCat.productMonoidal.{u}
  letI := productStruct.{u}
  Monoidal.fromInducedCoreMonoidal (toRelCat (t := .product)) productInducingData

instance toRelCatProductMonoidal :
    letI := RelCat.productMonoidal.{u}
    (toRelCat (t := .product)).Monoidal :=
  letI := RelCat.productMonoidal.{u}
  toRelCatProductCoreMonoidal.toMonoidal

/-- The source swap is transported from native relational symmetry. -/
instance productBraided : BraidedCategory (Relations.{u} .product) := by
  letI := RelCat.productMonoidal.{u}
  letI := RelCat.productSymmetric.{u}
  exact BraidedCategory.ofFaithful (toRelCat (t := .product))
    (fun X Y => isoOfEquiv (Equiv.prodComm X.carrier Y.carrier)) (by
      intro X Y
      change 𝟙 (RelCat.productObj X.carrier Y.carrier) ≫
        toRelCat.map (isoOfEquiv (Equiv.prodComm X.carrier Y.carrier)).hom =
          (RelCat.isoOfEquiv (Equiv.prodComm X.carrier Y.carrier)).hom ≫
            𝟙 (RelCat.productObj Y.carrier X.carrier)
      simp only [toRelCat_map_isoOfEquiv_hom, Category.id_comp]
      exact (Category.comp_id _).symm)

instance toRelCatProductBraided :
    letI := RelCat.productMonoidal.{u}
    letI := RelCat.productSymmetric.{u}
    (toRelCat (t := .product)).Braided := by
  letI := RelCat.productMonoidal.{u}
  letI := RelCat.productSymmetric.{u}
  refine { braided := ?_ }
  intro X Y
  change 𝟙 (RelCat.productObj X.carrier Y.carrier) ≫
    toRelCat.map (isoOfEquiv (Equiv.prodComm X.carrier Y.carrier)).hom =
      (RelCat.isoOfEquiv (Equiv.prodComm X.carrier Y.carrier)).hom ≫
        𝟙 (RelCat.productObj Y.carrier X.carrier)
  simp only [toRelCat_map_isoOfEquiv_hom, Category.id_comp]
  exact (Category.comp_id _).symm

instance productSymmetric : SymmetricCategory (Relations.{u} .product) := by
  letI := RelCat.productMonoidal.{u}
  letI := RelCat.productSymmetric.{u}
  exact SymmetricCategory.ofFaithful (toRelCat (t := .product))

end ProductTensor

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
