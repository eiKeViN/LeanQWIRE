/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ViCAR.Models.Relations
public import ForMathlib.CategoryTheory.Category.RelCat.Products
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Products

/-! # Sum of relations as both tensor and categorical product

The tagged sum is a categorical product in `Relations .sum`. Its projections,
pairing and universal properties reuse the native `RelCat` foundation through
`toRelCat`, retaining the source's curried predicates and concrete lifts.
Choosing these products supplies the sum tensor's coherence through Mathlib.
-/

@[expose] public section

universe u

namespace ViCAR.Relations

open CategoryTheory CategoryTheory.Limits MonoidalCategory

/-- First relational projection from the tagged sum. -/
def sumFst (X Y : Relations.{u} .sum) :
    (⟨X.carrier ⊕ Y.carrier⟩ : Relations .sum) ⟶ X :=
  ofRel fun p x => p = Sum.inl x

/-- Second relational projection from the tagged sum. -/
def sumSnd (X Y : Relations.{u} .sum) :
    (⟨X.carrier ⊕ Y.carrier⟩ : Relations .sum) ⟶ Y :=
  ofRel fun p y => p = Sum.inr y

/-- Pair two relations into the corresponding summands. -/
def sumPair {X A B : Relations.{u} .sum} (f : X ⟶ A) (g : X ⟶ B) :
    X ⟶ (⟨A.carrier ⊕ B.carrier⟩ : Relations .sum) :=
  ofRel fun x p => match p with
    | .inl a => f.rel x a
    | .inr b => g.rel x b

/-- The source projection is exactly the native relational projection. -/
@[simp] theorem toRelCat_map_sumFst (X Y : Relations.{u} .sum) :
    toRelCat.map (sumFst X Y) = RelCat.sumFst X.carrier Y.carrier := rfl

/-- The second projection also preserves its native relation exactly. -/
@[simp] theorem toRelCat_map_sumSnd (X Y : Relations.{u} .sum) :
    toRelCat.map (sumSnd X Y) = RelCat.sumSnd X.carrier Y.carrier := rfl

/-- The native interpretation preserves arbitrary relation pairing. -/
@[simp] theorem toRelCat_map_sumPair {X A B : Relations.{u} .sum}
    (f : X ⟶ A) (g : X ⟶ B) :
    toRelCat.map (sumPair f g) = RelCat.sumPair (toRelCat.map f) (toRelCat.map g) := by
  apply RelCat.Hom.ext
  ext ⟨x, p⟩
  cases p <;> rfl

@[simp] theorem sumPair_fst {X A B : Relations.{u} .sum} (f : X ⟶ A) (g : X ⟶ B) :
    sumPair f g ≫ sumFst A B = f := by
  apply (toRelCat (t := .sum)).map_injective
  rw [Functor.map_comp, toRelCat_map_sumPair, toRelCat_map_sumFst]
  set_option backward.isDefEq.respectTransparency false in
    set_option backward.isDefEq.respectTransparency.types false in
      simpa only [toRelCat] using RelCat.sumPair_fst (toRelCat.map f) (toRelCat.map g)

@[simp] theorem sumPair_snd {X A B : Relations.{u} .sum} (f : X ⟶ A) (g : X ⟶ B) :
    sumPair f g ≫ sumSnd A B = g := by
  apply (toRelCat (t := .sum)).map_injective
  rw [Functor.map_comp, toRelCat_map_sumPair, toRelCat_map_sumSnd]
  set_option backward.isDefEq.respectTransparency false in
    set_option backward.isDefEq.respectTransparency.types false in
      simpa only [toRelCat] using RelCat.sumPair_snd (toRelCat.map f) (toRelCat.map g)

/-- Both projected relations determine a relation into the sum uniquely. -/
theorem sumPair_unique {X A B : Relations.{u} .sum} (f : X ⟶ A) (g : X ⟶ B)
    (h : X ⟶ (⟨A.carrier ⊕ B.carrier⟩ : Relations .sum))
    (h₁ : h ≫ sumFst A B = f) (h₂ : h ≫ sumSnd A B = g) : h = sumPair f g := by
  apply (toRelCat (t := .sum)).map_injective
  rw [toRelCat_map_sumPair]
  exact RelCat.sumPair_unique (toRelCat.map f) (toRelCat.map g) (toRelCat.map h)
    (congrArg (fun k : X ⟶ A => toRelCat.map k) h₁)
    (congrArg (fun k : X ⟶ B => toRelCat.map k) h₂)

/-- The source's two projections form the chosen binary product cone. -/
def sumProductFan (X Y : Relations.{u} .sum) : BinaryFan X Y :=
  BinaryFan.mk (sumFst X Y) (sumSnd X Y)

/-- Sum satisfies the categorical product universal property for arbitrary relations. -/
def sumProductIsLimit (X Y : Relations.{u} .sum) : IsLimit (sumProductFan X Y) :=
  BinaryFan.isLimitMk (fun s => sumPair s.fst s.snd)
    (fun _ => sumPair_fst _ _) (fun _ => sumPair_snd _ _)
    (fun s m h₁ h₂ => sumPair_unique s.fst s.snd m h₁ h₂)

/-- There is a unique relation to the empty carrier. -/
def sumTerminalIsTerminal : IsTerminal (⟨PEmpty⟩ : Relations.{u} .sum) :=
  IsTerminal.ofUniqueHom (fun _ => ofRel fun _ _ => False) (by
    intro X f
    apply (toRelCat (t := .sum)).map_injective
    exact RelCat.emptyIsTerminal.hom_ext _ _)

/-- The source's sum tensor is Cartesian, using its actual tagged carrier. -/
@[instance_reducible] def sumCartesian : CartesianMonoidalCategory (Relations.{u} .sum) :=
  CartesianMonoidalCategory.ofChosenFiniteProducts
    ⟨asEmptyCone (⟨PEmpty⟩ : Relations .sum), sumTerminalIsTerminal⟩
    (fun X Y => ⟨sumProductFan X Y, sumProductIsLimit X Y⟩)

instance sumMonoidal : MonoidalCategory (Relations.{u} .sum) := sumCartesian.toMonoidalCategory

instance sumSymmetric : SymmetricCategory (Relations.{u} .sum) := by
  letI := sumCartesian.{u}
  letI := BraidedCategory.ofCartesianMonoidalCategory (C := Relations.{u} .sum)
  exact CartesianMonoidalCategory.toSymmetricCategory

/-- The categorical tensor uses exactly the source sum carrier. -/
@[simp] theorem sum_tensorObj (X Y : Relations.{u} .sum) :
    X ⊗ Y = (⟨X.carrier ⊕ Y.carrier⟩ : Relations .sum) := rfl

/-- The tensor built from products is precisely the source's summand-preserving relation. -/
theorem sum_tensorHom {X X' Y Y' : Relations.{u} .sum} (f : X ⟶ X') (g : Y ⟶ Y') :
    f ⊗ₘ g = sum f g := by
  change sumPair (sumFst X Y ≫ f) (sumSnd X Y ≫ g) = sum f g
  ext x y
  cases y with
  | inl a =>
    change (∃ z : X.carrier, x = .inl z ∧ f.rel z a) ↔ _
    cases x <;> simp [sum, ofRel, holds]
  | inr b =>
    change (∃ z : Y.carrier, x = .inr z ∧ g.rel z b) ↔ _
    cases x <;> simp [sum, ofRel, holds]

/-- The chosen symmetry is the source graph of swapping summands. -/
theorem sum_braiding (X Y : Relations.{u} .sum) :
    (β_ X Y).hom = (isoOfEquiv (Equiv.sumComm X.carrier Y.carrier)).hom := by
  change sumPair (sumSnd X Y) (sumFst X Y) = _
  ext x y
  cases y <;> cases x <;> simp [sumPair, sumSnd, sumFst, ofRel, holds, isoOfEquiv,
    Equiv.sumComm, eq_comm]

/-- Projection from a dependent tagged sum, in the category of relations. -/
def indexedSumProjection {I : Type u} (F : I → Relations.{u} .sum) (i : I) :
    (⟨(j : I) × (F j).carrier⟩ : Relations .sum) ⟶ F i :=
  ofRel fun p a => p = ⟨i, a⟩

/-- Assemble all component relations into one relation to a tagged sum. -/
def indexedSumPair {I : Type u} {F : I → Relations.{u} .sum} {X : Relations.{u} .sum}
    (f : ∀ i, X ⟶ F i) : X ⟶ (⟨(i : I) × (F i).carrier⟩ : Relations .sum) :=
  ofRel fun x p => (f p.1).rel x p.2

/-- Native interpretation preserves every indexed projection. -/
@[simp] theorem toRelCat_map_indexedSumProjection {I : Type u}
    (F : I → Relations.{u} .sum) (i : I) :
    toRelCat.map (indexedSumProjection F i) =
      RelCat.indexedSumProjection (fun j => (F j).carrier) i := rfl

/-- Indexed source assembly is exactly the native assembly of its components. -/
@[simp] theorem toRelCat_map_indexedSumPair {I : Type u}
    {F : I → Relations.{u} .sum} {X : Relations.{u} .sum} (f : ∀ i, X ⟶ F i) :
    toRelCat.map (indexedSumPair f) = RelCat.indexedSumPair (fun i => toRelCat.map (f i)) :=
  rfl

@[simp] theorem indexedSumPair_projection {I : Type u} {F : I → Relations.{u} .sum}
    {X : Relations.{u} .sum} (f : ∀ i, X ⟶ F i) (i : I) :
    indexedSumPair f ≫ indexedSumProjection F i = f i := by
  apply (toRelCat (t := .sum)).map_injective
  exact RelCat.indexedSumPair_projection (fun j => toRelCat.map (f j)) i

/-- All projections determine a relation into an arbitrary tagged sum. -/
theorem indexedSumPair_unique {I : Type u} {F : I → Relations.{u} .sum}
    {X : Relations.{u} .sum} (f : ∀ i, X ⟶ F i)
    (m : X ⟶ (⟨(i : I) × (F i).carrier⟩ : Relations .sum))
    (h : ∀ i, m ≫ indexedSumProjection F i = f i) : m = indexedSumPair f := by
  apply (toRelCat (t := .sum)).map_injective
  exact RelCat.indexedSumPair_unique (fun i => toRelCat.map (f i)) (toRelCat.map m)
    (fun i => congrArg (fun k : X ⟶ F i => toRelCat.map k) (h i))

/-- The source's arbitrary categorical product has a dependent sum of carriers. -/
def indexedSumFan {I : Type u} (F : I → Relations.{u} .sum) : Fan F :=
  Fan.mk (⟨(i : I) × (F i).carrier⟩ : Relations .sum) (indexedSumProjection F)

/-- Indexed sum is a product for every small index type, including empty and infinite ones. -/
def indexedSumIsLimit {I : Type u} (F : I → Relations.{u} .sum) :
    IsLimit (indexedSumFan F) :=
  Fan.IsLimit.mk _ (fun s => indexedSumPair s.proj)
    (fun s i => indexedSumPair_projection s.proj i)
    (fun s m h => indexedSumPair_unique s.proj m h)

end ViCAR.Relations
