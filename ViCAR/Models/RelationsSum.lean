/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ViCAR.Models.Relations
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Products

/-! # Sum of relations as both tensor and categorical product

The tagged sum is a categorical product in `Relations .sum`: its projections
select a summand and its pairing combines the two relations. This differs from
the conjunction tensor on `Relations .product`. Choosing these verified products
supplies all monoidal, braided and symmetric coherence laws through Mathlib.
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

@[simp] theorem sumPair_fst {X A B : Relations.{u} .sum} (f : X ⟶ A) (g : X ⟶ B) :
    sumPair f g ≫ sumFst A B = f := by
  ext x y
  change (∃ p : A.carrier ⊕ B.carrier,
    (match p with | .inl a => f.rel x a | .inr b => g.rel x b) ∧ p = .inl y) ↔ f.rel x y
  simp

@[simp] theorem sumPair_snd {X A B : Relations.{u} .sum} (f : X ⟶ A) (g : X ⟶ B) :
    sumPair f g ≫ sumSnd A B = g := by
  ext x y
  change (∃ p : A.carrier ⊕ B.carrier,
    (match p with | .inl a => f.rel x a | .inr b => g.rel x b) ∧ p = .inr y) ↔ g.rel x y
  simp

/-- Both projected relations determine a relation into the sum uniquely. -/
theorem sumPair_unique {X A B : Relations.{u} .sum} (f : X ⟶ A) (g : X ⟶ B)
    (h : X ⟶ (⟨A.carrier ⊕ B.carrier⟩ : Relations .sum))
    (h₁ : h ≫ sumFst A B = f) (h₂ : h ≫ sumSnd A B = g) : h = sumPair f g := by
  apply hom_ext
  intro x y
  cases y with
  | inl a =>
    have ha := congrArg (fun k : X ⟶ A => k.rel x a) h₁
    change (∃ p : A.carrier ⊕ B.carrier, h.rel x p ∧ p = .inl a) = f.rel x a at ha
    change h.rel x (.inl a) ↔ f.rel x a
    simpa using ha
  | inr b =>
    have hb := congrArg (fun k : X ⟶ B => k.rel x b) h₂
    change (∃ p : A.carrier ⊕ B.carrier, h.rel x p ∧ p = .inr b) = g.rel x b at hb
    change h.rel x (.inr b) ↔ g.rel x b
    simpa using hb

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
    ext x y
    exact PEmpty.elim y)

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

@[simp] theorem indexedSumPair_projection {I : Type u} {F : I → Relations.{u} .sum}
    {X : Relations.{u} .sum} (f : ∀ i, X ⟶ F i) (i : I) :
    indexedSumPair f ≫ indexedSumProjection F i = f i := by
  ext x a
  change (∃ p : (j : I) × (F j).carrier, (f p.1).rel x p.2 ∧ p = ⟨i, a⟩) ↔ _
  simp [holds]

/-- All projections determine a relation into an arbitrary tagged sum. -/
theorem indexedSumPair_unique {I : Type u} {F : I → Relations.{u} .sum}
    {X : Relations.{u} .sum} (f : ∀ i, X ⟶ F i)
    (m : X ⟶ (⟨(i : I) × (F i).carrier⟩ : Relations .sum))
    (h : ∀ i, m ≫ indexedSumProjection F i = f i) : m = indexedSumPair f := by
  apply hom_ext
  rintro x ⟨i, a⟩
  have hx := congrArg (fun k : X ⟶ F i => k.rel x a) (h i)
  change (∃ p : (j : I) × (F j).carrier, m.rel x p ∧ p = ⟨i, a⟩) = (f i).rel x a at hx
  change m.rel x ⟨i, a⟩ ↔ (f i).rel x a
  simpa using hx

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
