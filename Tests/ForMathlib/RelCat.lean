/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ForMathlib.CategoryTheory.Category.RelCat.Products
public import ForMathlib.CategoryTheory.Category.RelCat.Monoidal

/-! # Native relation-category mathematical examples

These examples use only the shared mathematical API. A dependent family of
finite orders factors the infinite natural-number order through a relation
product/coproduct. Correlated Boolean outputs distinguish the conjunction
tensor from categorical products. Both tensor choices are selected locally.
-/

@[expose] public section

namespace Tests.ForMathlib.Relations

open CategoryTheory CategoryTheory.Limits CategoryTheory.RelCat
open scoped MonoidalCategory

section GenericClients

universe u
variable {A B X Y : RelCat.{u}}

/-- A caller can use the product API with ordinary categorical rewriting. -/
example (f : X ⟶ A) (g : X ⟶ B) (k : Y ⟶ X) :
    k ≫ sumPair f g = sumPair (k ≫ f) (k ≫ g) := by
  apply sumPair_unique <;> simp [Category.assoc]

/-- The dual universal property composes without unfolding relation predicates. -/
example (f : A ⟶ X) (g : B ⟶ X) (k : X ⟶ Y) :
    sumDesc f g ≫ k = sumDesc (f ≫ k) (g ≫ k) := by
  apply sumDesc_unique <;> simp [← Category.assoc]

end GenericClients

-- Concrete carrier types also belong to `Type`; pin their relation-category operations.
local infixr:80 " ≫ᵣ " => CategoryStruct.comp (obj := RelCat)
local infixr:81 " ⊗ᵣ " => MonoidalCategory.tensorHom (C := RelCat)

abbrev naturals : RelCat := Nat

/-- The order relation is nondeterministic: an input can have many upper bounds. -/
def below : RelCat.Hom naturals naturals := .ofRel {p | p.1 ≤ p.2}

example : (0, 0) ∈ below.rel := Nat.le_refl _
example : (0, 1) ∈ below.rel := Nat.zero_le _
example : ¬ (1, 0) ∈ below.rel := Nat.not_succ_le_zero _

/-- The example cannot be reduced to the graph of a deterministic function. -/
theorem order_not_function_graph :
    ¬ ∃ f : Nat → Nat, graphFunctor.map (↾f) = below := by
  rintro ⟨f, h⟩
  have h₀ : ((0 : Nat), (0 : Nat)) ∈ (graphFunctor.map (↾f)).rel := by
    rw [h]
    exact Nat.le_refl _
  have h₁ : ((0 : Nat), (1 : Nat)) ∈ (graphFunctor.map (↾f)).rel := by
    rw [h]
    exact Nat.zero_le _
  change f 0 = 0 at h₀
  change f 0 = 1 at h₁
  exact Nat.zero_ne_one (h₀.symm.trans h₁)

/-- Finite ranks form a genuinely dependent, infinitely indexed family. -/
def finiteRanks (n : Nat) : RelCat := Fin (n + 1)

def boundedByRank (n : Nat) : RelCat.Hom naturals (finiteRanks n) :=
  .ofRel {p | p.1 ≤ p.2.val}

def rankBelow (n : Nat) : RelCat.Hom (finiteRanks n) naturals :=
  .ofRel {p | p.1.val ≤ p.2}

/-- Assemble all finite-rank upper-bound tests using the native product witness. -/
def allRankBounds : RelCat.Hom naturals (Σ n : Nat, Fin (n + 1)) :=
  Fan.IsLimit.lift (indexedSumIsLimit finiteRanks) boundedByRank

/-- Eliminate a rank tag using the native coproduct witness. -/
def anyRankBelow : RelCat.Hom (Σ n : Nat, Fin (n + 1)) naturals :=
  Cofan.IsColimit.desc (indexedSumIsColimit finiteRanks) rankBelow

example (n : Nat) :
    allRankBounds ≫ᵣ indexedSumProjection finiteRanks n = boundedByRank n :=
  (indexedSumIsLimit finiteRanks).fac (Fan.mk naturals boundedByRank) ⟨n⟩

example (n : Nat) :
    indexedSumInclusion finiteRanks n ≫ᵣ anyRankBelow = rankBelow n :=
  (indexedSumIsColimit finiteRanks).fac (Cofan.mk naturals rankBelow) ⟨n⟩

/-- The order on naturals factors through the tagged family of finite ranks. -/
theorem order_factors_through_finite_ranks : allRankBounds ≫ᵣ anyRankBelow = below := by
  apply Hom.ext
  ext ⟨m, n⟩
  change (∃ p : Σ i : Nat, Fin (i + 1), m ≤ p.2.val ∧ p.2.val ≤ n) ↔ m ≤ n
  constructor
  · rintro ⟨p, h₁, h₂⟩
    exact h₁.trans h₂
  · intro h
    exact ⟨⟨m, ⟨m, Nat.lt_succ_self m⟩⟩, le_rfl, h⟩

example : HasProducts.{0} RelCat.{0} := inferInstance
example : HasCoproducts.{0} RelCat.{0} := inferInstance

example : IsLimit (indexedSumFan (fun _ : PEmpty => naturals)) :=
  indexedSumIsLimit _

example : IsColimit (indexedSumCofan (fun _ : PEmpty => naturals)) :=
  indexedSumIsColimit _

example : IsTerminal (C := RelCat) PEmpty := emptyIsTerminal
example : IsInitial (C := RelCat) PEmpty := emptyIsInitial

/-- The singleton tensor unit is not the terminal relation object. -/
theorem singleton_not_terminal : ¬ Nonempty (IsTerminal (C := RelCat) PUnit) := by
  rintro ⟨h⟩
  have heq : (Hom.ofRel Set.univ : RelCat.Hom PUnit PUnit) = Hom.ofRel ∅ := h.hom_ext _ _
  have hx : (PUnit.unit, PUnit.unit) ∈ (Hom.ofRel Set.univ : RelCat.Hom PUnit PUnit).rel :=
    trivial
  rw [heq] at hx
  exact hx

section Correlation

abbrev bit : RelCat := Bool
abbrev bitPair : RelCat := Bool × Bool
abbrev singleton : RelCat := PUnit

def firstCoordinate : RelCat.Hom bitPair bit := .ofRel {p | p.1.1 = p.2}
def secondCoordinate : RelCat.Hom bitPair bit := .ofRel {p | p.1.2 = p.2}
def anyBit : RelCat.Hom singleton bit := .ofRel Set.univ
def correlated : RelCat.Hom singleton bitPair := .ofRel {p | p.2.1 = p.2.2}
def anticorrelated : RelCat.Hom singleton bitPair := .ofRel {p | p.2.1 ≠ p.2.2}

theorem correlated_first : correlated ≫ᵣ firstCoordinate = anyBit := by
  apply Hom.ext
  ext ⟨x, y⟩
  change (∃ p : Bool × Bool, p.1 = p.2 ∧ p.1 = y) ↔ True
  exact ⟨fun _ => trivial, fun _ => ⟨(y, y), rfl, rfl⟩⟩

theorem correlated_second : correlated ≫ᵣ secondCoordinate = anyBit := by
  apply Hom.ext
  ext ⟨x, y⟩
  change (∃ p : Bool × Bool, p.1 = p.2 ∧ p.2 = y) ↔ True
  exact ⟨fun _ => trivial, fun _ => ⟨(y, y), rfl, rfl⟩⟩

theorem anticorrelated_first : anticorrelated ≫ᵣ firstCoordinate = anyBit := by
  apply Hom.ext
  ext ⟨x, y⟩
  change (∃ p : Bool × Bool, p.1 ≠ p.2 ∧ p.1 = y) ↔ True
  refine ⟨fun _ => trivial, fun _ => ⟨(y, !y), ?_, rfl⟩⟩
  cases y <;> decide

theorem anticorrelated_second : anticorrelated ≫ᵣ secondCoordinate = anyBit := by
  apply Hom.ext
  ext ⟨x, y⟩
  change (∃ p : Bool × Bool, p.1 ≠ p.2 ∧ p.2 = y) ↔ True
  refine ⟨fun _ => trivial, fun _ => ⟨(!y, y), ?_, rfl⟩⟩
  cases y <;> decide

theorem correlated_ne_anticorrelated : correlated ≠ anticorrelated := by
  intro h
  have hx : (PUnit.unit, (false, false)) ∈ correlated.rel := rfl
  rw [h] at hx
  exact hx rfl

/-- Both coordinate projections forget correlation, so they cannot specify a product. -/
theorem ordinary_product_fan_not_limit :
    ¬ Nonempty (IsLimit (BinaryFan.mk (C := RelCat) firstCoordinate secondCoordinate)) := by
  rintro ⟨h⟩
  apply correlated_ne_anticorrelated
  exact BinaryFan.IsLimit.hom_ext h
    (correlated_first.trans anticorrelated_first.symm)
    (correlated_second.trans anticorrelated_second.symm)

end Correlation

section ProductTensor

local instance : MonoidalCategory RelCat.{0} := productMonoidal
local instance : SymmetricCategory RelCat.{0} := productSymmetric

example : (𝟙_ RelCat.{0}) = (PUnit : RelCat) := rfl

example : ((0, 1), (1, 1)) ∈ (below ⊗ᵣ below).rel := by
  change (0 : Nat) ≤ 1 ∧ (1 : Nat) ≤ 1
  decide

example : ((0, 1), (1, 0)) ∈ (β_ naturals naturals).hom.rel := rfl

end ProductTensor

section SumTensor

local instance : MonoidalCategory RelCat.{0} := sumMonoidal
local instance : SymmetricCategory RelCat.{0} := sumSymmetric

example : (𝟙_ RelCat.{0}) = (PEmpty : RelCat) := rfl

example : (Sum.inl 0, Sum.inl 1) ∈ (below ⊗ᵣ below).rel := by
  rw [sum_tensorHom]
  change (0 : Nat) ≤ 1
  decide

example : ¬ (Sum.inl 0, Sum.inr 1) ∈ (below ⊗ᵣ below).rel := by
  rw [sum_tensorHom]
  change ¬ False
  exact id

example : (Sum.inl 1, Sum.inr 1) ∈ (β_ naturals naturals).hom.rel := rfl

end SumTensor

end Tests.ForMathlib.Relations
