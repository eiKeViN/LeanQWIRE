/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ViCAR.Constructions
public import Tests.ViCAR.Cat
public import Mathlib.CategoryTheory.Limits.Types.Products
public import Mathlib.CategoryTheory.Limits.Types.Coproducts
public import Mathlib.CategoryTheory.Monoidal.Closed.Types

/-! # Universal-construction acceptance

Explicit type-theoretic product and coproduct cones test the generic interface
on closed witnesses. Currying checks argument order, and the raw limit test uses
a nontrivial morphism relation that ignores an auxiliary history counter.
-/

@[expose] public section

namespace Tests.ViCAR.Universal

open CategoryTheory CategoryTheory.Limits ViCAR.Constructions

theorem concrete_pair :
    binaryPair (Types.binaryProductLimit ℕ Bool)
      (↾fun n : ℕ => n + 1) (↾fun n : ℕ => n == 0) 5 = (6, false) := rfl

theorem concrete_copair :
    binaryCopair (Types.binaryCoproductColimit ℕ Bool)
      (↾fun n : ℕ => n + 1) (↾fun b : Bool => if b then 2 else 0) (Sum.inr true) = 2 := rfl

theorem concrete_exponential_order :
    (exponentialHomEquiv (↾fun p : ℕ × ℕ => 10 * p.1 + p.2) 3).hom 4 = 43 := rfl

/-- Source argument order is parameter-first; the native order test above is distinct. -/
theorem concrete_source_exponential_order :
    (sourceExponentialHomEquiv (↾fun p : ℕ × ℕ => 10 * p.1 + p.2) 3).hom 4 = 34 := rfl

/-- A closed witness for one pair, constructed directly from functions and
binary products; no cartesian-monoidal or Closed instance is requested. -/
def typeExponentialWitness (A B : Type) : ExponentialWitness A B (A → B) where
  product X := Types.binaryProductCone X A
  productIsLimit X := Types.binaryProductLimit X A
  evaluation := ↾fun p => p.1 p.2
  transpose f := ↾fun x a => f (x, a)
  beta f := rfl
  transpose_unique := by
    intro X f g h
    apply ConcreteCategory.hom_ext
    intro x
    funext a
    exact congrArg (fun k : X × A ⟶ B => k (x, a)) h

theorem concrete_pair_specific_exponential_order :
    (typeExponentialWitness ℕ ℕ).homEquiv (↾fun p => 10 * p.1 + p.2) 3 4 = 34 := rfl

theorem pair_specific_beta (f : ℕ × ℕ ⟶ ℕ) :
    (typeExponentialWitness ℕ ℕ).uncurry ((typeExponentialWitness ℕ ℕ).transpose f) = f :=
  (typeExponentialWitness ℕ ℕ).uncurry_transpose f

theorem pair_specific_eta (g : ℕ ⟶ (ℕ → ℕ)) :
    (typeExponentialWitness ℕ ℕ).transpose ((typeExponentialWitness ℕ ℕ).uncurry g) = g :=
  (typeExponentialWitness ℕ ℕ).transpose_uncurry g

/-- The retained source name exposes the native representability interface. -/
example : (typeExponentialWitness ℕ ℕ).evaluationPresheaf.RepresentableBy (ℕ → ℕ) :=
  (typeExponentialWitness ℕ ℕ).toRepresentableBy

theorem infinite_pair :
    indexedPair (Types.productLimitCone (fun _ : ℕ => Bool)).isLimit
      (fun i => ↾fun n : ℕ => i == n) 3 3 = true := rfl

theorem product_iso_on_points :
    (limitIso (Types.binaryProductLimit ℕ Bool) (Types.binaryProductLimit ℕ Bool)).hom
      (7, true) = (7, true) := rfl

section Singleton

variable {C : Type} [Category C]

/-- A singleton product is an actual limit in every category. -/
def singletonFan (X : C) : Fan (fun _ : PUnit.{1} => X) := Fan.mk X (fun _ => 𝟙 X)

def singletonIsLimit (X : C) : IsLimit (singletonFan X) :=
  Fan.IsLimit.mk _ (fun s => s.proj PUnit.unit)
    (fun s i => by cases i; simp [singletonFan, Category.comp_id])
    (fun s f hf => (Category.comp_id f).symm.trans (hf PUnit.unit))

end Singleton

open Tests.ViCAR.Cat

def counterPoint : counters.QuotientCat := ⟨PUnit.unit⟩

def counterCone : Fan (fun _ : PUnit.{1} => counterPoint) :=
  Fan.mk counterPoint (fun _ => counters.quotientMap (3, 10))

theorem counter_limit_factor_semantics :
    counters.Rel (rawLimitFactor counters (singletonIsLimit counterPoint) counterCone) (3, 10) := by
  apply (counters.quotientMap_eq_iff _ _).1
  rw [rawLimitFactor_class]
  rfl

theorem counter_limit_factor_unique (f : counters.Hom PUnit.unit PUnit.unit)
    (hf : ∀ i : Discrete PUnit.{1},
      counters.Rel (counters.comp f
        (Quotient.out ((singletonFan counterPoint).π.app i)))
        (Quotient.out (counterCone.π.app i))) :
    counters.Rel f (rawLimitFactor counters (singletonIsLimit counterPoint) counterCone) :=
  rawLimitFactor_unique counters (singletonIsLimit counterPoint) counterCone f hf

end Tests.ViCAR.Universal
