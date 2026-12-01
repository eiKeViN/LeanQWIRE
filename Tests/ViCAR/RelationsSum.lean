/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ViCAR.Models.RelationsSum

/-!
# Relational sum coherence and product regressions

These cases exercise the two simultaneous tensor choices, a nondeterministic
relation, actual sum braiding, and products over infinite and empty index types.
-/

@[expose] public section

universe u

namespace Tests.ViCAR.RelationsSum

open CategoryTheory CategoryTheory.Limits _root_.ViCAR _root_.ViCAR.Relations
open scoped MonoidalCategory

/-- Cartesian capability is available by ordinary instance search on the sum tag. -/
example : CartesianMonoidalCategory (Relations.{u} .sum) := inferInstance
example : HasFiniteProducts (Relations.{u} .sum) := inferInstance

/-- The public monoidal name denotes the structure inherited from the Cartesian instance. -/
example : (inferInstance : MonoidalCategory (Relations.{u} .sum)) = sumMonoidal := rfl

example (X Y : Relations.{u} .sum) : CartesianMonoidalCategory.fst X Y = sumFst X Y := rfl
example (X Y : Relations.{u} .sum) : CartesianMonoidalCategory.snd X Y = sumSnd X Y := rfl
example {X Y Z : Relations.{u} .sum} (f : X ⟶ Y) (g : X ⟶ Z) :
    CartesianMonoidalCategory.lift f g = sumPair f g := rfl

example {V X Y Z : Relations.{u} .sum} (h : V ⟶ X) (f : X ⟶ Y) (g : X ⟶ Z) :
    h ≫ sumPair f g = sumPair (h ≫ f) (h ≫ g) :=
  CartesianMonoidalCategory.comp_lift h f g

example (X : Relations.{u} .sum) :
    CartesianMonoidalCategory.toUnit X = ofRel (fun _ _ => False) := rfl

abbrev boolObj : Relations .sum := ⟨Bool⟩
abbrev natObj : Relations .sum := ⟨Nat⟩

/-- Both outputs are possible for every input; no function graph assumption is used. -/
def nondeterministic : boolObj ⟶ natObj := ofRel fun _ n => n = 0 ∨ n = 1

def falseOutput : boolObj ⟶ boolObj := ofRel fun _ y => y = false

example : holds nondeterministic true 0 := Or.inl rfl
example : holds nondeterministic true 1 := Or.inr rfl
example : ¬ holds nondeterministic true 2 := by
  change ¬ ((2 : Nat) = 0 ∨ 2 = 1)
  decide

/-- The chosen sum really satisfies the categorical product property. -/
example : IsLimit (sumProductFan boolObj natObj) := sumProductIsLimit _ _

/-- The source operations retain the same native projections and arbitrary pairing. -/
example : toRelCat.map (sumFst boolObj natObj) =
    RelCat.sumFst Bool Nat := toRelCat_map_sumFst _ _

example : toRelCat.map (sumPair nondeterministic falseOutput) =
    RelCat.sumPair (toRelCat.map nondeterministic) (toRelCat.map falseOutput) :=
  toRelCat_map_sumPair _ _

example :
    sumPair (X := boolObj) (A := natObj) (B := boolObj) nondeterministic falseOutput ≫
      sumFst natObj boolObj = nondeterministic := sumPair_fst _ _

example :
    sumPair (X := boolObj) (A := natObj) (B := boolObj) nondeterministic falseOutput ≫
      sumSnd natObj boolObj = falseOutput := sumPair_snd _ _

/-- Derived monoidal tensor agrees with the original sum operation on morphisms. -/
example : nondeterministic ⊗ₘ falseOutput = sum nondeterministic falseOutput :=
  sum_tensorHom _ _

/-- The sum tensor carries both possible outputs within the same summand. -/
example : holds (nondeterministic ⊗ₘ falseOutput) (Sum.inl true) (Sum.inl 0) := by
  rw [sum_tensorHom]
  exact Or.inl rfl

example : holds (nondeterministic ⊗ₘ falseOutput) (Sum.inl true) (Sum.inl 1) := by
  rw [sum_tensorHom]
  exact Or.inr rfl

example : ¬ holds (nondeterministic ⊗ₘ falseOutput) (Sum.inl true) (Sum.inr false) := by
  rw [sum_tensorHom]
  exact id

/-- The source symmetry swaps the tags, with the same payload. -/
example : holds (β_ boolObj natObj).hom (Sum.inl true) (Sum.inr true) := by
  rw [sum_braiding]
  rfl

example : ¬ holds (β_ boolObj natObj).hom (Sum.inl true) (Sum.inl 1) := by
  rw [sum_braiding]
  change (Sum.inr true : Nat ⊕ Bool) ≠ Sum.inl 1
  simp

/-- Both monoidal structures coexist through their explicit object tags. -/
example : SymmetricCategory (Relations .product) := inferInstance
example : SymmetricCategory (Relations .sum) := inferInstance

/-- A genuine infinite product uses the dependent sum carrier, not a finite proxy. -/
example : IsLimit (indexedSumFan (fun _ : Nat => boolObj)) := indexedSumIsLimit _

def infiniteFamily (i : Nat) : boolObj ⟶ boolObj := ofRel fun x y =>
  if i % 2 = 0 then x = y else x = !y

example (i : Nat) :
    indexedSumPair (F := fun _ : Nat => boolObj) (X := boolObj) infiniteFamily ≫
      indexedSumProjection (fun _ : Nat => boolObj) i = infiniteFamily i :=
  indexedSumPair_projection _ _

/-- Empty indexed sums form the empty, hence terminal, relation object. -/
example : IsLimit (indexedSumFan (fun _ : Empty => boolObj)) := indexedSumIsLimit _

example : IsEmpty ((indexedSumFan (fun _ : Empty => boolObj)).pt.carrier) :=
  ⟨fun p => Empty.elim p.1⟩

end Tests.ViCAR.RelationsSum
