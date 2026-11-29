/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VyZX.CoreRules.ChoiJamiolkowski
public import VyZX.CoreRules.NestedPairs
public import VyZX.CoreRules.SwapRules
public import VyZX.CoreData.SpiderSemantics

/-! # Spider invariance under routing and compact bending

All equations retain exact amplitudes at arbitrary rectangular and empty boundaries.
Routing is stated for arbitrary wire equivalences and certified structural diagrams,
so the source's individual swap, block and reversal families share one interface.
-/
@[expose] public section
namespace VyZX
open SQIR
open scoped Matrix BigOperators
set_option backward.isDefEq.respectTransparency false

@[simp] theorem wireRegister_constant {n m : Nat} (e : Fin n ≃ Fin m) (b : Bool) :
    wireRegister e (constant n b) = constant m b := rfl

@[simp] theorem wireRegister_symm_constant {n m : Nat} (e : Fin n ≃ Fin m) (b : Bool) :
    (wireRegister e).symm (constant m b) = constant n b := rfl

/-- Arbitrary output wire renaming is absorbed by a green spider. -/
theorem wireEquivalenceMatrix_zSpider {n m o : Nat} (e : Fin m ≃ Fin o) (α : ℝ) :
    wireEquivalenceMatrix e * zSpiderMatrix n m α = zSpiderMatrix n o α := by
  rw [wireEquivalenceMatrix_mul]
  ext y x
  have h (b : Bool) : (wireRegister e).symm y = constant m b ↔ y = constant o b := by
    rw [Equiv.symm_apply_eq, wireRegister_constant]
  simp only [Matrix.submatrix_apply, id_eq, zSpiderMatrix, h]

/-- Arbitrary input wire renaming is absorbed by a green spider. -/
theorem zSpider_wireEquivalenceMatrix {n m o : Nat} (e : Fin n ≃ Fin m) (α : ℝ) :
    zSpiderMatrix m o α * wireEquivalenceMatrix e = zSpiderMatrix n o α := by
  rw [mul_wireEquivalenceMatrix]
  ext y x
  have h (b : Bool) : wireRegister e x = constant m b ↔ x = constant n b := by
    constructor
    · intro h
      simpa only [Equiv.symm_apply_apply, wireRegister_symm_constant] using
        congrArg (wireRegister e).symm h
    · intro h
      rw [h, wireRegister_constant]
  simp only [Matrix.submatrix_apply, id_eq, zSpiderMatrix, h]

theorem hadamards_wireEquivalenceMatrix {n m : Nat} (e : Fin n ≃ Fin m) :
    hadamards m * wireEquivalenceMatrix e = wireEquivalenceMatrix e * hadamards n := by
  have h : n = m := by simpa using Fintype.card_congr e
  subst m
  exact hadamards_perm_commute e

theorem wireEquivalenceMatrix_xSpider {n m o : Nat} (e : Fin m ≃ Fin o) (α : ℝ) :
    wireEquivalenceMatrix e * xSpiderMatrix n m α = xSpiderMatrix n o α := by
  simp only [xSpiderMatrix]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← hadamards_wireEquivalenceMatrix,
    Matrix.mul_assoc (hadamards o), wireEquivalenceMatrix_zSpider]

theorem xSpider_wireEquivalenceMatrix {n m o : Nat} (e : Fin n ≃ Fin m) (α : ℝ) :
    xSpiderMatrix m o α * wireEquivalenceMatrix e = xSpiderMatrix n o α := by
  simp only [xSpiderMatrix]
  rw [Matrix.mul_assoc, hadamards_wireEquivalenceMatrix, ← Matrix.mul_assoc,
    Matrix.mul_assoc (hadamards o) _ (wireEquivalenceMatrix e), zSpider_wireEquivalenceMatrix]

theorem ZX.zSpider_permutation_output {n m o : Nat} (α : ℝ) (d : ZX m o)
    (p : PermutationWitness d) :
    ((zSpider n m α).compose d).denote = (zSpider n o α).denote := by
  rw [denote_compose, p.denote]
  exact wireEquivalenceMatrix_zSpider _ α

theorem ZX.zSpider_permutation_input {n m o : Nat} (α : ℝ) (d : ZX n m)
    (p : PermutationWitness d) :
    (d.compose (zSpider m o α)).denote = (zSpider n o α).denote := by
  rw [denote_compose, p.denote]
  exact zSpider_wireEquivalenceMatrix _ α

theorem ZX.xSpider_permutation_output {n m o : Nat} (α : ℝ) (d : ZX m o)
    (p : PermutationWitness d) :
    ((xSpider n m α).compose d).denote = (xSpider n o α).denote := by
  rw [denote_compose, p.denote]
  exact wireEquivalenceMatrix_xSpider _ α

theorem ZX.xSpider_permutation_input {n m o : Nat} (α : ℝ) (d : ZX n m)
    (p : PermutationWitness d) :
    (d.compose (xSpider m o α)).denote = (xSpider n o α).denote := by
  rw [denote_compose, p.denote]
  exact xSpider_wireEquivalenceMatrix _ α

/-- Compact vectorization simply joins all legs of a green spider. -/
theorem vectorize_zSpider (n m : Nat) (α : ℝ) :
    vectorize (zSpiderMatrix n m α) = zSpiderMatrix 0 (n + m) α := by
  ext y x
  have h (b : Bool) : (Register.splitAdd n m y).2 = constant m b ∧
      (Register.splitAdd n m y).1 = constant n b ↔ y = constant (n + m) b := by
    constructor
    · intro hh
      apply (Register.splitAdd n m).injective
      exact Prod.ext hh.2 hh.1
    · intro hh
      subst y
      exact ⟨rfl, rfl⟩
  simp only [vectorize_apply, zSpiderMatrix, h, eq_iff_true_of_subsingleton, and_true]

theorem vectorize_xSpider (n m : Nat) (α : ℝ) :
    vectorize (xSpiderMatrix n m α) = xSpiderMatrix 0 (n + m) α := by
  rw [xSpiderMatrix, vectorize_hadamards, vectorize_zSpider, xSpiderMatrix,
    hadamards_zero_matrix, Matrix.mul_one]

theorem ZX.zSpider_procToState (n m : Nat) (α : ℝ) :
    (zSpider n m α).procToState.denote = (zSpider 0 (n + m) α).denote := by
  rw [denote_procToState]
  exact vectorize_zSpider n m α

theorem ZX.xSpider_procToState (n m : Nat) (α : ℝ) :
    (xSpider n m α).procToState.denote = (xSpider 0 (n + m) α).denote := by
  rw [denote_procToState]
  exact vectorize_xSpider n m α

theorem ZX.zSpider_stateToProc (n m : Nat) (α : ℝ) :
    (zSpider 0 (n + m) α).stateToProc.denote = (zSpider n m α).denote := by
  rw [denote_stateToProc, denote_zSpider, denote_zSpider,
    ← vectorize_zSpider, unvectorize_vectorize]

theorem ZX.xSpider_stateToProc (n m : Nat) (α : ℝ) :
    (xSpider 0 (n + m) α).stateToProc.denote = (xSpider n m α).denote := by
  rw [denote_stateToProc, denote_xSpider, denote_xSpider,
    ← vectorize_xSpider, unvectorize_vectorize]

end VyZX
