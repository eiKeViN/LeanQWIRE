/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VyZX.Permutations.Synthesis

/-! # Rectangular block swaps and naturality

Block swaps are compiled into the original ZX generators. The naturality theorem
applies to arbitrary rectangular linear diagrams, including zero-width blocks.
-/
@[expose] public section
namespace VyZX
open SQIR

/-- Forward action of a wire equivalence on Boolean assignments. -/
def wireRegister {n m : Nat} (e : Fin n ≃ Fin m) : Register n ≃ Register m :=
  Equiv.arrowCongr e (Equiv.refl Bool)

/-- A possibly differently typed boundary permutation, retaining every amplitude. -/
def wireEquivalenceMatrix {n m : Nat} (e : Fin n ≃ Fin m) : Operator n m :=
  fun y x => if (wireRegister e).symm y = x then 1 else 0

theorem wireEquivalenceMatrix_mul {n m k : Nat} (e : Fin n ≃ Fin m) (A : Operator k n) :
    wireEquivalenceMatrix e * A = A.submatrix (wireRegister e).symm id := by
  ext y x
  simp [Matrix.mul_apply, wireEquivalenceMatrix, ite_mul]

theorem mul_wireEquivalenceMatrix {n m k : Nat} (e : Fin n ≃ Fin m) (A : Operator m k) :
    A * wireEquivalenceMatrix e = A.submatrix id (wireRegister e) := by
  ext y x
  simp [Matrix.mul_apply, wireEquivalenceMatrix, mul_ite, Equiv.symm_apply_eq]

@[simp] theorem wireEquivalenceMatrix_refl (n : Nat) :
    wireEquivalenceMatrix (Equiv.refl (Fin n)) = 1 := rfl

/-- Boundary wire order for swapping two contiguous blocks. -/
def blockPermutation (p q : Nat) : Equiv.Perm (Fin (p + q)) :=
  (finAddFlip : Fin (p + q) ≃ Fin (q + p)).trans (finCongr (Nat.add_comm p q)).symm

/-- Swap two contiguous blocks, lowering the requested finite permutation to base diagrams. -/
def ZX.blockSwap (p q : Nat) : ZX (p + q) (q + p) :=
  (ZX.ofPermutation (blockPermutation p q)).cast rfl (Nat.add_comm p q)

/-- The generated block-swap graph has precisely its boundary wire-equivalence matrix. -/
theorem ZX.denote_blockSwap (p q : Nat) :
    (blockSwap p q).denote =
      wireEquivalenceMatrix (finAddFlip : Fin (p + q) ≃ Fin (q + p)) := by
  rw [blockSwap, denote_cast, denote_ofPermutation]
  ext y x
  simp only [Matrix.submatrix_apply, wirePermutationMatrix_apply, wireEquivalenceMatrix]
  have h : (fun i => registerCast (Nat.add_comm p q) y (blockPermutation p q i)) =
      (wireRegister (finAddFlip : Fin (p + q) ≃ Fin (q + p))).symm y := by
    funext i
    simp [registerCast_apply, blockPermutation, wireRegister]
  simp only [registerCast_rfl, Equiv.refl_apply, h]

theorem splitAdd_pullback_flip {p q : Nat} (y : Register (q + p)) :
    Register.splitAdd p q ((wireRegister (finAddFlip : Fin (p + q) ≃ Fin (q + p))).symm y) =
      ((Register.splitAdd q p y).2, (Register.splitAdd q p y).1) := by
  apply Prod.ext <;> funext i <;>
    simp [splitAdd_fst_apply, splitAdd_snd_apply, wireRegister]

theorem splitAdd_forward_flip {p q : Nat} (x : Register (p + q)) :
    Register.splitAdd q p (wireRegister (finAddFlip : Fin (p + q) ≃ Fin (q + p)) x) =
      ((Register.splitAdd p q x).2, (Register.splitAdd p q x).1) := by
  have h : (finAddFlip : Fin (p + q) ≃ Fin (q + p)).symm =
      (finAddFlip : Fin (q + p) ≃ Fin (p + q)) := by
    apply Equiv.ext
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
      simp [finAddFlip]
  apply Prod.ext <;> funext i <;>
    simp [splitAdd_fst_apply, splitAdd_snd_apply, wireRegister, h]

/-- Naturality includes arbitrary rectangular maps and spectator-free/empty blocks. -/
theorem blockSwap_naturality {n m p q : Nat} (A : Operator n m) (B : Operator p q) :
    wireEquivalenceMatrix (finAddFlip : Fin (m + q) ≃ Fin (q + m)) * tensor A B =
      tensor B A * wireEquivalenceMatrix (finAddFlip : Fin (n + p) ≃ Fin (p + n)) := by
  rw [wireEquivalenceMatrix_mul, mul_wireEquivalenceMatrix]
  ext y x
  simp only [Matrix.submatrix_apply, id_eq, tensor_apply,
    splitAdd_pullback_flip, splitAdd_forward_flip]
  exact mul_comm _ _

/-- The diagrammatic block swap commutes past any two diagrams, retaining exact scalars. -/
theorem ZX.blockSwap_natural {n m p q : Nat} (d : ZX n m) (e : ZX p q) :
    ((d.stack e).compose (blockSwap m q)).denote =
      ((blockSwap n p).compose (e.stack d)).denote := by
  simp only [denote_compose, denote_stack, denote_blockSwap]
  exact blockSwap_naturality d.denote e.denote

/-- Swap outer contiguous blocks while retaining the middle block's internal order. -/
def ZX.gapSwap (p m q : Nat) : ZX (p + m + q) (q + m + p) :=
  ((blockSwap (p + m) q).compose ((wires q).stack (blockSwap p m))).cast
    rfl (Nat.add_assoc q m p).symm

/-- Exchange the two middle blocks in a four-block register. -/
def ZX.middleSwap (a b c d : Nat) : ZX (a + b + (c + d)) (a + c + (b + d)) :=
  (((wires a).stack (blockSwap b c)).stack (wires d)).cast
    (by omega) (by omega)

end VyZX
