/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.UnitarySem.Register
public import SQIR.Syntax.RegisterSplit
public import ForMathlib.LinearAlgebra.Matrix.LocalUnitary
public import VyZX.CoreData.Tensor

/-! # Forward wire permutations on Boolean computational bases

Wire permutations send the old wire `q` to `e q`. Consequently the output assignment at
`q` reads the input at `e.symm q`. This is the forward convention of existing SQIR,
and the inverse of the pullback-index convention used by the Coq source.
-/

@[expose] public section
namespace VyZX
open SQIR

/-- Exact matrix of a forward permutation of the physical wire positions. -/
def wirePermutationMatrix {n : Nat} (e : Equiv.Perm (Fin n)) :
    Matrix (Register n) (Register n) ℂ :=
  (Matrix.unitaryPerm (Register.relabel e)).val

@[simp] theorem wirePermutationMatrix_apply {n : Nat} (e : Equiv.Perm (Fin n))
    (x y : Register n) :
    wirePermutationMatrix e x y = if (fun q => x (e q)) = y then 1 else 0 := rfl

@[simp] theorem relabel_one (n : Nat) : Register.relabel (1 : Equiv.Perm (Fin n)) = 1 := rfl

@[simp] theorem relabel_mul {n : Nat} (e f : Equiv.Perm (Fin n)) :
    Register.relabel (e * f) = Register.relabel e * Register.relabel f := rfl

@[simp] theorem relabel_inv {n : Nat} (e : Equiv.Perm (Fin n)) :
    Register.relabel e⁻¹ = (Register.relabel e)⁻¹ := rfl

@[simp] theorem wirePermutationMatrix_one (n : Nat) :
    wirePermutationMatrix (1 : Equiv.Perm (Fin n)) = 1 := by
  simp [wirePermutationMatrix]

/-- Multiplication is forward composition; later wire maps multiply on the left. -/
theorem wirePermutationMatrix_mul {n : Nat} (e f : Equiv.Perm (Fin n)) :
    wirePermutationMatrix (e * f) = wirePermutationMatrix e * wirePermutationMatrix f := by
  simp only [wirePermutationMatrix, relabel_mul, Matrix.unitaryPerm_mul,
    Matrix.UnitaryGroup.mul_val]

/-- Stack two finite wire permutations in contiguous blocks. -/
def sumPermutation {m n : Nat} (e : Equiv.Perm (Fin m)) (f : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (m + n)) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr e f).trans finSumFinEquiv)

/-- Relabel a finite wire permutation across an arithmetic width equality. -/
def castPermutation {n m : Nat} (h : n = m) (e : Equiv.Perm (Fin n)) : Equiv.Perm (Fin m) :=
  (finCongr h).symm.trans (e.trans (finCongr h))

@[simp] theorem castPermutation_rfl {n : Nat} (e : Equiv.Perm (Fin n)) :
    castPermutation rfl e = e := by ext q; rfl

@[simp] theorem castPermutation_swap {n m : Nat} (h : n = m) (i j : Fin n) :
    castPermutation h (Equiv.swap i j) = Equiv.swap (Fin.cast h i) (Fin.cast h j) := by
  subst m
  rfl

@[simp] theorem sumPermutation_castAdd {m n : Nat} (e : Equiv.Perm (Fin m))
    (f : Equiv.Perm (Fin n)) (i : Fin m) :
    sumPermutation e f (i.castAdd n) = (e i).castAdd n := by
  simp [sumPermutation]

@[simp] theorem sumPermutation_natAdd {m n : Nat} (e : Equiv.Perm (Fin m))
    (f : Equiv.Perm (Fin n)) (i : Fin n) :
    sumPermutation e f (i.natAdd m) = (f i).natAdd m := by
  simp [sumPermutation]

@[simp] theorem sumPermutation_one (m n : Nat) :
    sumPermutation (1 : Equiv.Perm (Fin m)) (1 : Equiv.Perm (Fin n)) = 1 := by
  ext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp

@[simp] theorem sumPermutation_mul {m n : Nat}
    (e e' : Equiv.Perm (Fin m)) (f f' : Equiv.Perm (Fin n)) :
    sumPermutation (e * e') (f * f') = sumPermutation e f * sumPermutation e' f' := by
  ext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp

@[simp] theorem sumPermutation_swap_left {m n : Nat} (i j : Fin m) :
    sumPermutation (Equiv.swap i j) (1 : Equiv.Perm (Fin n)) =
      Equiv.swap (i.castAdd n) (j.castAdd n) := by
  apply Equiv.ext
  intro q
  refine Fin.addCases (fun k => ?_) (fun k => ?_) q
  · simpa using Function.Injective.map_swap (Fin.castAdd_injective m n) i j k
  · simp only [sumPermutation_natAdd, Equiv.Perm.one_apply]
    symm
    apply Equiv.swap_apply_of_ne_of_ne <;> intro h <;> have := congrArg Fin.val h <;>
      simp only [Fin.val_castAdd, Fin.val_natAdd] at this <;> omega

@[simp] theorem sumPermutation_swap_right {m n : Nat} (i j : Fin n) :
    sumPermutation (1 : Equiv.Perm (Fin m)) (Equiv.swap i j) =
      Equiv.swap (i.natAdd m) (j.natAdd m) := by
  apply Equiv.ext
  intro q
  refine Fin.addCases (fun k => ?_) (fun k => ?_) q
  · simp only [sumPermutation_castAdd, Equiv.Perm.one_apply]
    symm
    apply Equiv.swap_apply_of_ne_of_ne <;> intro h <;> have := congrArg Fin.val h <;>
      simp only [Fin.val_castAdd, Fin.val_natAdd] at this <;> omega
  · simpa using Function.Injective.map_swap (Fin.natAdd_injective n m) i j k

@[simp] theorem splitAdd_fst_apply {m n : Nat} (x : Register (m + n)) (i : Fin m) :
    (Register.splitAdd m n x).1 i = x (i.castAdd n) := rfl

@[simp] theorem splitAdd_snd_apply {m n : Nat} (x : Register (m + n)) (i : Fin n) :
    (Register.splitAdd m n x).2 i = x (i.natAdd m) := rfl

/-- Pulling a register assignment back along a block permutation splits componentwise. -/
theorem splitAdd_pullback_sumPermutation {m n : Nat}
    (e : Equiv.Perm (Fin m)) (f : Equiv.Perm (Fin n)) (x : Register (m + n)) :
    Register.splitAdd m n (fun q => x (sumPermutation e f q)) =
      ((fun q => (Register.splitAdd m n x).1 (e q)),
       (fun q => (Register.splitAdd m n x).2 (f q))) := by
  apply Prod.ext <;> funext q <;> simp

/-- The exact tensor of two wire permutations is their contiguous block permutation. -/
theorem tensor_wirePermutationMatrix {m n : Nat}
    (e : Equiv.Perm (Fin m)) (f : Equiv.Perm (Fin n)) :
    tensor (wirePermutationMatrix e) (wirePermutationMatrix f) =
      wirePermutationMatrix (sumPermutation e f) := by
  ext x y
  rw [tensor_apply]
  simp only [wirePermutationMatrix_apply]
  have h : (fun q => x (sumPermutation e f q)) = y ↔
      (fun q => (Register.splitAdd m n x).1 (e q)) = (Register.splitAdd m n y).1 ∧
      (fun q => (Register.splitAdd m n x).2 (f q)) = (Register.splitAdd m n y).2 := by
    rw [← (Register.splitAdd m n).injective.eq_iff, splitAdd_pullback_sumPermutation]
    exact Prod.ext_iff
  simp only [h]
  split_ifs <;> simp_all

end VyZX
