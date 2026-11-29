/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.GroupTheory.Perm.Sign

/-! # Executable endpoint witnesses for finite wire permutations

Mathlib's `Equiv.Perm.swapFactors` retains a list of permutations.  Diagram synthesis
needs each swap's two wire indices as data.  This specialization of its support
elimination algorithm retains those endpoints and the same product certificate.
-/

@[expose] public section

namespace VyZX
open Equiv

/-- Endpoint word, with group multiplication order (the final factor acts first). -/
abbrev SwapWord (n : Nat) := List (Fin n × Fin n)

/-- The forward wire permutation represented by an endpoint word. -/
def SwapWord.permutation {n : Nat} (word : SwapWord n) : Equiv.Perm (Fin n) :=
  (word.map fun pair => Equiv.swap pair.1 pair.2).prod

@[simp] theorem SwapWord.permutation_nil (n : Nat) :
    permutation ([] : SwapWord n) = 1 := rfl

@[simp] theorem SwapWord.permutation_cons {n : Nat} (a b : Fin n) (word : SwapWord n) :
    permutation ((a, b) :: word) = Equiv.swap a b * permutation word := rfl

/-- Remove one known support coordinate at each recursive step, retaining endpoints. -/
def factorAux {n : Nat} :
    (positions : List (Fin n)) → (e : Equiv.Perm (Fin n)) →
      (∀ {x}, e x ≠ x → x ∈ positions) →
      {word : SwapWord n // word.permutation = e}
  | [], e, h => ⟨[], Equiv.ext fun x => by
      change x = e x
      exact (Classical.not_not.1 (mt h List.not_mem_nil)).symm⟩
  | x :: positions, e, h =>
    if hfx : x = e x then
      factorAux positions e fun {y} hy =>
        List.mem_of_ne_of_mem (fun hxy : y = x => by simp [hxy, hfx.symm] at hy) (h hy)
    else
      let rest := factorAux positions (Equiv.swap x (e x) * e) fun {y} hy =>
        have hs : e y ≠ y ∧ y ≠ x := Equiv.Perm.ne_and_ne_of_swap_mul_apply_ne_self hy
        List.mem_of_ne_of_mem hs.2 (h hs.1)
      ⟨(x, e x) :: rest.1, by
        rw [SwapWord.permutation_cons, rest.2, ← mul_assoc]
        simp⟩

/-- Concrete finite permutation synthesis into endpoint swaps, including width zero. -/
def factorPermutation {n : Nat} (e : Equiv.Perm (Fin n)) : SwapWord n :=
  (factorAux (List.finRange n) e fun {_} _ => List.mem_finRange _).val

/-- Every computed endpoint list denotes the requested forward wire permutation. -/
theorem factorPermutation_correct {n : Nat} (e : Equiv.Perm (Fin n)) :
    (factorPermutation e).permutation = e :=
  (factorAux (List.finRange n) e fun {_} _ => List.mem_finRange _).property

/-- Extend a wire permutation by a fixed leading wire. -/
def tailPermutation {n : Nat} (e : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) where
  toFun := Fin.cases 0 (fun q => (e q).succ)
  invFun := Fin.cases 0 (fun q => (e.symm q).succ)
  left_inv q := by
    refine Fin.cases ?_ (fun i => ?_) q <;> simp
  right_inv q := by
    refine Fin.cases ?_ (fun i => ?_) q <;> simp

@[simp] theorem tailPermutation_zero {n : Nat} (e : Equiv.Perm (Fin n)) :
    tailPermutation e 0 = 0 := rfl

@[simp] theorem tailPermutation_succ {n : Nat} (e : Equiv.Perm (Fin n)) (q : Fin n) :
    tailPermutation e q.succ = (e q).succ := rfl

@[simp] theorem tailPermutation_one (n : Nat) :
    tailPermutation (1 : Equiv.Perm (Fin n)) = 1 := by
  ext q
  refine Fin.cases ?_ (fun i => ?_) q <;> simp

@[simp] theorem tailPermutation_mul {n : Nat} (e f : Equiv.Perm (Fin n)) :
    tailPermutation (e * f) = tailPermutation e * tailPermutation f := by
  ext q
  refine Fin.cases ?_ (fun i => ?_) q <;> simp

@[simp] theorem tailPermutation_swap {n : Nat} (i j : Fin n) :
    tailPermutation (Equiv.swap i j) = Equiv.swap i.succ j.succ := by
  apply Equiv.ext
  intro q
  refine Fin.cases ?_ (fun k => ?_) q
  · change (0 : Fin (n + 1)) = Equiv.swap i.succ j.succ 0
    rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero i).symm (Fin.succ_ne_zero j).symm]
  · change (Equiv.swap i j k).succ = Equiv.swap i.succ j.succ k.succ
    exact Function.Injective.map_swap (Fin.succ_injective n) i j k

/-- Bring a target wire next to the head, exchange them, and restore the routing. -/
theorem tailSwap_conjugation {n : Nat} (j : Fin (n + 1)) :
    tailPermutation (Equiv.swap 0 j) * Equiv.swap (0 : Fin (n + 2)) (0 : Fin (n + 1)).succ *
      tailPermutation (Equiv.swap 0 j) = Equiv.swap 0 j.succ := by
  rw [Equiv.mul_swap_eq_swap_mul]
  simp only [tailPermutation_zero, tailPermutation_succ, Equiv.swap_apply_left]
  rw [mul_assoc, ← tailPermutation_mul]
  simp

/-- Conjugating one tail swap by the head swap gives a nonadjacent head swap. -/
theorem headSwap_conjugation {n : Nat} (j : Fin (n + 1)) (hj : j ≠ 0) :
    Equiv.swap (0 : Fin (n + 2)) 1 * tailPermutation (Equiv.swap 0 j) *
      Equiv.swap 0 1 = Equiv.swap 0 j.succ := by
  rw [tailPermutation_swap]
  have h1 : j.succ ≠ (1 : Fin (n + 2)) := by
    intro h
    apply hj
    exact Fin.succ_injective (n + 1) (by simpa using h)
  simpa only [Equiv.swap_comm, Fin.succ_zero_eq_one] using
    (Equiv.swap_mul_swap_mul_swap h1 (Fin.succ_ne_zero j))

end VyZX
