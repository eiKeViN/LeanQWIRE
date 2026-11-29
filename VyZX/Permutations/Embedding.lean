/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VyZX.CoreRules.Structure
public import VyZX.Permutations.Matrix
public import VyZX.Permutations.Factors

/-! # Embedding permutation diagrams under a fresh leading wire -/
@[expose] public section
namespace VyZX
open SQIR

theorem wirePermutationMatrix_cast {n m : Nat} (h : n = m) (e : Equiv.Perm (Fin n)) :
    (wirePermutationMatrix e).submatrix (registerCast h) (registerCast h) =
      wirePermutationMatrix (castPermutation h e) := by
  subst m
  rfl

/-- Add a fixed leading wire, preserving the order of all existing positions. -/
def ZX.liftTail {n : Nat} (d : ZX n n) : ZX (n + 1) (n + 1) :=
  (ZX.wire.stack d).cast (Nat.add_comm 1 n) (Nat.add_comm 1 n)

theorem cast_sumPermutation_tail {n : Nat} (e : Equiv.Perm (Fin n)) :
    castPermutation (Nat.add_comm 1 n) (sumPermutation (1 : Equiv.Perm (Fin 1)) e) =
      tailPermutation e := by
  apply Equiv.ext
  intro q
  refine Fin.cases ?_ (fun i => ?_) q
  · change Fin.cast (Nat.add_comm 1 n)
      (sumPermutation 1 e (Fin.cast (Nat.add_comm 1 n).symm (0 : Fin (n + 1)))) = 0
    have h : Fin.cast (Nat.add_comm 1 n).symm (0 : Fin (n + 1)) =
        (0 : Fin 1).castAdd n := by apply Fin.ext; rfl
    rw [h, sumPermutation_castAdd]
    apply Fin.ext
    rfl
  · change Fin.cast (Nat.add_comm 1 n)
      (sumPermutation 1 e (Fin.cast (Nat.add_comm 1 n).symm i.succ)) = (e i).succ
    have h : Fin.cast (Nat.add_comm 1 n).symm i.succ = i.natAdd 1 := by
      apply Fin.ext
      simp
      omega
    rw [h, sumPermutation_natAdd]
    apply Fin.ext
    simp

/-- The added leading wire is fixed in the actual matrix semantics. -/
theorem ZX.denote_liftTail {n : Nat} (d : ZX n n) (e : Equiv.Perm (Fin n))
    (hd : d.denote = wirePermutationMatrix e) :
    d.liftTail.denote = wirePermutationMatrix (tailPermutation e) := by
  rw [liftTail, denote_cast]
  change (tensor 1 d.denote).submatrix _ _ = _
  rw [hd, ← wirePermutationMatrix_one 1, tensor_wirePermutationMatrix,
    wirePermutationMatrix_cast, cast_sumPermutation_tail]

/-- Swap the first two wires and retain every later spectator wire. -/
def ZX.headSwap (n : Nat) : ZX (n + 2) (n + 2) :=
  (ZX.swap.stack (ZX.wires n)).cast (Nat.add_comm 2 n) (Nat.add_comm 2 n)

theorem ZX.denote_headSwap (n : Nat) :
    (headSwap n).denote = wirePermutationMatrix (Equiv.swap (0 : Fin (n + 2)) 1) := by
  rw [headSwap, denote_cast]
  change (tensor (wirePermutationMatrix (Equiv.swap (0 : Fin 2) 1))
    (wires n).denote).submatrix _ _ = _
  rw [denote_wires, ← wirePermutationMatrix_one n, tensor_wirePermutationMatrix,
    wirePermutationMatrix_cast, sumPermutation_swap_left, castPermutation_swap]
  congr 1 <;> congr 1 <;> apply Fin.ext <;> rfl

end VyZX
