/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VyZX.Permutations.SynthesisCore

/-! # Exact soundness of finite-wire graph synthesis

The recursive routing of every transposition and the endpoint factorization of an
arbitrary permutation are both connected to the actual Boolean-basis matrices.
-/

@[expose] public section
namespace VyZX

/-- A routed transposition acts on exactly its two chosen positions. -/
theorem ZX.denote_transposition {n : Nat} (i j : Fin n) :
    (ZX.transposition i j).denote = wirePermutationMatrix (Equiv.swap i j) := by
  induction n using Nat.twoStepInduction with
  | zero => exact Fin.elim0 i
  | one =>
    have hi : i = 0 := Subsingleton.elim _ _
    have hj : j = 0 := Subsingleton.elim _ _
    subst i; subst j
    rw [Equiv.swap_self]
    change (ZX.wires 1).denote = wirePermutationMatrix (1 : Equiv.Perm (Fin 1))
    rw [ZX.denote_wires, wirePermutationMatrix_one]
  | more k ih0 ih1 =>
    refine Fin.cases ?_ (fun i' => ?_) i
    · refine Fin.cases ?_ (fun j' => ?_) j
      · rw [ZX.transposition_zero_zero, ZX.denote_wires]
        rw [Equiv.swap_self]
        change 1 = wirePermutationMatrix (1 : Equiv.Perm (Fin (k + 2)))
        rw [wirePermutationMatrix_one]
      · by_cases hj : j' = 0
        · subst j'
          rw [ZX.transposition_zero_succ, ite_eq_left rfl]
          exact ZX.denote_headSwap k
        · rw [ZX.transposition_zero_succ, ite_eq_right hj]
          change (ZX.headSwap k).denote *
            ((ZX.transposition (0 : Fin (k + 1)) j').liftTail.denote * (ZX.headSwap k).denote) = _
          rw [ZX.denote_liftTail _ _ (ih1 0 j'), ZX.denote_headSwap,
            ← wirePermutationMatrix_mul, ← wirePermutationMatrix_mul]
          congr 1
          simpa only [mul_assoc] using headSwap_conjugation j' hj
    · refine Fin.cases ?_ (fun j' => ?_) j
      · by_cases hi : i' = 0
        · subst i'
          rw [ZX.transposition_succ_zero, ite_eq_left rfl, Equiv.swap_comm]
          exact ZX.denote_headSwap k
        · rw [ZX.transposition_succ_zero, ite_eq_right hi]
          change (ZX.headSwap k).denote *
            ((ZX.transposition (0 : Fin (k + 1)) i').liftTail.denote * (ZX.headSwap k).denote) = _
          rw [ZX.denote_liftTail _ _ (ih1 0 i'), ZX.denote_headSwap,
            ← wirePermutationMatrix_mul, ← wirePermutationMatrix_mul]
          rw [Equiv.swap_comm i'.succ 0]
          congr 1
          simpa only [mul_assoc] using headSwap_conjugation i' hi
      · rw [ZX.transposition_succ_succ]
        rw [ZX.denote_liftTail _ _ (ih1 i' j'), tailPermutation_swap]

/-- Concrete graph compilation preserves the full product of a swap word. -/
theorem ZX.denote_ofSwapWord {n : Nat} (word : SwapWord n) :
    (ZX.ofSwapWord word).denote = wirePermutationMatrix word.permutation := by
  induction word with
  | nil => simp [ZX.ofSwapWord]
  | cons pair word ih =>
    rcases pair with ⟨i,j⟩
    simp only [ZX.ofSwapWord, ZX.denote_compose, ZX.denote_transposition, ih,
      SwapWord.permutation_cons, wirePermutationMatrix_mul]

/-- Every finite wire permutation is synthesized into ordinary ZX constructors exactly. -/
theorem ZX.denote_ofPermutation {n : Nat} (e : Equiv.Perm (Fin n)) :
    (ZX.ofPermutation e).denote = wirePermutationMatrix e := by
  rw [ZX.ofPermutation, ZX.denote_ofSwapWord, factorPermutation_correct]

end VyZX
