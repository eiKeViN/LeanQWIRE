/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VyZX.CoreRules.SwapRules
public import Mathlib.Tactic

/-! # Width growth of source routing families

The laws describe exact diagrams built from the primitive swap and explicit
parallel wires. Their finite forward-map equations preserve every boundary index.
-/

@[expose] public section
namespace VyZX

theorem finRotate_castSucc {n : Nat} (i : Fin n) :
    finRotate (n + 1) i.castSucc = i.succ := by
  apply Fin.ext
  rw [coe_finRotate_of_ne_last (Fin.castSucc_ne_last i)]
  rfl

@[simp] theorem tailPermutation_inv {n : Nat} (e : Equiv.Perm (Fin n)) :
    tailPermutation e⁻¹ = (tailPermutation e)⁻¹ := rfl

theorem finRotate_grow_left (n : Nat) :
    finRotate (n + 2) = Equiv.swap (0 : Fin (n + 2)) 1 * tailPermutation (finRotate (n + 1)) := by
  apply Equiv.ext
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · simp only [Equiv.Perm.mul_apply, tailPermutation_succ, finRotate_last,
        Fin.succ_zero_eq_one, Equiv.swap_apply_right]
      exact finRotate_last
    · rw [Equiv.Perm.mul_apply, tailPermutation_succ,
        finRotate_castSucc]
      rw [Equiv.swap_apply_of_ne_of_ne]
      · apply Fin.ext
        rw [coe_finRotate_of_ne_last]
        · rfl
        · intro h
          have := congrArg Fin.val h
          simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_last] at this
          omega
      · intro h
        have := congrArg Fin.val h
        simp at this
      · intro h
        have := congrArg Fin.val h
        simp at this

/-- Extend a permutation under a fixed final spectator wire. -/
def initPermutation {n : Nat} (e : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) :=
  sumPermutation e 1

@[simp] theorem initPermutation_castSucc {n : Nat} (e : Equiv.Perm (Fin n)) (i : Fin n) :
    initPermutation e i.castSucc = (e i).castSucc :=
  sumPermutation_castAdd e 1 i

@[simp] theorem initPermutation_last {n : Nat} (e : Equiv.Perm (Fin n)) :
    initPermutation e (Fin.last n) = Fin.last n := by
  change sumPermutation e 1 (Fin.last n) = Fin.last n
  rw [show Fin.last n = (0 : Fin 1).natAdd n by apply Fin.ext; simp]
  simp

@[simp] theorem initPermutation_inv {n : Nat} (e : Equiv.Perm (Fin n)) :
    initPermutation e⁻¹ = (initPermutation e)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  simp only [initPermutation, ← sumPermutation_mul, inv_mul_cancel, mul_one,
    sumPermutation_one]

/-- Exchange the final adjacent pair, retaining the first n spectator wires. -/
def lastSwapPermutation (n : Nat) : Equiv.Perm (Fin (n + 2)) :=
  Equiv.swap ⟨n, by omega⟩ (Fin.last (n + 1))

@[simp] theorem lastSwapPermutation_inv (n : Nat) :
    (lastSwapPermutation n)⁻¹ = lastSwapPermutation n := rfl

theorem finRotate_grow_right (n : Nat) :
    finRotate (n + 2) = initPermutation (finRotate (n + 1)) * lastSwapPermutation n := by
  apply Equiv.ext
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [finRotate_last, Equiv.Perm.mul_apply]
    simp only [lastSwapPermutation, Equiv.swap_apply_right]
    change 0 = initPermutation (finRotate (n + 1)) (Fin.last n).castSucc
    simp
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · rw [finRotate_castSucc, Equiv.Perm.mul_apply]
      change (Fin.last n).succ =
        initPermutation (finRotate (n + 1))
          (Equiv.swap (Fin.last n).castSucc (Fin.last (n + 1)) (Fin.last n).castSucc)
      simp
    · rw [finRotate_castSucc, Equiv.Perm.mul_apply]
      change j.castSucc.succ = initPermutation (finRotate (n + 1))
        (Equiv.swap ⟨n, by omega⟩ (Fin.last (n + 1)) j.castSucc.castSucc)
      rw [Equiv.swap_apply_of_ne_of_ne]
      · rw [initPermutation_castSucc, finRotate_castSucc]
        apply Fin.ext
        rfl
      · intro h
        have := congrArg Fin.val h
        simp only [Fin.val_castSucc] at this
        omega
      · exact Fin.castSucc_ne_last _

theorem finReverse_grow (n : Nat) :
    (Fin.revPerm : Equiv.Perm (Fin (n + 1))) =
      tailPermutation (Fin.revPerm : Equiv.Perm (Fin n)) * finRotate (n + 1) := by
  apply Equiv.ext
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [Fin.revPerm]
  · rw [Equiv.Perm.mul_apply, finRotate_castSucc, tailPermutation_succ]
    change j.castSucc.rev = (j.rev).succ
    apply Fin.ext
    simp only [Fin.val_rev, Fin.val_castSucc, Fin.val_succ]
    omega

theorem outerSwapPermutation_grow (n : Nat) :
    outerSwapPermutation (n + 3) =
      Equiv.swap (0 : Fin (n + 3)) 1 * tailPermutation (outerSwapPermutation (n + 2)) *
        Equiv.swap (0 : Fin (n + 3)) 1 := by
  simpa only [outerSwapPermutation, Fin.succ_last] using
    (headSwap_conjugation (n := n + 1) (Fin.last (n + 1)) (by
      intro h
      have := congrArg Fin.val h
      simp at this)).symm

theorem ZX.denote_initStack {n : Nat} (d : ZX n n) (e : Equiv.Perm (Fin n))
    (hd : d.denote = wirePermutationMatrix e) :
    (d.stack wire).denote = wirePermutationMatrix (initPermutation e) := by
  rw [denote_stack, hd, denote_wire, ← wirePermutationMatrix_one 1,
    tensor_wirePermutationMatrix]
  rfl

theorem ZX.denote_lastSwap (n : Nat) :
    ((wires n).stack swap).denote = wirePermutationMatrix (lastSwapPermutation n) := by
  rw [denote_stack, denote_wires]
  change tensor 1 (wirePermutationMatrix (Equiv.swap (0 : Fin 2) 1)) = _
  rw [← wirePermutationMatrix_one n, tensor_wirePermutationMatrix, sumPermutation_swap_right]
  congr 1

/-- Grow the leading adjacent exchange and move the remaining head wire through the tail. -/
theorem ZX.topToBottom_grow_left (n : Nat) :
    (topToBottom (n + 2)).denote =
      ((headSwap n).compose (topToBottom (n + 1)).liftTail).denote := by
  rw [denote_compose, denote_headSwap,
    denote_liftTail _ _ (denote_topToBottom (n + 1)), denote_topToBottom,
    ← wirePermutationMatrix_mul]
  congr 1
  have h := congrArg Inv.inv (finRotate_grow_left n)
  simpa only [mul_inv_rev, Equiv.swap_inv, ← tailPermutation_inv] using h

/-- The equivalent source growth rule at the final adjacent pair. -/
theorem ZX.topToBottom_grow_right (n : Nat) :
    (topToBottom (n + 2)).denote =
      (((topToBottom (n + 1)).stack wire).compose ((wires n).stack swap)).denote := by
  rw [denote_compose, denote_lastSwap,
    denote_initStack _ _ (denote_topToBottom (n + 1)), denote_topToBottom,
    ← wirePermutationMatrix_mul]
  congr 1
  have h := congrArg Inv.inv (finRotate_grow_right n)
  simpa only [mul_inv_rev, lastSwapPermutation_inv, ← initPermutation_inv] using h

theorem ZX.bottomToTop_grow_right (n : Nat) :
    (bottomToTop (n + 2)).denote =
      ((bottomToTop (n + 1)).liftTail.compose (headSwap n)).denote := by
  rw [denote_compose, denote_headSwap,
    denote_liftTail _ _ (denote_bottomToTop (n + 1)), denote_bottomToTop,
    ← wirePermutationMatrix_mul, finRotate_grow_left]

theorem ZX.bottomToTop_grow_left (n : Nat) :
    (bottomToTop (n + 2)).denote =
      (((wires n).stack swap).compose ((bottomToTop (n + 1)).stack wire)).denote := by
  rw [denote_compose, denote_lastSwap,
    denote_initStack _ _ (denote_bottomToTop (n + 1)), denote_bottomToTop,
    ← wirePermutationMatrix_mul, finRotate_grow_right]

/-- Exchange the outer endpoints by conjugating the smaller exchange by a head swap. -/
theorem ZX.outerSwap_grow (n : Nat) :
    (outerSwap (n + 3)).denote =
      (((headSwap (n + 1)).compose (outerSwap (n + 2)).liftTail).compose
        (headSwap (n + 1))).denote := by
  simp only [denote_compose, denote_headSwap,
    denote_liftTail _ _ (denote_outerSwap (n + 2)), denote_outerSwap,
    ← wirePermutationMatrix_mul]
  rw [outerSwapPermutation_grow]
  simp only [mul_assoc]

/-- Reversal grows by moving the final wire to the head, then reversing the remaining tail. -/
theorem ZX.reverseWires_grow_left (n : Nat) :
    (reverseWires (n + 1)).denote =
      ((bottomToTop (n + 1)).compose (reverseWires n).liftTail).denote := by
  rw [denote_compose, denote_liftTail _ _ (denote_reverseWires n),
    denote_bottomToTop, denote_reverseWires, ← wirePermutationMatrix_mul, finReverse_grow]

/-- The inverse construction gives the same exact reversal, including the empty tail. -/
theorem ZX.reverseWires_grow_right (n : Nat) :
    (reverseWires (n + 1)).denote =
      ((reverseWires n).liftTail.compose (topToBottom (n + 1))).denote := by
  rw [denote_compose, denote_liftTail _ _ (denote_reverseWires n),
    denote_topToBottom, denote_reverseWires, ← wirePermutationMatrix_mul]
  congr 1
  have h := congrArg Inv.inv (finReverse_grow n)
  have hinv (m : Nat) : (Fin.revPerm : Equiv.Perm (Fin m))⁻¹ = Fin.revPerm := rfl
  simpa only [mul_inv_rev, ← tailPermutation_inv, hinv] using h

end VyZX
