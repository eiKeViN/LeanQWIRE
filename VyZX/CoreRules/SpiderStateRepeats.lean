/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VyZX.CoreRules.StateRules

/-! # Independent block entries of repeated diagram states -/
@[expose] public section
namespace VyZX
open SQIR
open scoped Matrix BigOperators
set_option backward.isDefEq.respectTransparency false

/-- The i-th contiguous block of a repeated register. -/
def registerBlock {k n : Nat} (x : Register (k * n)) (i : Fin k) : Register n :=
  fun j => x (finProdFinEquiv (i, j))

private theorem registerBlock_head {k n : Nat} (x : Register ((k + 1) * n)) :
    (Register.splitAdd n (k * n) (registerCast (repeatWidth k n) x)).1 =
      registerBlock x 0 := by
  funext j
  simp only [splitAdd_fst_apply, registerCast_apply, registerBlock]
  congr 1

private theorem registerBlock_tail {k n : Nat} (x : Register ((k + 1) * n))
    (i : Fin k) :
    registerBlock (Register.splitAdd n (k * n)
      (registerCast (repeatWidth k n) x)).2 i = registerBlock x i.succ := by
  funext j
  simp only [registerBlock, splitAdd_snd_apply, registerCast_apply]
  congr 1
  apply Fin.ext
  simp [finProdFinEquiv, Nat.mul_add, Nat.add_comm, Nat.add_left_comm]

/-- A repeated rectangular operator is the product of its independent block entries. -/
theorem tensorPowerRect_apply_blocks {n m : Nat} (A : Operator n m) (k : Nat)
    (y : Register (k * m)) (x : Register (k * n)) :
    tensorPowerRect A k y x =
      ∏ i : Fin k, A (registerBlock y i) (registerBlock x i) := by
  induction k with
  | zero => simp [tensorPowerRect]
  | succ k ih =>
      simp only [tensorPowerRect, Matrix.submatrix_apply, tensor_apply, ih,
        Fin.prod_univ_succ, registerBlock_head, registerBlock_tail]

namespace ZX

/-- Repeat a one-output state while exposing the source's simplified boundaries. -/
def repeatState (d : ZX 0 1) (n : Nat) : ZX 0 n :=
  (d.nStack n).cast (Nat.mul_zero n) (Nat.mul_one n)

theorem denote_repeatState (d : ZX 0 1) (n : Nat) (y : Register n) (x : Register 0) :
    (repeatState d n).denote y x =
      ∏ i : Fin n, d.denote (constant 1 (y i)) (constant 0 false) := by
  simp only [repeatState, denote_cast, Matrix.submatrix_apply, denote_nStack,
    tensorPowerRect_apply_blocks]
  apply Finset.prod_congr rfl
  intro i hi
  congr 1
  · funext j
    fin_cases j
    simp [registerBlock, registerCast_apply, constant, finProdFinEquiv]
  · exact Subsingleton.elim _ _

theorem stateBit_nStack (b : Bool) (n : Nat) :
    Exact (repeatState (stateBit b) n) (basisState (constant n b)) := by
  ext y x
  rw [denote_repeatState, denote_basisState]
  simp only [denote_stateBit]
  change (∏ i : Fin n, if y i = b then (1 : ℂ) else 0) =
    if y = constant n b then 1 else 0
  by_cases h : y = constant n b
  · subst y
    simp [constant]
  · rw [ite_eq_right h]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simpa [constant] using hi)

end ZX
end VyZX
