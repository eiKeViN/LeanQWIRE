/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.Examples.QPE.QFT

/-! # Physical bit reversal and the conventional Fourier matrix

Mathlib's finite transposition factorization is compiled to actual three-CNOT SWAPs.
The chosen swap order may differ from the source; its complete permutation matrix is proved.
-/

@[expose] public section
namespace SQIR.Examples.QFT
open scoped BigOperators
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

/-- Reverse coordinate order, independently of any quantum circuit. -/
def reversePositions (n : Nat) : Equiv.Perm (Fin n) where
  toFun := Fin.rev
  invFun := Fin.rev
  left_inv := Fin.rev_rev
  right_inv := Fin.rev_rev

def reverseBits {n : Nat} (x : Register n) : Register n := fun q => x q.rev

theorem value_sum {n : Nat} (x : Register n) :
    value x = ∑ q : Fin n, if x q then 2^(n-1-q.val) else 0 := by
  induction n with
  | zero => simp [value]
  | succ n ih =>
    rw [value, Fin.sum_univ_succ, ih]
    simp only [Fin.val_zero, Nat.add_sub_cancel, Fin.val_succ]
    congr 1
    apply Finset.sum_congr rfl
    intro q _
    congr 2; omega

theorem reverseValue_sum {n : Nat} (x : Register n) :
    reverseValue x = ∑ q : Fin n, if x q then 2^q.val else 0 := by
  induction n with
  | zero => simp [reverseValue]
  | succ n ih =>
    rw [reverseValue, Fin.sum_univ_succ, ih, Finset.mul_sum]
    simp only [Fin.val_zero, pow_zero, Fin.val_succ]
    congr 1
    apply Finset.sum_congr rfl
    intro q _
    cases x q.succ <;> simp [pow_succ]; ring

/-- Coordinate reversal exchanges the two explicit binary encodings. -/
theorem reverseValue_reverse {n : Nat} (x : Register n) : reverseValue (reverseBits x) = value x := by
  rw [reverseValue_sum, value_sum]
  conv_rhs => rw [← Equiv.sum_comp (reversePositions n)]
  apply Finset.sum_congr rfl
  intro q _
  simp only [reverseBits, reversePositions, Equiv.coe_fn_mk, Fin.val_rev]
  congr 2; omega

private theorem relabel_one {n : Nat} :
    Register.relabel (1 : Equiv.Perm (Fin n)) = 1 := by
  ext x q
  rfl

private theorem relabel_mul {n : Nat} (p q : Equiv.Perm (Fin n)) :
    Register.relabel (p*q) = Register.relabel p * Register.relabel q := by
  ext x r
  rfl

/-- Compile a covered coordinate permutation using deterministic, evaluable SWAP operands. -/
noncomputable def permutationNetwork {n : Nat} :
    (qs : List (Fin n)) → (p : Equiv.Perm (Fin n)) →
      (∀ {x}, p x ≠ x → x ∈ qs) → UnitaryProgram n
  | [], _, _ => .skip n
  | q::qs, p, h =>
    if hq : q = p q then
      permutationNetwork qs p (fun {x} hx =>
        List.mem_of_ne_of_mem (fun he : x=q => by simp [he, hq.symm] at hx) (h hx))
    else
      .seq (permutationNetwork qs (Equiv.swap q (p q) * p) (fun {x} hx =>
        List.mem_of_ne_of_mem (Equiv.Perm.ne_and_ne_of_swap_mul_apply_ne_self hx).2
          (h (Equiv.Perm.ne_and_ne_of_swap_mul_apply_ne_self hx).1)))
        (UnitaryProgram.SWAP q (p q) hq)

theorem permutationNetwork_matrix {n : Nat} (qs : List (Fin n))
    (p : Equiv.Perm (Fin n)) (h : ∀ {x}, p x ≠ x → x ∈ qs) :
    (permutationNetwork qs p h).matrix = Matrix.unitaryPerm (Register.relabel p) := by
  induction qs generalizing p with
  | nil =>
    have hp : p = 1 := by
      apply Equiv.ext
      intro x
      change p x = x
      by_contra hn
      exact List.not_mem_nil (h hn)
    simp [permutationNetwork, UnitaryProgram.matrix, hp, relabel_one]
  | cons q qs ih =>
    simp only [permutationNetwork]
    split
    · rename_i hq
      exact ih p (fun {x} hx =>
        List.mem_of_ne_of_mem (fun he : x=q => by simp [he, hq.symm] at hx) (h hx))
    · have hc : ∀ {x}, (Equiv.swap q (p q) * p) x ≠ x → x ∈ qs := fun {x} hx =>
        List.mem_of_ne_of_mem (Equiv.Perm.ne_and_ne_of_swap_mul_apply_ne_self hx).2
          (h (Equiv.Perm.ne_and_ne_of_swap_mul_apply_ne_self hx).1)
      rw [UnitaryProgram.matrix, ih _ hc, UnitaryProgram.SWAP_matrix,
        ← Matrix.unitaryPerm_mul, ← relabel_mul]
      congr 2
      simp [← mul_assoc]

/-- Compile coordinate reversal into an evaluable sequence of three-CNOT SWAPs. -/
noncomputable def reversal (n : Nat) : UnitaryProgram n :=
  permutationNetwork (List.finRange n) (reversePositions n)
    (fun {_} _ => List.mem_finRange _)

theorem reversal_matrix (n : Nat) :
    (reversal n).matrix = Matrix.unitaryPerm (Register.relabel (reversePositions n)) := by
  exact permutationNetwork_matrix _ _ _

/-- Source QFT followed by verified physical output reversal. -/
noncomputable def fourier (n : Nat) : UnitaryProgram n := .seq (circuit n) (reversal n)

/-- The actual QFT network equals the conventional normalized discrete Fourier matrix. -/
theorem fourier_entry (n : Nat) (x y : Register n) :
    (fourier n).matrix.val y x = root^n * turn ((value x : ℝ) * value y / 2^n) := by
  simp only [fourier, UnitaryProgram.matrix, reversal_matrix, Matrix.UnitaryGroup.mul_val,
    Matrix.unitaryPerm_mul_apply]
  rw [matrix_entry]
  have hrev : (Register.relabel (reversePositions n)).symm y = reverseBits y := by
    rfl
  rw [hrev, reverseValue_reverse]

/-- The native U3/CNOT output has precisely the same conventional Fourier amplitudes. -/
theorem native_fourier_entry (n : Nat) (x y : Register n) :
    (fourier n).lower.matrix.val y x = root^n * turn ((value x : ℝ) * value y / 2^n) := by
  rw [UnitaryProgram.lower_correct, fourier_entry]

/-- Actual inverse network, formed by reversing and inverting native primitive syntax. -/
noncomputable def inverse (n : Nat) : UnitaryProgram n := (fourier n).dagger

/-- Exact inverse, on every input vector and every register width. -/
theorem inverse_correct (n : Nat) (v : Register n → ℂ) :
    (inverse n).matrix.val.mulVec ((fourier n).matrix.val.mulVec v) = v := by
  rw [Matrix.mulVec_mulVec]
  change (((fourier n).dagger.matrix * (fourier n).matrix).val).mulVec v = v
  rw [UnitaryProgram.matrix_dagger, inv_mul_cancel]
  exact Matrix.one_mulVec v

end SQIR.Examples.QFT
