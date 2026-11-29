/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VyZX.CoreRules.ControlizerRecursive

/-! # Faithfulness and exact transformations of compiled controlizers

Conjugation preserves the real uniform zero column. Transposition instead exchanges
input/output state blocks by an actual synthesized wire permutation. These statements
therefore retain the prescribed zero branch as well as every complex one-branch entry.
-/
@[expose] public section
namespace VyZX
open SQIR
open scoped Matrix BigOperators
set_option backward.isDefEq.respectTransparency false
namespace ZX

/-- Entry form of both exact compiler branches, for arbitrary rectangular processes. -/
theorem controlizer_entry {n m : Nat} (d : ZX n m)
    (y : Register (n+m)) (b : Bool) :
    (controlizer d).denote y (constant 1 b) =
      if b then (Real.sqrt 2 : ℂ)^(n+m) *
        d.denote (Register.splitAdd n m y).2 (Register.splitAdd n m y).1 else 1 :=
  (isControlized_iff_entries d (controlizer d)).mp (controlizer_correct d) y b

theorem controlizer_conjugate {n m : Nat} (d : ZX n m) :
    Exact (controlizer d.conjugate) (controlizer d).conjugate := by
  apply exact_of_stateBits
  intro b
  ext y x
  rw [compose_stateBit, compose_stateBit, denote_conjugate, Matrix.map_apply]
  rw [(isControlized_iff_entries _ _).mp (controlizer_correct d.conjugate),
    (isControlized_iff_entries _ _).mp (controlizer_correct d)]
  cases b <;> simp [denote_conjugate, Matrix.map_apply]

theorem controlizer_transpose {n m : Nat} (d : ZX n m) :
    Exact (controlizer d.transpose) ((controlizer d).compose (blockSwap n m)) := by
  apply exact_of_stateBits
  intro b
  ext y x
  rw [compose_stateBit, compose_stateBit, denote_compose, denote_blockSwap,
    wireEquivalenceMatrix_mul]
  simp only [Matrix.submatrix_apply, id_eq]
  rw [(isControlized_iff_entries _ _).mp (controlizer_correct d.transpose),
    (isControlized_iff_entries _ _).mp (controlizer_correct d)]
  simp only [denote_transpose, Matrix.transpose_apply, splitAdd_pullback_flip]
  cases b
  · rfl
  · simp only [ite_true]
    rw [congrArg (fun r : Nat => (Real.sqrt 2 : ℂ)^r) (Nat.add_comm n m)]

theorem controlizer_adjoint {n m : Nat} (d : ZX n m) :
    Exact (controlizer d.adjoint)
      ((controlizer d).conjugate.compose (blockSwap n m)) := by
  exact (controlizer_transpose d.conjugate).trans
    ((controlizer_conjugate d).compose (Exact.refl (blockSwap n m)))

/-- The compiler applies to the expanded source triangle with both prescribed branches. -/
theorem triangleControlizer_correct : IsControlized triangle (controlizer triangle) :=
  controlizer_correct triangle

theorem triangleLeftControlizer_correct : IsControlized triangleLeft (controlizer triangleLeft) :=
  controlizer_correct triangleLeft

/-- Exact equality of compiled controlizers reflects exact equality of the original processes. -/
theorem controlizer_exact_iff {n m : Nat} (d e : ZX n m) :
    Exact (controlizer d) (controlizer e) ↔ Exact d e := by
  constructor
  · intro h
    exact (controlizer_decode d).trans
      ((((Exact.refl state1).compose h).stateToProc.scale _).trans (controlizer_decode e).symm)
  · exact controlizer_congr

theorem isControlledScalar_of_exists (z : ℂ) (c : ZX 1 0)
    (h : ∃ w, IsControlledScalar w c ∧ w=z) : IsControlledScalar z c := by
  obtain ⟨w, hw, rfl⟩ := h
  exact hw

/-- The source's literal half scalar stacked onto its triangular controlled effect. -/
theorem controlledHalf_defn :
    Exact controlledHalf (scale (1/2 : ℂ) (triangle.compose (zSpider 1 0 0))) := by
  apply exact_of_stateBits
  intro b
  ext y x
  rw [compose_stateBit, compose_stateBit, controlledHalf_entry, denote_scale,
    Matrix.smul_apply, smul_eq_mul, denote_compose, Matrix.mul_apply, sum_register_one]
  cases b <;> simp [denote_triangle, zSpiderMatrix, constant, eq_iff_true_of_subsingleton]
  norm_num


end ZX
end VyZX
