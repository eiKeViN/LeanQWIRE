/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VyZX.CoreRules.PairSplit

/-! # Four-map naturality of generalized compact pairs

Every displayed map can be rectangular. The middle-block exchange is synthesized
into ordinary ZX wire graphs, with no positive-width restrictions.
-/

@[expose] public section
namespace VyZX
open SQIR
open scoped Matrix
set_option backward.isDefEq.respectTransparency false

theorem pairShuffle_symm (a b c d : Nat) :
    (pairShuffleEquiv a b c d).symm = pairShuffleEquiv a c b d := by
  apply Equiv.ext
  intro i
  apply (pairShuffleEquiv a b c d).injective
  rw [Equiv.apply_symm_apply]
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · rw [pairShuffle_first, pairShuffle_first]
    · rw [pairShuffle_second, pairShuffle_third]
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · rw [pairShuffle_third, pairShuffle_second]
    · rw [pairShuffle_fourth, pairShuffle_fourth]

theorem wireEquivalenceMatrix_transpose {n m : Nat} (e : Fin n ≃ Fin m) :
    (wireEquivalenceMatrix e)ᵀ = wireEquivalenceMatrix e.symm := by
  ext y x
  have he : wireRegister e.symm = (wireRegister e).symm := rfl
  have h : (wireRegister e).symm x = y ↔ (wireRegister e) y = x := by
    rw [Equiv.symm_apply_eq]
    exact eq_comm
  simp only [Matrix.transpose_apply, wireEquivalenceMatrix, he, Equiv.symm_symm,
    h]

/-- The tensor interchange permutation is natural in four arbitrary rectangular maps. -/
theorem pairShuffle_naturality {n₀ n₁ n₂ n₃ m₀ m₁ m₂ m₃ : Nat}
    (A : Operator n₀ m₀) (B : Operator n₁ m₁)
    (C : Operator n₂ m₂) (D : Operator n₃ m₃) :
    wireEquivalenceMatrix (pairShuffleEquiv m₀ m₁ m₂ m₃) *
        tensor (tensor A B) (tensor C D) =
      tensor (tensor A C) (tensor B D) *
        wireEquivalenceMatrix (pairShuffleEquiv n₀ n₁ n₂ n₃) := by
  rw [wireEquivalenceMatrix_mul, mul_wireEquivalenceMatrix]
  ext y x
  obtain ⟨z, rfl⟩ := (wireRegister (pairShuffleEquiv n₀ n₁ n₂ n₃)).symm.surjective x
  simp only [Matrix.submatrix_apply, id_eq, Equiv.apply_symm_apply, tensor_apply,
    split_shuffle_first, split_shuffle_second, split_shuffle_third, split_shuffle_fourth]
  ring

/-- Four independent actual diagrams commute through the synthesized middle-block shuffle. -/
theorem ZX.pairShuffle_natural {n₀ n₁ n₂ n₃ m₀ m₁ m₂ m₃ : Nat}
    (a : ZX n₀ m₀) (b : ZX n₁ m₁) (c : ZX n₂ m₂) (d : ZX n₃ m₃) :
    (((a.stack b).stack (c.stack d)).compose
      (ofWireEquiv (pairShuffleEquiv m₀ m₁ m₂ m₃) (by omega))).denote =
    ((ofWireEquiv (pairShuffleEquiv n₀ n₁ n₂ n₃) (by omega)).compose
      ((a.stack c).stack (b.stack d))).denote := by
  simp only [denote_compose, denote_stack, denote_ofWireEquiv]
  exact pairShuffle_naturality a.denote b.denote c.denote d.denote

theorem pairState_split_matrix (n m : Nat) :
    (ZX.pairState (n + m)).denote =
      wireEquivalenceMatrix (pairShuffleEquiv n n m m) *
        tensor (ZX.pairState n).denote (ZX.pairState m).denote := by
  have h := (ZX.pairState_split_add n m).symm
  simpa only [ZX.joinPairs, ZX.denote_cast, Matrix.submatrix_id_id,
    registerCast_rfl, Equiv.coe_refl, ZX.denote_compose, ZX.denote_stack,
    ZX.denote_ofWireEquiv] using h

/-- Source `n_cap_add_natural`: four arbitrary maps act separately on two split pair states. -/
theorem ZX.pairState_four_maps {n₀ n₁ m₀ m₁ m₂ m₃ : Nat}
    (a : ZX n₀ m₀) (b : ZX n₁ m₁) (c : ZX n₀ m₂) (d : ZX n₁ m₃) :
    ((pairState (n₀ + n₁)).compose ((a.stack b).stack (c.stack d))).denote =
      ((((pairState n₀).compose (a.stack c)).stack
        ((pairState n₁).compose (b.stack d))).compose
        (ofWireEquiv (pairShuffleEquiv m₀ m₂ m₁ m₃) (by omega))).denote := by
  simp only [denote_compose, denote_stack, denote_ofWireEquiv]
  rw [pairState_split_matrix, tensor_mul, ← Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (wireEquivalenceMatrix (pairShuffleEquiv m₀ m₂ m₁ m₃))]
  rw [pairShuffle_naturality]

/-- Source `n_cup_add_natural`: the dual equation pairs four arbitrary rectangular maps. -/
theorem ZX.pairEffect_four_maps {n₀ n₁ n₂ n₃ m₀ m₁ : Nat}
    (a : ZX n₀ m₀) (b : ZX n₁ m₁) (c : ZX n₂ m₀) (d : ZX n₃ m₁) :
    (((a.stack b).stack (c.stack d)).compose (pairEffect (m₀ + m₁))).denote =
      ((ofWireEquiv (pairShuffleEquiv n₀ n₁ n₂ n₃) (by omega)).compose
        (((a.stack c).compose (pairEffect m₀)).stack
          ((b.stack d).compose (pairEffect m₁)))).denote := by
  have h := pairState_four_maps a.transpose b.transpose c.transpose d.transpose
  have ht := congrArg Matrix.transpose h
  simp only [denote_compose, denote_stack, denote_ofWireEquiv,
    denote_transpose, Matrix.transpose_mul, tensor_transpose, Matrix.transpose_transpose,
    wireEquivalenceMatrix_transpose, pairShuffle_symm] at ht
  rw [@tensor_transpose 0 (n₀ + n₂) 0 (n₁ + n₃)] at ht
  simp only [Matrix.transpose_mul, tensor_transpose, Matrix.transpose_transpose] at ht
  simpa only [denote_compose, denote_stack, denote_ofWireEquiv, pairEffect,
    denote_transpose] using ht

end VyZX
