/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VyZX.CoreRules.CapCupRules

/-! # Splitting generalized compact pairs across arbitrary contiguous blocks

The four-block shuffle is synthesized into ordinary ZX wire diagrams. The theorem
therefore connects the actual split graph to the unsplit pair at every width.
-/
@[expose] public section
namespace VyZX
open SQIR

theorem pairShuffle_first {a b c d : Nat} (i : Fin a) :
    pairShuffleEquiv a b c d ((i.castAdd b).castAdd (c + d)) =
      (i.castAdd c).castAdd (b + d) := by
  apply Fin.ext
  simp only [pairShuffleEquiv, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd,
    Equiv.sumCongr_apply, Sum.map_inl]
  simp [Equiv.sumSumSumComm, Equiv.sumAssoc]

theorem pairShuffle_second {a b c d : Nat} (i : Fin b) :
    pairShuffleEquiv a b c d ((i.natAdd a).castAdd (c + d)) =
      (i.castAdd d).natAdd (a + c) := by
  apply Fin.ext
  simp only [pairShuffleEquiv, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd,
    finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_apply, Sum.map_inl]
  simp [Equiv.sumSumSumComm, Equiv.sumAssoc]

theorem pairShuffle_third {a b c d : Nat} (i : Fin c) :
    pairShuffleEquiv a b c d ((i.castAdd d).natAdd (a + b)) =
      (i.natAdd a).castAdd (b + d) := by
  apply Fin.ext
  simp only [pairShuffleEquiv, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd,
    finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_apply, Sum.map_inr]
  simp [Equiv.sumSumSumComm, Equiv.sumAssoc]

theorem pairShuffle_fourth {a b c d : Nat} (i : Fin d) :
    pairShuffleEquiv a b c d ((i.natAdd c).natAdd (a + b)) =
      (i.natAdd b).natAdd (a + c) := by
  apply Fin.ext
  simp only [pairShuffleEquiv, Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd,
    Equiv.sumCongr_apply, Sum.map_inr]
  simp [Equiv.sumSumSumComm, Equiv.sumAssoc]

theorem split_shuffle_first {a b c d : Nat} (y : Register ((a + c) + (b + d))) :
    (Register.splitAdd a b ((Register.splitAdd (a + b) (c + d)
      ((wireRegister (pairShuffleEquiv a b c d)).symm y)).1)).1 =
      (Register.splitAdd a c ((Register.splitAdd (a + c) (b + d) y).1)).1 := by
  funext i
  simp only [splitAdd_fst_apply]
  change y (pairShuffleEquiv a b c d ((i.castAdd b).castAdd (c + d))) = _
  rw [pairShuffle_first]

theorem split_shuffle_second {a b c d : Nat} (y : Register ((a + c) + (b + d))) :
    (Register.splitAdd a b ((Register.splitAdd (a + b) (c + d)
      ((wireRegister (pairShuffleEquiv a b c d)).symm y)).1)).2 =
      (Register.splitAdd b d ((Register.splitAdd (a + c) (b + d) y).2)).1 := by
  funext i
  simp only [splitAdd_fst_apply, splitAdd_snd_apply]
  change y (pairShuffleEquiv a b c d ((i.natAdd a).castAdd (c + d))) = _
  rw [pairShuffle_second]

theorem split_shuffle_third {a b c d : Nat} (y : Register ((a + c) + (b + d))) :
    (Register.splitAdd c d ((Register.splitAdd (a + b) (c + d)
      ((wireRegister (pairShuffleEquiv a b c d)).symm y)).2)).1 =
      (Register.splitAdd a c ((Register.splitAdd (a + c) (b + d) y).1)).2 := by
  funext i
  simp only [splitAdd_fst_apply, splitAdd_snd_apply]
  change y (pairShuffleEquiv a b c d ((i.castAdd d).natAdd (a + b))) = _
  rw [pairShuffle_third]

theorem split_shuffle_fourth {a b c d : Nat} (y : Register ((a + c) + (b + d))) :
    (Register.splitAdd c d ((Register.splitAdd (a + b) (c + d)
      ((wireRegister (pairShuffleEquiv a b c d)).symm y)).2)).2 =
      (Register.splitAdd b d ((Register.splitAdd (a + c) (b + d) y).2)).2 := by
  funext i
  simp only [splitAdd_snd_apply]
  change y (pairShuffleEquiv a b c d ((i.natAdd c).natAdd (a + b))) = _
  rw [pairShuffle_fourth]

/-- The actual shuffled tensor of n and m Bell pairs is exactly the `(n+m)` pair. -/
theorem ZX.pairState_split_add (n m : Nat) :
    (joinPairs n m).denote = (pairState (n + m)).denote := by
  ext y x
  simp only [joinPairs, denote_cast, Matrix.submatrix_apply, registerCast_rfl,
    Equiv.refl_apply, denote_compose, denote_ofWireEquiv, denote_stack]
  rw [wireEquivalenceMatrix_mul]
  simp only [Matrix.submatrix_apply, tensor_apply, denote_pairState_apply,
    split_shuffle_first, split_shuffle_second, split_shuffle_third, split_shuffle_fourth]
  have h : (Register.splitAdd (n + m) (n + m) y).1 =
      (Register.splitAdd (n + m) (n + m) y).2 ↔
      (Register.splitAdd n m ((Register.splitAdd (n + m) (n + m) y).1)).1 =
        (Register.splitAdd n m ((Register.splitAdd (n + m) (n + m) y).2)).1 ∧
      (Register.splitAdd n m ((Register.splitAdd (n + m) (n + m) y).1)).2 =
        (Register.splitAdd n m ((Register.splitAdd (n + m) (n + m) y).2)).2 := by
    rw [← (Register.splitAdd n m).injective.eq_iff]
    exact Prod.ext_iff
  simp only [h]
  split_ifs <;> simp_all

/-- Dual split-add equation for generalized pair effects. -/
theorem ZX.pairEffect_split_add (n m : Nat) :
    (joinPairs n m).transpose.denote = (pairEffect (n + m)).denote := by
  rw [denote_transpose, pairState_split_add, pairEffect, denote_transpose]

/-- Growing one pair is the width-one specialization of the general split theorem. -/
theorem ZX.pairState_grow (n : Nat) :
    (joinPairs 1 n).denote = (pairState (1 + n)).denote := pairState_split_add 1 n

/-- Pair decomposition remains valid in every subsequent linear-diagram context. -/
theorem ZX.pairState_add_natural {n m k : Nat} (d : ZX ((n + m) + (n + m)) k) :
    ((joinPairs n m).compose d).denote = ((pairState (n + m)).compose d).denote := by
  rw [denote_compose, denote_compose, pairState_split_add]

theorem ZX.pairEffect_add_natural {n m k : Nat} (d : ZX k ((n + m) + (n + m))) :
    (d.compose (joinPairs n m).transpose).denote = (d.compose (pairEffect (n + m))).denote := by
  rw [denote_compose, denote_compose, pairEffect_split_add]

end VyZX
