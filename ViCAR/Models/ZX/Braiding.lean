/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VyZX.CoreRules.Associators
public import VyZX.Permutations.Blocks
public import VyZX.CoreData.Proportional

/-! # Exact coherence of synthesized ZX block swaps

The structural graphs retain their exact amplitudes. Finite wire equivalences
provide a small semantic interface for composing and stacking these graphs.
-/

@[expose] public section

namespace ViCAR.ZXModel

open VyZX SQIR

/-- Juxtapose finite wire equivalences on contiguous blocks. -/
def sumWires {a b c d : Nat} (e : Fin a ≃ Fin b) (f : Fin c ≃ Fin d) :
    Fin (a + c) ≃ Fin (b + d) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr e f).trans finSumFinEquiv)

@[simp] theorem sumWires_castAdd {a b c d : Nat} (e : Fin a ≃ Fin b)
    (f : Fin c ≃ Fin d) (i : Fin a) :
    sumWires e f (i.castAdd c) = (e i).castAdd d := by
  simp [sumWires]

@[simp] theorem sumWires_natAdd {a b c d : Nat} (e : Fin a ≃ Fin b)
    (f : Fin c ≃ Fin d) (i : Fin c) :
    sumWires e f (i.natAdd a) = (f i).natAdd b := by
  simp [sumWires]

theorem wireMatrix_comp {a b c : Nat} (e : Fin a ≃ Fin b) (f : Fin b ≃ Fin c) :
    wireEquivalenceMatrix f * wireEquivalenceMatrix e =
      wireEquivalenceMatrix (e.trans f) := by
  rw [wireEquivalenceMatrix_mul]
  rfl

theorem wireMatrix_tensor {a b c d : Nat} (e : Fin a ≃ Fin b) (f : Fin c ≃ Fin d) :
    tensor (wireEquivalenceMatrix e) (wireEquivalenceMatrix f) =
      wireEquivalenceMatrix (sumWires e f) := by
  have hab : a = b := by simpa using Fintype.card_congr e
  have hcd : c = d := by simpa using Fintype.card_congr f
  subst b
  subst d
  exact tensor_wirePermutationMatrix e f

theorem denote_cast_wires {a b : Nat} (h : a = b) :
    ((ZX.wires a).cast rfl h).denote = wireEquivalenceMatrix (finCongr h) := by
  subst b
  simp

theorem denote_assoc (a b c : Nat) :
    (ZX.associator a b c).denote =
      wireEquivalenceMatrix (finCongr (Nat.add_assoc a b c)) :=
  denote_cast_wires _

theorem denote_invassoc (a b c : Nat) :
    (ZX.invassociator a b c).denote =
      wireEquivalenceMatrix (finCongr (Nat.add_assoc a b c).symm) :=
  denote_cast_wires _

private theorem denote_wires_perm (n : Nat) :
    (ZX.wires n).denote = wireEquivalenceMatrix (Equiv.refl (Fin n)) := by simp

@[simp] private theorem assoc_left {a b c : Nat} (i : Fin a) :
    finCongr (Nat.add_assoc a b c) ((i.castAdd b).castAdd c) = i.castAdd (b+c) := by
  apply Fin.ext
  rfl

@[simp] private theorem assoc_middle {a b c : Nat} (i : Fin b) :
    finCongr (Nat.add_assoc a b c) ((i.natAdd a).castAdd c) =
      (i.castAdd c).natAdd a := by
  apply Fin.ext
  rfl

@[simp] private theorem assoc_right {a b c : Nat} (i : Fin c) :
    finCongr (Nat.add_assoc a b c) (i.natAdd (a+b)) =
      (i.natAdd b).natAdd a := by
  apply Fin.ext
  simp only [finCongr_apply, Fin.val_cast, Fin.val_natAdd]
  omega

@[simp] private theorem invassoc_left {a b c : Nat} (i : Fin a) :
    finCongr (Nat.add_assoc a b c).symm (i.castAdd (b+c)) =
      (i.castAdd b).castAdd c := by
  apply Fin.ext
  rfl

@[simp] private theorem invassoc_middle {a b c : Nat} (i : Fin b) :
    finCongr (Nat.add_assoc a b c).symm ((i.castAdd c).natAdd a) =
      (i.natAdd a).castAdd c := by
  apply Fin.ext
  rfl

@[simp] private theorem invassoc_right {a b c : Nat} (i : Fin c) :
    finCongr (Nat.add_assoc a b c).symm ((i.natAdd b).natAdd a) =
      i.natAdd (a+b) := by
  apply Fin.ext
  simp only [finCongr_apply, Fin.val_cast, Fin.val_natAdd]
  omega

/-- Swapping two adjacent blocks twice preserves the exact identity matrix. -/
theorem blockSwap_inverse (a b : Nat) :
    ZX.Exact ((ZX.blockSwap a b).compose (ZX.blockSwap b a)) (ZX.wires (a + b)) := by
  unfold ZX.Exact
  rw [ZX.denote_compose, ZX.denote_blockSwap, ZX.denote_blockSwap, wireMatrix_comp]
  have he : (finAddFlip : Fin (a+b) ≃ Fin (b+a)).trans finAddFlip = Equiv.refl _ := by
    ext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
  rw [he, wireEquivalenceMatrix_refl, ZX.denote_wires]

/-- The forward braiding hexagon is an exact equality of wire permutations. -/
theorem hexagon_forward (a b c : Nat) :
    ZX.Exact
      ((ZX.associator a b c).compose
        ((ZX.blockSwap a (b+c)).compose (ZX.associator b c a)))
      (((ZX.blockSwap a b).stack (ZX.wires c)).compose
        ((ZX.associator b a c).compose ((ZX.wires b).stack (ZX.blockSwap a c)))) := by
  unfold ZX.Exact
  simp only [ZX.denote_compose, ZX.denote_stack, denote_assoc, ZX.denote_blockSwap,
    denote_wires_perm, wireMatrix_tensor, wireMatrix_comp]
  apply congrArg wireEquivalenceMatrix
  apply Equiv.ext
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · simp only [Equiv.trans_apply, assoc_left, finAddFlip_apply_castAdd, assoc_right,
        sumWires_castAdd, assoc_middle, sumWires_natAdd]
    · simp only [Equiv.trans_apply, assoc_middle, finAddFlip_apply_natAdd, assoc_left,
        sumWires_castAdd, Equiv.refl_apply]
  · simp only [Equiv.trans_apply, assoc_right, finAddFlip_apply_natAdd, assoc_middle,
      sumWires_natAdd, Equiv.refl_apply]

/-- The reverse braiding hexagon likewise retains every scalar factor. -/
theorem hexagon_reverse (a b c : Nat) :
    ZX.Exact
      ((ZX.invassociator a b c).compose
        ((ZX.blockSwap (a+b) c).compose (ZX.invassociator c a b)))
      (((ZX.wires a).stack (ZX.blockSwap b c)).compose
        ((ZX.invassociator a c b).compose ((ZX.blockSwap a c).stack (ZX.wires b)))) := by
  unfold ZX.Exact
  simp only [ZX.denote_compose, ZX.denote_stack, denote_invassoc, ZX.denote_blockSwap,
    denote_wires_perm, wireMatrix_tensor, wireMatrix_comp]
  apply congrArg wireEquivalenceMatrix
  apply Equiv.ext
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [Equiv.trans_apply, invassoc_left, finAddFlip_apply_castAdd, invassoc_middle,
      sumWires_castAdd, Equiv.refl_apply]
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · simp only [Equiv.trans_apply, invassoc_middle, finAddFlip_apply_castAdd, invassoc_right,
        sumWires_natAdd, Equiv.refl_apply]
    · simp only [Equiv.trans_apply, invassoc_right, finAddFlip_apply_natAdd, invassoc_left,
        sumWires_natAdd, invassoc_middle, sumWires_castAdd]

end ViCAR.ZXModel
