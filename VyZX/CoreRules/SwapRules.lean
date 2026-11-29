/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VyZX.Permutations.Routing
public import VyZX.Permutations.Coherence
public import VyZX.CoreRules.Wires

/-! # Exact routing equations and naturality

Finite forward wire maps replace the source's arithmetic pullbacks. The generic
color and transpose equations cover every synthesized routing family; the swap
pullthrough equation accepts arbitrary rectangular diagrams through block naturality.
-/
@[expose] public section
namespace VyZX
open scoped Matrix

/-- Closed under color exchange at the level of the original structural syntax. -/
theorem PermutationDiagram.colorSwap_eq {n : Nat} {d : ZX n n}
    (p : PermutationDiagram d) : d.colorSwap = d := by
  induction p with
  | empty => rfl
  | wire => rfl
  | swap => rfl
  | stack p q ih jh => simp only [ZX.colorSwap, ih, jh]
  | compose p q ih jh => simp only [ZX.colorSwap, ih, jh]
  | cast h p ih => subst h; simpa only [ZX.cast_rfl] using ih

/-- Hadamard conjugation fixes every physical wire permutation exactly. -/
theorem ZX.permutation_colorSwap {n : Nat} (d : ZX n n) (e : Equiv.Perm (Fin n))
    (hd : d.denote = wirePermutationMatrix e) : d.colorSwap.denote = d.denote := by
  rw [denote_colorSwap, hd]
  change hadamards n * (Matrix.unitaryPerm (SQIR.Register.relabel e)).val * hadamards n = _
  rw [hadamards_perm_commute, Matrix.mul_assoc, hadamards_sq, Matrix.mul_one]
  rfl

theorem ZX.ofPermutation_colorSwap {n : Nat} (e : Equiv.Perm (Fin n)) :
    (ofPermutation e).colorSwap.denote = (ofPermutation e).denote :=
  permutation_colorSwap _ e (denote_ofPermutation e)

@[simp] theorem ZX.ofPermutation_colorSwap_eq {n : Nat} (e : Equiv.Perm (Fin n)) :
    (ofPermutation e).colorSwap = ofPermutation e :=
  (ofPermutationCertificate e).colorSwap_eq

@[simp] theorem ZX.topToBottom_colorSwap (n : Nat) :
    (topToBottom n).colorSwap = topToBottom n := ofPermutation_colorSwap_eq _

@[simp] theorem ZX.bottomToTop_colorSwap (n : Nat) :
    (bottomToTop n).colorSwap = bottomToTop n := ofPermutation_colorSwap_eq _

@[simp] theorem ZX.outerSwap_colorSwap (n : Nat) :
    (outerSwap n).colorSwap = outerSwap n := ofPermutation_colorSwap_eq _

@[simp] theorem ZX.reverseWires_colorSwap (n : Nat) :
    (reverseWires n).colorSwap = reverseWires n := ofPermutation_colorSwap_eq _

theorem ZX.topToBottom_transpose (n : Nat) :
    (topToBottom n).transpose.denote = (bottomToTop n).denote := by
  rw [denote_transpose, denote_topToBottom, wirePermutationMatrix_transpose,
    inv_inv, denote_bottomToTop]

theorem ZX.bottomToTop_transpose (n : Nat) :
    (bottomToTop n).transpose.denote = (topToBottom n).denote := by
  rw [denote_transpose, denote_bottomToTop, wirePermutationMatrix_transpose,
    denote_topToBottom]

theorem ZX.outerSwap_transpose (n : Nat) :
    (outerSwap n).transpose.denote = (outerSwap n).denote := by
  rw [denote_transpose, denote_outerSwap, wirePermutationMatrix_transpose]
  cases n <;> simp [outerSwapPermutation]

theorem ZX.reverseWires_transpose (n : Nat) :
    (reverseWires n).transpose.denote = (reverseWires n).denote := by
  rw [denote_transpose, denote_reverseWires, wirePermutationMatrix_transpose]
  rfl

@[simp] theorem ZX.swap_compose : (swap.compose swap).denote = (wires 2).denote := by
  change wirePermutationMatrix (Equiv.swap (0 : Fin 2) 1) *
    wirePermutationMatrix (Equiv.swap (0 : Fin 2) 1) = _
  rw [← wirePermutationMatrix_mul, Equiv.swap_mul_self, wirePermutationMatrix_one,
    denote_wires]

theorem ZX.outerSwap_two : (outerSwap 2).denote = swap.denote := by
  rw [denote_outerSwap]
  rfl

theorem ZX.reverseWires_one : (reverseWires 1).denote = wire.denote := by
  rw [denote_reverseWires, show (Fin.revPerm : Equiv.Perm (Fin 1)) = 1 from
    Subsingleton.elim _ _, wirePermutationMatrix_one]
  rfl

theorem ZX.reverseWires_two : (reverseWires 2).denote = swap.denote := by
  rw [denote_reverseWires]
  have h : (Fin.revPerm : Equiv.Perm (Fin 2)) = Equiv.swap 0 1 := by
    ext i; fin_cases i <;> rfl
  rw [h]
  rfl

theorem ZX.topToBottom_bottomToTop (n : Nat) :
    ((topToBottom n).compose (bottomToTop n)).denote = (wires n).denote := by
  simp only [denote_compose, denote_topToBottom, denote_bottomToTop,
    ← wirePermutationMatrix_mul, mul_inv_cancel, wirePermutationMatrix_one, denote_wires]

theorem ZX.bottomToTop_topToBottom (n : Nat) :
    ((bottomToTop n).compose (topToBottom n)).denote = (wires n).denote := by
  simp only [denote_compose, denote_topToBottom, denote_bottomToTop,
    ← wirePermutationMatrix_mul, inv_mul_cancel, wirePermutationMatrix_one, denote_wires]

theorem ZX.blockSwap_one_one : (blockSwap 1 1).denote = swap.denote := by
  rw [denote_blockSwap]
  ext y x
  change (if (wireRegister finAddFlip).symm y = x then (1 : ℂ) else 0) =
    if (fun q => y (swapWires q)) = x then 1 else 0
  have h : (wireRegister (finAddFlip : Fin (1 + 1) ≃ Fin (1 + 1))).symm y =
      fun q => y (swapWires q) := by
    funext q
    fin_cases q <;> rfl
  rw [h]

/-- One-wire swap pullthrough for arbitrary maps, hence for both spider colors at every phase. -/
theorem ZX.swap_pullthrough (d e : ZX 1 1) :
    ((d.stack e).compose swap).denote = (swap.compose (e.stack d)).denote := by
  have h := blockSwap_natural d e
  simpa only [denote_compose, blockSwap_one_one] using h

/-- The exact three-wire braid follows from equality of its extracted finite maps. -/
theorem ZX.swap_braid :
    (((headSwap 1).compose swap.liftTail).compose (headSwap 1)).denote =
      ((swap.liftTail.compose (headSwap 1)).compose swap.liftTail).denote := by
  simp only [denote_compose, denote_headSwap,
    denote_liftTail swap (Equiv.swap 0 1) rfl, ← wirePermutationMatrix_mul]
  congr 1
  ext i
  fin_cases i <;> decide

end VyZX
