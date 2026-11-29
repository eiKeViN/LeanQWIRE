/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VyZX.Permutations.Boundary
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Data.Fin.Rev

/-! # Source routing families as certified finite wire maps

Source natural-number pullbacks are replaced by intrinsically bounded forward maps.
`topToBottom` moves the old first wire to the final position; `bottomToTop` is its
inverse. Generated graph shapes may differ from the Coq recursion, while every map
is compiled into the same primitive ZX language and has an exact matrix contract.
-/
@[expose] public section
namespace VyZX

/-- Move the first wire to the final position, retaining the order of all other wires. -/
def ZX.topToBottom (n : Nat) : ZX n n := ofPermutation (finRotate n)⁻¹

/-- Move the final wire to the first position, retaining the order of all other wires. -/
def ZX.bottomToTop (n : Nat) : ZX n n := ofPermutation (finRotate n)

/-- Exchange the first and final wire; the empty register remains empty. -/
def outerSwapPermutation : (n : Nat) → Equiv.Perm (Fin n)
  | 0 => 1
  | n + 1 => Equiv.swap 0 (Fin.last n)

def ZX.outerSwap (n : Nat) : ZX n n := ofPermutation (outerSwapPermutation n)

/-- Reverse the entire physical wire order. -/
def ZX.reverseWires (n : Nat) : ZX n n := ofPermutation Fin.revPerm

/-- The source's selected-wire-to-final-wire exchange, with an intrinsically valid operand. -/
def ZX.toBottom {n : Nat} (a : Fin (n + 1)) : ZX (n + 1) (n + 1) :=
  ofPermutation (Equiv.swap a (Fin.last n))

/-- Source `b_swap` routing recurrence, expressed as forward finite permutations. -/
def bSwapPermutation : (n m : Nat) → Equiv.Perm (Fin (n + m))
  | 0, m => 1
  | n + 1, m => castPermutation (by omega) (tailPermutation (bSwapPermutation n m)) *
      (finRotate (n + 1 + m))⁻¹

def ZX.bSwap (n m : Nat) : ZX (n + m) (n + m) := ofPermutation (bSwapPermutation n m)

@[simp] theorem ZX.denote_topToBottom (n : Nat) :
    (topToBottom n).denote = wirePermutationMatrix (finRotate n)⁻¹ := denote_ofPermutation _

@[simp] theorem ZX.denote_bottomToTop (n : Nat) :
    (bottomToTop n).denote = wirePermutationMatrix (finRotate n) := denote_ofPermutation _

@[simp] theorem ZX.denote_outerSwap (n : Nat) :
    (outerSwap n).denote = wirePermutationMatrix (outerSwapPermutation n) := denote_ofPermutation _

@[simp] theorem ZX.denote_reverseWires (n : Nat) :
    (reverseWires n).denote = wirePermutationMatrix (Fin.revPerm : Equiv.Perm (Fin n)) :=
  denote_ofPermutation _

@[simp] theorem ZX.denote_toBottom {n : Nat} (a : Fin (n + 1)) :
    (toBottom a).denote = wirePermutationMatrix (Equiv.swap a (Fin.last n)) :=
  denote_ofPermutation _

@[simp] theorem ZX.denote_bSwap (n m : Nat) :
    (bSwap n m).denote = wirePermutationMatrix (bSwapPermutation n m) := denote_ofPermutation _

/-- Forward boundary maps, including zero-width maps, carry executable extraction witnesses. -/
def ZX.topToBottomWitness (n : Nat) : PermutationWitness (topToBottom n) :=
  (ofPermutationCertificate (finRotate n)⁻¹).witness

def ZX.bottomToTopWitness (n : Nat) : PermutationWitness (bottomToTop n) :=
  (ofPermutationCertificate (finRotate n)).witness

def ZX.reverseWiresWitness (n : Nat) : PermutationWitness (reverseWires n) :=
  (ofPermutationCertificate Fin.revPerm).witness

end VyZX
