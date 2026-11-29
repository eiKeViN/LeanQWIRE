/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VyZX.Permutations.Routing
public import VyZX.CoreData.StackSemantics

/-! # Multi-wire compact pairs in the primitive ZX language

`pairState` and `pairEffect` pair two contiguous blocks in the same coordinate order.
The source calls these generalized diagrams `n_cap` and `n_cup`, respectively.
Nested variants reverse one block; stacked variants retain adjacent interleaved pairs.
Every wire map below is compiled into primitive swaps, stacks and compositions.
-/
@[expose] public section
namespace VyZX
open SQIR

/-- Compile a wire equivalence whose boundary widths are propositionally equal. -/
def ZX.ofWireEquiv {n m : Nat} (e : Fin n ≃ Fin m) (h : n = m) : ZX n m :=
  (ofPermutation (e.trans (finCongr h).symm)).cast rfl h

theorem ZX.denote_ofWireEquiv {n m : Nat} (e : Fin n ≃ Fin m) (h : n = m) :
    (ofWireEquiv e h).denote = wireEquivalenceMatrix e := by
  subst m
  rw [ofWireEquiv, cast_rfl, denote_ofPermutation]
  have he : e.trans (finCongr rfl).symm = e := by ext i; rfl
  rw [he]
  rfl

/-- Reorder `[a,b,left,right]` to `[a,left,b,right]` when adjoining one compact pair. -/
def pairExtendEquiv (n : Nat) : Fin (2 + (n + n)) ≃ Fin ((n + 1) + (n + 1)) :=
  finSumFinEquiv.symm.trans
    ((Equiv.sumCongr (finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2).symm
      (finSumFinEquiv : Fin n ⊕ Fin n ≃ Fin (n + n)).symm).trans
      ((Equiv.sumSumSumComm (Fin 1) (Fin 1) (Fin n) (Fin n)).trans
        ((Equiv.sumCongr finSumFinEquiv finSumFinEquiv).trans
          (finSumFinEquiv.trans (finCongr (by omega))))))

/-- Exchange the middle two blocks of a four-block wire ordering. -/
def pairShuffleEquiv (a b c d : Nat) :
    Fin ((a + b) + (c + d)) ≃ Fin ((a + c) + (b + d)) :=
  finSumFinEquiv.symm.trans
    ((Equiv.sumCongr finSumFinEquiv.symm finSumFinEquiv.symm).trans
      ((Equiv.sumSumSumComm (Fin a) (Fin b) (Fin c) (Fin d)).trans
        ((Equiv.sumCongr finSumFinEquiv finSumFinEquiv).trans finSumFinEquiv)))

/-- Unnormalized maximally entangled state on two same-order contiguous blocks. -/
def ZX.pairState : (n : Nat) → ZX 0 (n + n)
  | 0 => .empty
  | n + 1 => ((ZX.cup.stack (pairState n)).compose
      (ofWireEquiv (pairExtendEquiv n) (by omega))).cast (by omega) rfl

/-- Join two pairs of blocks into a pair of their combined blocks. -/
def ZX.joinPairs (n m : Nat) : ZX 0 ((n + m) + (n + m)) :=
  (((pairState n).stack (pairState m)).compose
    (ofWireEquiv (pairShuffleEquiv n n m m) (by omega))).cast (by omega) rfl


/-- The dual effect; it pairs the first block with the second block in the same order. -/
def ZX.pairEffect (n : Nat) : ZX (n + n) 0 := (pairState n).transpose

/-- Nested Bell state with one block reversed, matching source `n_cap_unswapped`. -/
def ZX.nestedPairState (n : Nat) : ZX 0 (n + n) :=
  (pairState n).compose ((reverseWires n).stack (wires n))

/-- Nested Bell effect, matching source `n_cup_unswapped`. -/
def ZX.nestedPairEffect (n : Nat) : ZX (n + n) 0 := (nestedPairState n).transpose

/-- Regroup equal first/second blocks into adjacent pairs in physical wire order. -/
def pairInterleaveEquiv (n : Nat) : Equiv.Perm (Fin (n + n)) :=
  (finCongr (show n + n = 2 * n by omega)).trans
    (finProdFinEquiv.symm.trans ((Equiv.prodComm (Fin 2) (Fin n)).trans
      (finProdFinEquiv.trans (finCongr (show n * 2 = n + n by omega)))))

/-- Adjacent Bell states on wires `(0,1),(2,3),…`, expressed through primitive wire synthesis. -/
def ZX.stackedCups (n : Nat) : ZX 0 (n + n) :=
  (pairState n).compose (ofPermutation (pairInterleaveEquiv n))

def ZX.stackedCaps (n : Nat) : ZX (n + n) 0 := (stackedCups n).transpose

end VyZX
