/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VyZX.Permutations.Embedding

/-! # Concrete wire permutation graphs

All generated graphs use only identity wires, the two-wire swap, stacking,
composition and equality transport. No permutation constructor extends `ZX`.
-/

@[expose] public section
namespace VyZX

/-- Route either endpoint beside the head swap recursively, then restore the routing. -/
def ZX.transposition : {n : Nat} → Fin n → Fin n → ZX n n
  | 0, i, _ => Fin.elim0 i
  | 1, _, _ => ZX.wires 1
  | k + 2, i, j =>
    Fin.cases
      (Fin.cases (ZX.wires (k + 2)) (fun j =>
        if j = 0 then ZX.headSwap k else
          let tail := (ZX.transposition (0 : Fin (k + 1)) j).liftTail
          ((ZX.headSwap k).compose tail).compose (ZX.headSwap k)) j)
      (fun i => Fin.cases
        (if i = 0 then ZX.headSwap k else
          let tail := (ZX.transposition (0 : Fin (k + 1)) i).liftTail
          ((ZX.headSwap k).compose tail).compose (ZX.headSwap k))
        (fun j => (ZX.transposition i j).liftTail) j)
      i

@[simp] theorem ZX.transposition_zero_zero (k : Nat) :
    ZX.transposition (0 : Fin (k + 2)) 0 = ZX.wires (k + 2) := rfl

@[simp] theorem ZX.transposition_zero_succ {k : Nat} (j : Fin (k + 1)) :
    ZX.transposition (0 : Fin (k + 2)) j.succ =
      if j = 0 then ZX.headSwap k else
        ((ZX.headSwap k).compose (ZX.transposition (0 : Fin (k + 1)) j).liftTail).compose
          (ZX.headSwap k) := rfl

@[simp] theorem ZX.transposition_succ_zero {k : Nat} (i : Fin (k + 1)) :
    ZX.transposition i.succ (0 : Fin (k + 2)) =
      if i = 0 then ZX.headSwap k else
        ((ZX.headSwap k).compose (ZX.transposition (0 : Fin (k + 1)) i).liftTail).compose
          (ZX.headSwap k) := rfl

@[simp] theorem ZX.transposition_succ_succ {k : Nat} (i j : Fin (k + 1)) :
    ZX.transposition i.succ j.succ = (ZX.transposition i j).liftTail := rfl

/-- Compile a group-order swap word, executing its rightmost factor first. -/
def ZX.ofSwapWord {n : Nat} : SwapWord n → ZX n n
  | [] => ZX.wires n
  | (i,j) :: word => (ofSwapWord word).compose (ZX.transposition i j)

/-- Executably synthesize an arbitrary forward finite-wire permutation. -/
def ZX.ofPermutation {n : Nat} (e : Equiv.Perm (Fin n)) : ZX n n :=
  ZX.ofSwapWord (factorPermutation e)

end VyZX
