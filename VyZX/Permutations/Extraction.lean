/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VyZX.CoreRules.Structure
public import VyZX.Permutations.Matrix

/-! # Certified extraction of the wire map from pure permutation diagrams

The certificate contains the graph's actual structural derivation. Extraction therefore
uses no semantic equality test on arbitrary complex matrices. Every certified graph is
square, and its computed wire permutation determines its full amplitude semantics.
-/

@[expose] public section
namespace VyZX

/-- A square diagram built entirely from empty diagrams, wires, swaps and their compositions. -/
inductive PermutationDiagram : {n : Nat} → ZX n n → Type where
  | empty : PermutationDiagram ZX.empty
  | wire : PermutationDiagram ZX.wire
  | swap : PermutationDiagram ZX.swap
  | stack {n m : Nat} {d : ZX n n} {e : ZX m m} :
      PermutationDiagram d → PermutationDiagram e → PermutationDiagram (d.stack e)
  | compose {n : Nat} {d e : ZX n n} :
      PermutationDiagram d → PermutationDiagram e → PermutationDiagram (d.compose e)
  | cast {n m : Nat} {d : ZX n n} (h : n = m) :
      PermutationDiagram d → PermutationDiagram (d.cast h h)

/-- Compute the forward map; the second sequential diagram acts after the first. -/
def PermutationDiagram.permutation : {n : Nat} → {d : ZX n n} →
    PermutationDiagram d → Equiv.Perm (Fin n)
  | _, _, .empty => 1
  | _, _, .wire => 1
  | _, _, .swap => Equiv.swap 0 1
  | _, _, .stack d e => sumPermutation d.permutation e.permutation
  | _, _, .compose d e => e.permutation * d.permutation
  | _, _, .cast h d => castPermutation h d.permutation

/-- Extraction is correct for every certified structural graph and every register width. -/
theorem PermutationDiagram.denote {n : Nat} {d : ZX n n} (p : PermutationDiagram d) :
    d.denote = wirePermutationMatrix p.permutation := by
  induction p with
  | empty => simp [permutation, ZX.denote]
  | wire => simp [permutation, ZX.denote]
  | swap => rfl
  | stack p q ih jh =>
    simpa only [ZX.denote_stack, ih, jh, permutation] using
      tensor_wirePermutationMatrix p.permutation q.permutation
  | compose p q ih jh =>
    simp only [ZX.denote_compose, ih, jh, permutation, wirePermutationMatrix_mul]
  | cast h p ih =>
    subst h
    simpa only [ZX.cast_rfl, permutation, castPermutation_rfl] using ih

/-- Equal extracted wire maps imply exact semantic equality, without losing scalar factors. -/
theorem PermutationDiagram.exact_of_permutation_eq {n : Nat} {d e : ZX n n}
    (p : PermutationDiagram d) (q : PermutationDiagram e)
    (h : p.permutation = q.permutation) : d.denote = e.denote := by
  rw [p.denote, q.denote, h]

end VyZX
