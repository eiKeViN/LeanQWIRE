/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VyZX.CoreRules.CapCupRules
public import VyZX.CoreRules.StateRules
public import VyZX.CoreData.Triangle

/-! # Controlled-state addition in the original ZX language

A triangle-based branch splitter sends zero to |00⟩ and one to |01⟩+|10⟩.
Green register copying and its transpose implement coordinatewise products.
No addition or arbitrary-matrix constructor is added to the diagram grammar.
-/
@[expose] public section
namespace VyZX
open SQIR
open scoped Matrix BigOperators
namespace ZX

/-- Copy every computational bit into two contiguous, same-order output blocks. -/
def registerCopy : (n : Nat) → ZX n (n+n)
  | 0 => .empty
  | n+1 => (((zSpider 1 2 0).stack (registerCopy n)).compose
      (ofWireEquiv (pairExtendEquiv n) (by omega))).cast (Nat.add_comm 1 n) rfl

/-- Pairwise green merging of two same-order register blocks. -/
def registerMerge (n : Nat) : ZX (n+n) n := (registerCopy n).transpose

/-- The source triangle word before its explicit √2 normalization. -/
noncomputable def sumBranchCore : ZX 1 2 :=
  (((zSpider 1 2 0).compose ((xSpider 1 2 0).stack triangleLeft)).compose
    (wire.stack (zSpider 2 1 0)))

noncomputable def sumSplitter : ZX 1 2 :=
  (scalarSqrt2.stack sumBranchCore).cast (Nat.zero_add 1) (Nat.zero_add 2)

/-- Sum of controlled states, built from the source splitter and green merging. -/
noncomputable def sumControlizer {n : Nat} (c₀ c₁ : ZX 1 n) : ZX 1 n :=
  (sumSplitter.compose (c₀.stack c₁)).compose (registerMerge n)

end ZX
end VyZX
