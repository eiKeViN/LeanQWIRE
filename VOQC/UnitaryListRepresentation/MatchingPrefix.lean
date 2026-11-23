/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VOQC.UnitaryListRepresentation.UnitaryListMatching

/-! # Source common-common matching with operand blacklisting

An unmatched instruction blacklists every operand, preventing later overlapping
instructions from being pulled in front of it. Independent instructions may still
match. The returned common need not be a contiguous list common.
-/

@[expose] public section
namespace VOQC.UnitaryList
open SQIR
set_option backward.isDefEq.respectTransparency false

structure Matching {n : Nat} (left right : Circuit n) (blocked : Finset (Fin n)) where
  common : Circuit n
  leftRest : Circuit n
  rightRest : Circuit n
  left_correct : Circuit.matrix left = Circuit.matrix (common ++ leftRest)
  right_correct : Circuit.matrix right = Circuit.matrix (common ++ rightRest)
  prefix_sublist : common.Sublist left
  left_sublist : leftRest.Sublist left
  right_sublist : rightRest.Sublist right
  fresh : ∀ g ∈ common, Disjoint g.support blocked

def keepHead {n : Nat} (g : Gate n) (tail right : Circuit n) (blocked : Finset (Fin n))
    (s : Matching tail right (blocked ∪ g.support)) : Matching (g::tail) right blocked where
  common := s.common
  leftRest := g::s.leftRest
  rightRest := s.rightRest
  left_correct := by
    have hc : Commute g.matrix (Circuit.matrix s.common) :=
      Rewrite.gate_commute_matrix g s.common (fun a ha => Gate.matrix_commute _ _
        ((s.fresh a ha).mono_right Finset.subset_union_right).symm)
    rw [Circuit.matrix_cons,s.left_correct]
    simpa only [Circuit.matrix_append,Circuit.matrix_cons,mul_assoc] using
      congrArg (fun U => Circuit.matrix s.leftRest * U) hc.symm.eq
  right_correct := s.right_correct
  prefix_sublist := s.prefix_sublist.trans (List.sublist_cons_self g tail)
  left_sublist := s.left_sublist.cons_cons g
  right_sublist := s.right_sublist
  fresh := fun a ha => (s.fresh a ha).mono_right Finset.subset_union_left

def matchHead {n : Nat} (g : Gate n) (tail right : Circuit n)
    (blocked : Finset (Fin n)) (hg : Disjoint g.support blocked)
    (r : Hadamard.Removal [g] right) (s : Matching tail r.rest blocked) :
    Matching (g::tail) right blocked where
  common := g::s.common
  leftRest := s.leftRest
  rightRest := s.rightRest
  left_correct := by
    rw [Circuit.matrix_cons,s.left_correct]
    simp only [List.cons_append,Circuit.matrix_cons,Circuit.matrix_append,mul_assoc]
  right_correct := by
    rw [r.correct]
    simp only [List.singleton_append,Circuit.matrix_cons]
    rw [s.right_correct]
    simp only [List.cons_append,Circuit.matrix_cons,Circuit.matrix_append,mul_assoc]
  prefix_sublist := s.prefix_sublist.cons_cons g
  left_sublist := s.left_sublist.trans (List.sublist_cons_self g tail)
  right_sublist := s.right_sublist.trans r.sublist
  fresh := by
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ht
    · exact hg
    · exact s.fresh a ht

/-- Executable source get_matching_prefix, processing the left list in order. -/
def matchingPrefix {n : Nat} (blocked : Finset (Fin n)) :
    (left right : Circuit n) → Matching left right blocked
  | [],right => ⟨[],[],right,rfl,rfl,List.Sublist.refl _,List.Sublist.refl _,
      List.Sublist.refl _,by simp⟩
  | g::tail,right =>
    if hg : Disjoint g.support blocked then
      match takeGate g right with
      | none => keepHead g tail right blocked (matchingPrefix (blocked ∪ g.support) tail right)
      | some r => matchHead g tail right blocked hg r (matchingPrefix blocked tail r.rest)
    else keepHead g tail right blocked (matchingPrefix (blocked ∪ g.support) tail right)

end UnitaryList
open SQIR

/-- Common common, the unmatched left remainder, and the unmatched right remainder. -/
def getMatchingPrefix {n : Nat} (left right : Circuit n) : Circuit n × Circuit n × Circuit n :=
  let r := UnitaryList.matchingPrefix ∅ left right
  (r.common,r.leftRest,r.rightRest)

theorem getMatchingPrefix_correct {n : Nat} (left right : Circuit n) :
    Circuit.matrix left = Circuit.matrix
      ((getMatchingPrefix left right).1 ++ (getMatchingPrefix left right).2.1) ∧
    Circuit.matrix right = Circuit.matrix
      ((getMatchingPrefix left right).1 ++ (getMatchingPrefix left right).2.2) :=
  ⟨(UnitaryList.matchingPrefix ∅ left right).left_correct,
    (UnitaryList.matchingPrefix ∅ left right).right_correct⟩

end VOQC
