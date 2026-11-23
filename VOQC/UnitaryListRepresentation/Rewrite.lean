/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.UnitarySem.Basic

/-! # Certified exact circuit rewrites

The runtime payload is a gate list. Its certificate records exact amplitude semantics and a
nonincreasing gate count. Certificates compose and lift into arbitrary sequential contexts.
Commuting a gate across a prefix is supported both through a general matrix commutation proof
and through disjoint operand supports.
-/

@[expose] public section

namespace VOQC.Rewrite

open SQIR

/-- A completed rewrite with exact semantics and no increase in primitive gate count. -/
structure Certified {n : Nat} (input : Circuit n) where
  output : Circuit n
  correct : Circuit.matrix output = Circuit.matrix input
  length_le : output.length ≤ input.length

namespace Certified

/-- Package a proved local equation and its gate-count bound. -/
def ofEq {n : Nat} (input output : Circuit n)
    (correct : Circuit.matrix output = Circuit.matrix input)
    (length_le : output.length ≤ input.length) : Certified input :=
  ⟨output, correct, length_le⟩

/-- The unchanged circuit is a certified rewrite. -/
def refl {n : Nat} (input : Circuit n) : Certified input :=
  ⟨input, rfl, Nat.le_refl _⟩

/-- Completed optimization stages compose without repeating their semantic proof. -/
def trans {n : Nat} {input : Circuit n} (first : Certified input)
    (second : Certified first.output) : Certified input :=
  ⟨second.output, second.correct.trans first.correct,
    second.length_le.trans first.length_le⟩

/-- Lift a local rewrite into an arbitrary prefix and suffix of the same register. -/
def context {n : Nat} {input : Circuit n} (pre suffix : Circuit n)
    (cert : Certified input) : Certified (pre ++ input ++ suffix) where
  output := pre ++ cert.output ++ suffix
  correct := by simp only [Circuit.matrix_append, cert.correct]
  length_le := by
    simp only [List.length_append]
    exact Nat.add_le_add_right (Nat.add_le_add_left cert.length_le _) _

/-- Apply independent certified rewrites to two sequential components. -/
def append {n : Nat} {left right : Circuit n} (l : Certified left) (r : Certified right) :
    Certified (left ++ right) where
  output := l.output ++ r.output
  correct := by simp only [Circuit.matrix_append, l.correct, r.correct]
  length_le := by simpa only [List.length_append] using Nat.add_le_add l.length_le r.length_le

end Certified

/-- A gate commutes with a whole prefix if it commutes with every instruction there. -/
theorem gate_commute_matrix {n : Nat} (g : Gate n) (pre : Circuit n)
    (h : ∀ a ∈ pre, Commute g.matrix a.matrix) :
    Commute g.matrix (Circuit.matrix pre) := by
  induction pre with
  | nil => exact Commute.one_right _
  | cons a tail ih =>
    exact (ih (fun b hb => h b (List.mem_cons_of_mem a hb))).mul_right
      (h a (List.mem_cons_self))

/-- Pulling a commuting gate to the front preserves its exact matrix, including global phase. -/
theorem pull_matrix {n : Nat} (g : Gate n) (pre : Circuit n)
    (h : Commute g.matrix (Circuit.matrix pre)) :
    Circuit.matrix (g :: pre) = Circuit.matrix (pre ++ [g]) := by
  simp only [Circuit.matrix_cons, Circuit.matrix_append, Circuit.matrix_nil, one_mul]
  exact h.eq.symm

/-- Pushing a commuting gate to the back is the converse exact rewrite. -/
theorem push_matrix {n : Nat} (g : Gate n) (pre : Circuit n)
    (h : Commute g.matrix (Circuit.matrix pre)) :
    Circuit.matrix (pre ++ [g]) = Circuit.matrix (g :: pre) :=
  (pull_matrix g pre h).symm

namespace Certified

def pullOfCommute {n : Nat} (g : Gate n) (pre : Circuit n)
    (h : Commute g.matrix (Circuit.matrix pre)) : Certified (pre ++ [g]) where
  output := g :: pre
  correct := pull_matrix g pre h
  length_le := by simp

def pushOfCommute {n : Nat} (g : Gate n) (pre : Circuit n)
    (h : Commute g.matrix (Circuit.matrix pre)) : Certified (g :: pre) where
  output := pre ++ [g]
  correct := push_matrix g pre h
  length_le := by simp

/-- Disjoint support certificates give a directly usable prefix-pulling rewrite. -/
def pull {n : Nat} (g : Gate n) (pre : Circuit n)
    (h : ∀ a ∈ pre, Disjoint g.support a.support) : Certified (pre ++ [g]) :=
  pullOfCommute g pre (gate_commute_matrix g pre
    (fun a ha => Gate.matrix_commute g a (h a ha)))

/-- Disjoint support certificates likewise allow prefix pushing. -/
def push {n : Nat} (g : Gate n) (pre : Circuit n)
    (h : ∀ a ∈ pre, Disjoint g.support a.support) : Certified (g :: pre) :=
  pushOfCommute g pre (gate_commute_matrix g pre
    (fun a ha => Gate.matrix_commute g a (h a ha)))

end Certified

end VOQC.Rewrite
