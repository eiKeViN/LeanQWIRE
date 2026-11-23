/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VOQC.UnitaryListRepresentation.Matching
public import VOQC.UnitaryListRepresentation.Rewrite
public import VOQC.GateCancellation.PhaseCancellation
public import SQIR.UnitarySem.PhaseEquivalence

/-! # Lossless gapped-prefix matching for Hadamard reduction -/

@[expose] public section
namespace VOQC.Hadamard
open SQIR
set_option backward.isDefEq.respectTransparency false

theorem unary_noRef_commute {n : Nat} (g : Gate n) (q : Fin n) (l : Circuit n)
    (hg : g.support = {q}) (hl : NoRef q l) : Commute g.matrix (Circuit.matrix l) := by
  apply Rewrite.gate_commute_matrix
  intro a ha
  apply Gate.matrix_commute
  rw [hg]
  exact Finset.disjoint_singleton_left.mpr (hl a ha)

theorem respects_sublist {n : Nat} (edge : Fin n → Fin n → Prop) {l r : Circuit n}
    (h : l.Sublist r) (hr : Respects edge r) : Respects edge l :=
  fun g hg => hr g (h.subset hg)

theorem noRef_sublist {n : Nat} (q : Fin n) {l r : Circuit n}
    (h : l.Sublist r) (hr : NoRef q r) : NoRef q l := fun g hg => hr g (h.subset hg)

structure Removal {n : Nat} (pattern input : Circuit n) where
  rest : Circuit n
  correct : Circuit.matrix input = Circuit.matrix (pattern ++ rest)
  length : input.length = pattern.length + rest.length
  sublist : rest.Sublist input

def takeUnary {n : Nat} (q : Fin n) (expected : Gate n) (hg : expected.support = {q})
    (input : Circuit n) : Option (Removal [expected] input) := do
  let m ← nextOn q input
  if he : m.gate = expected then
    some ⟨m.before ++ m.rest,by
      conv_lhs => rw [m.reconstruct,he]
      have hc := unary_noRef_commute expected q m.before hg m.skipped
      simpa only [List.singleton_append,Circuit.matrix_append,Circuit.matrix_cons,mul_assoc]
        using congrArg (fun U => Circuit.matrix m.rest * U) hc.eq,
      by have hh := congrArg List.length m.reconstruct; simp only [List.length_append,List.length_cons,List.length_nil] at hh ⊢; omega,
      by simpa only [m.reconstruct] using List.Sublist.append (List.Sublist.refl m.before)
          (List.sublist_cons_self m.gate m.rest)⟩
  else none

def removeOne {n : Nat} (g : Gate n) (input : Circuit n) : Option (Removal [g] input) :=
  match g with
      | .h q => takeUnary q (.h q) rfl input
      | .x q => takeUnary q (.x q) rfl input
      | .z q => takeUnary q (.z q) rfl input
      | .phase a q => takeUnary q (.phase a q) rfl input
      | .cx .. => none

/-- Source remove_prefix: each expected unary gate is the next gate on its own wire. -/
def removePrefix {n : Nat} : (pattern input : Circuit n) → Option (Removal pattern input)
  | [],input => some ⟨input,rfl,by simp,List.Sublist.refl _⟩
  | g::pattern,input => do
    let r ← removeOne g input
    let s ← removePrefix pattern r.rest
    some ⟨s.rest,by
      conv_lhs => rw [r.correct]
      simpa only [List.singleton_append,Circuit.matrix_cons,Circuit.matrix_append,mul_assoc]
        using congrArg (fun U => U * g.matrix) s.correct,
      by have hr := r.length; have hs := s.length; simp only [List.length_cons,List.length_nil] at *; omega,
      s.sublist.trans r.sublist⟩

structure Last {n : Nat} (q : Fin n) (input : Circuit n) where
  before : Circuit n
  gate : Gate n
  after : Circuit n
  reconstruct : input = before ++ gate :: after
  skipped : NoRef q after

def lastOn {n : Nat} (q : Fin n) (input : Circuit n) : Option (Last q input) := do
  let m ← nextOn q input.reverse
  some ⟨m.rest.reverse,m.gate,m.before.reverse,by
    have h := congrArg List.reverse m.reconstruct
    simpa only [List.reverse_reverse,List.reverse_append,List.reverse_cons,
      List.append_assoc,List.singleton_append] using h,
    by intro g hg; exact m.skipped g (by simpa using hg)⟩

structure LastRemoval {n : Nat} (expected : Gate n) (input : Circuit n) where
  rest : Circuit n
  correct : Circuit.matrix input = Circuit.matrix (rest ++ [expected])
  length : input.length = rest.length + 1
  sublist : rest.Sublist input

/-- The source's last_single_qubit_gate, with an explicit non-reference suffix guard. -/
def takeLastUnary {n : Nat} (q : Fin n) (expected : Gate n) (hg : expected.support = {q})
    (input : Circuit n) : Option (LastRemoval expected input) := do
  let m ← lastOn q input
  if he : m.gate = expected then
    some ⟨m.before ++ m.after,by
      conv_lhs => rw [m.reconstruct,he]
      have hc := unary_noRef_commute expected q m.after hg m.skipped
      simpa only [Circuit.matrix_append,Circuit.matrix_cons,Circuit.matrix_nil,one_mul,mul_assoc]
        using congrArg (fun U => U * Circuit.matrix m.before) hc.symm.eq,
      by have hh := congrArg List.length m.reconstruct; simp only [List.length_append,List.length_cons] at hh ⊢; omega,
      by simpa only [m.reconstruct] using List.Sublist.append (List.Sublist.refl m.before)
          (List.sublist_cons_self m.gate m.after)⟩
  else none

end VOQC.Hadamard
