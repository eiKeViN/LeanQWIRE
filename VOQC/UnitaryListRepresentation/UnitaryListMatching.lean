/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VOQC.HadamardReduction.Matching

/-! # Executable support-aware source prefix and suffix removal -/

@[expose] public section
namespace VOQC.UnitaryList
open SQIR
set_option backward.isDefEq.respectTransparency false

structure NextSupport {n : Nat} (support : Finset (Fin n)) (input : Circuit n) where
  before : Circuit n
  gate : Gate n
  rest : Circuit n
  reconstruct : input = before ++ gate::rest
  skipped : ∀ g ∈ before, Disjoint support g.support

def nextSupport {n : Nat} (support : Finset (Fin n)) :
    (input : Circuit n) → Option (NextSupport support input)
  | [] => none
  | g::tail =>
    if h : Disjoint support g.support then
      match nextSupport support tail with
      | none => none
      | some m => some ⟨g::m.before,m.gate,m.rest,
          by simp only [List.cons_append]; rw [← m.reconstruct],
          by intro a ha; rcases List.mem_cons.mp ha with rfl | ht
             · exact h
             · exact m.skipped a ht⟩
    else some ⟨[],g,tail,rfl,by simp⟩

abbrev Removal := @Hadamard.Removal

/-- Match the first instruction touching either endpoint, retaining its orientation. -/
def takeGate {n : Nat} (expected : Gate n) (input : Circuit n) :
    Option (Hadamard.Removal [expected] input) := do
  let m ← nextSupport expected.support input
  if he : m.gate = expected then
    some ⟨m.before ++ m.rest,by
      conv_lhs => rw [m.reconstruct,he]
      have hc := Rewrite.gate_commute_matrix expected m.before
        (fun g hg => Gate.matrix_commute _ _ (m.skipped g hg))
      simpa only [List.singleton_append,Circuit.matrix_append,Circuit.matrix_cons,mul_assoc]
        using congrArg (fun U => Circuit.matrix m.rest * U) hc.eq,
      by have hh := congrArg List.length m.reconstruct
         simp only [List.length_append,List.length_cons,List.length_nil] at hh ⊢; omega,
      by simpa only [m.reconstruct] using List.Sublist.append (List.Sublist.refl m.before)
          (List.sublist_cons_self m.gate m.rest)⟩
  else none

def removePrefixCertified {n : Nat} :
    (pattern input : Circuit n) → Option (Hadamard.Removal pattern input)
  | [],input => some ⟨input,rfl,by simp,List.Sublist.refl _⟩
  | g::pattern,input => do
    let r ← takeGate g input
    let s ← removePrefixCertified pattern r.rest
    some ⟨s.rest,by
      conv_lhs => rw [r.correct]
      simpa only [List.singleton_append,Circuit.matrix_cons,Circuit.matrix_append,mul_assoc]
        using congrArg (fun U => U * g.matrix) s.correct,
      by have hr := r.length; have hs := s.length
         simp only [List.length_cons,List.length_nil] at *; omega,
      s.sublist.trans r.sublist⟩

structure SuffixRemoval {n : Nat} (pattern input : Circuit n) where
  rest : Circuit n
  correct : Circuit.matrix input = Circuit.matrix (rest ++ pattern)
  length : input.length = rest.length + pattern.length
  sublist : rest.Sublist input

def takeLastGate {n : Nat} (expected : Gate n) (input : Circuit n) :
    Option (SuffixRemoval [expected] input) := do
  let m ← nextSupport expected.support input.reverse
  if he : m.gate = expected then
    let before := m.rest.reverse
    let after := m.before.reverse
    have reconstruct : input = before ++ expected::after := by
      have h := congrArg List.reverse m.reconstruct
      simpa only [List.reverse_reverse,List.reverse_append,List.reverse_cons,
        List.append_assoc,List.singleton_append,he] using h
    some ⟨before ++ after,by
      conv_lhs => rw [reconstruct]
      have hc := Rewrite.gate_commute_matrix expected after (fun g hg =>
        Gate.matrix_commute _ _ (m.skipped g (by simpa only [after,List.mem_reverse] using hg)))
      simpa only [Circuit.matrix_append,Circuit.matrix_cons,Circuit.matrix_nil,one_mul,mul_assoc]
        using congrArg (fun U => U * Circuit.matrix before) hc.symm.eq,
      by have hh := congrArg List.length reconstruct
         simp only [List.length_append,List.length_cons,List.length_nil] at hh ⊢; omega,
      by simpa only [reconstruct] using List.Sublist.append (List.Sublist.refl before)
          (List.sublist_cons_self expected after)⟩
  else none

def removeSuffixReverse {n : Nat} :
    (reversePattern input : Circuit n) → Option (SuffixRemoval reversePattern.reverse input)
  | [],input => some ⟨input,by simp,by simp,List.Sublist.refl _⟩
  | g::pattern,input => do
    let r ← takeLastGate g input
    let s ← removeSuffixReverse pattern r.rest
    some ⟨s.rest,by
      conv_lhs => rw [r.correct]
      simpa only [List.reverse_cons,Circuit.matrix_append,mul_assoc] using
        congrArg (fun U => Circuit.matrix [g] * U) s.correct,
      by have hr := r.length; have hs := s.length
         simp only [List.length_cons,List.length_nil,List.length_reverse] at *; omega,
      s.sublist.trans r.sublist⟩

def removeSuffixCertified {n : Nat} (pattern input : Circuit n) :
    Option (SuffixRemoval pattern input) := by
  simpa only [List.reverse_reverse] using removeSuffixReverse pattern.reverse input

end UnitaryList
open SQIR

def removePrefix {n : Nat} (input pattern : Circuit n) : Option (Circuit n) :=
  (UnitaryList.removePrefixCertified pattern input).map (·.rest)

def removeSuffix {n : Nat} (input pattern : Circuit n) : Option (Circuit n) :=
  (UnitaryList.removeSuffixCertified pattern input).map (·.rest)

theorem removePrefix_correct {n : Nat} {input pattern out : Circuit n}
    (h : removePrefix input pattern = some out) :
    Circuit.matrix input = Circuit.matrix (pattern ++ out) := by
  cases hc : UnitaryList.removePrefixCertified pattern input with
  | none => simp [removePrefix,hc] at h
  | some r =>
    have ho : r.rest = out := by simpa [removePrefix,hc] using h
    simpa only [ho] using r.correct

theorem removeSuffix_correct {n : Nat} {input pattern out : Circuit n}
    (h : removeSuffix input pattern = some out) :
    Circuit.matrix input = Circuit.matrix (out ++ pattern) := by
  cases hc : UnitaryList.removeSuffixCertified pattern input with
  | none => simp [removeSuffix,hc] at h
  | some r =>
    have ho : r.rest = out := by simpa [removeSuffix,hc] using h
    simpa only [ho] using r.correct

theorem removePrefix_sublist {n : Nat} {input pattern out : Circuit n}
    (h : removePrefix input pattern = some out) : out.Sublist input := by
  cases hc : UnitaryList.removePrefixCertified pattern input with
  | none => simp [removePrefix,hc] at h
  | some r =>
    have ho : r.rest = out := by simpa [removePrefix,hc] using h
    simpa only [ho] using r.sublist

theorem removeSuffix_sublist {n : Nat} {input pattern out : Circuit n}
    (h : removeSuffix input pattern = some out) : out.Sublist input := by
  cases hc : UnitaryList.removeSuffixCertified pattern input with
  | none => simp [removeSuffix,hc] at h
  | some r =>
    have ho : r.rest = out := by simpa [removeSuffix,hc] using h
    simpa only [ho] using r.sublist

theorem removePrefix_length {n : Nat} {input pattern out : Circuit n}
    (h : removePrefix input pattern = some out) : input.length = pattern.length + out.length := by
  cases hc : UnitaryList.removePrefixCertified pattern input with
  | none => simp [removePrefix,hc] at h
  | some r =>
    have ho : r.rest = out := by simpa [removePrefix,hc] using h
    simpa only [ho] using r.length

/-- Source pattern replacement retains every skipped independent instruction. -/
def replacePattern {n : Nat} (input pattern replacement : Circuit n) : Option (Circuit n) :=
  (removePrefix input pattern).map (fun rest => replacement ++ rest)

theorem replacePattern_phaseEquivalent {n : Nat} {input pattern replacement out : Circuit n}
    (hpat : Circuit.PhaseEquivalent pattern replacement)
    (h : replacePattern input pattern replacement = some out) : Circuit.PhaseEquivalent out input := by
  cases hr : removePrefix input pattern with
  | none => simp [replacePattern,hr] at h
  | some rest =>
    have ho : replacement ++ rest = out := by simpa [replacePattern,hr] using h
    rw [← ho]
    exact (hpat.symm.append (Circuit.PhaseEquivalent.refl rest)).trans
      (Circuit.PhaseEquivalent.of_matrix_eq (removePrefix_correct hr).symm)

theorem replacePattern_length_le {n : Nat} {input pattern replacement out : Circuit n}
    (hlen : replacement.length ≤ pattern.length)
    (h : replacePattern input pattern replacement = some out) : out.length ≤ input.length := by
  cases hr : removePrefix input pattern with
  | none => simp [replacePattern,hr] at h
  | some rest =>
    have ho : replacement ++ rest = out := by simpa [replacePattern,hr] using h
    have hh := removePrefix_length hr
    rw [← ho,List.length_append]
    omega

/-- Source equality test modulo independent gate ordering. -/
def equalb {n : Nat} (input expected : Circuit n) : Bool :=
  match removePrefix input expected with
  | some [] => true
  | _ => false

theorem equalb_correct {n : Nat} {input expected : Circuit n} (h : equalb input expected = true) :
    Circuit.matrix input = Circuit.matrix expected := by
  cases hr : removePrefix input expected with
  | none => simp [equalb,hr] at h
  | some rest =>
    cases rest with
    | nil => simpa only [List.append_nil] using removePrefix_correct hr
    | cons g tail => simp [equalb,hr] at h

end VOQC
