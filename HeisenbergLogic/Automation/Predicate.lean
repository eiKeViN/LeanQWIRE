/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HeisenbergLogic.Predicate.Basic
public import HeisenbergLogic.Symbolic.Propagation
public import HeisenbergLogic.Symbolic.Equality

/-! # Executable additive quantum predicates

This exact syntax mirrors the source's computable atom/intersection/disjunction fragment.
It denotes the full semantic predicate language and permits genuine T-produced additive
assertions. Arbitrary complex operators and partitioned predicates remain semantic clients;
a verified implication or partition bridge can transport a computed result to them.
-/

@[expose] public section

namespace HeisenbergLogic.Automation

variable {n : Nat}

/-- Computable exact additive predicates, separate from their complex-operator denotation. -/
inductive QPredicate (n : Nat) where
  | atom (assertion : Symbolic.Assertion n)
  | cap (assertions : List (Symbolic.Assertion n))
  | cup (left right : QPredicate n)
  | bottom

namespace QPredicate

/-- Interpret the computable predicate in the common semantic predicate language. -/
noncomputable def denote : QPredicate n → Predicate n
  | .atom a => .atom a.denote
  | .cap as => .cap (as.map Symbolic.Assertion.denote)
  | .cup a b => .cup a.denote b.denote
  | .bottom => .bottom

/-- Propagate a finite list of exact additive assertions using the actual symbolic transformer. -/
def forwardAssertions (c : SQIR.Circuit n) :
    List (Symbolic.Assertion n) → Option (List (Symbolic.Assertion n))
  | [] => some []
  | a :: as => do
      let b ← Symbolic.forward c a
      let bs ← forwardAssertions c as
      pure (b :: bs)

theorem forwardAssertions_sound {c : SQIR.Circuit n}
    {as bs : List (Symbolic.Assertion n)} (h : forwardAssertions c as = some bs) :
    TripleAll c (as.map Symbolic.Assertion.denote) (bs.map Symbolic.Assertion.denote) := by
  induction as generalizing bs with
  | nil =>
    simp only [forwardAssertions, Option.some.injEq] at h
    cases h
    exact TripleAll.nil c
  | cons a as ih =>
    cases hb : Symbolic.forward c a with
    | none => simp [forwardAssertions, hb] at h
    | some b =>
      cases hbs : forwardAssertions c as with
      | none => simp [forwardAssertions, hb, hbs] at h
      | some bs' =>
        simp only [forwardAssertions, hb, hbs, bind, Option.bind, pure,
          Option.some.injEq] at h
        cases h
        exact TripleAll.cons (Symbolic.forward_triple hb) (ih hbs)

/-- Compute the exact output atom/intersection/disjunction of an actual SQIR circuit. -/
def forward (c : SQIR.Circuit n) : QPredicate n → Option (QPredicate n)
  | .atom a => (Symbolic.forward c a).map .atom
  | .cap as => (forwardAssertions c as).map .cap
  | .cup p q => do
      let p' ← forward c p
      let q' ← forward c q
      pure (.cup p' q')
  | .bottom => some .bottom

/-- Transparent proof view of list propagation, using the certified collector reference. -/
def forwardAssertionsReference (c : SQIR.Circuit n) :
    List (Symbolic.Assertion n) → Option (List (Symbolic.Assertion n))
  | [] => some []
  | a :: as => do
      let b ← Symbolic.forwardReference c a
      let bs ← forwardAssertionsReference c as
      pure (b :: bs)

theorem forwardAssertions_eq_reference (c : SQIR.Circuit n)
    (as : List (Symbolic.Assertion n)) :
    forwardAssertions c as = forwardAssertionsReference c as := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp only [forwardAssertions, forwardAssertionsReference, Symbolic.forward_eq_reference, ih]

/-- Kernel-evaluable view of exact predicate propagation, with the same actual outputs. -/
def forwardReference (c : SQIR.Circuit n) : QPredicate n → Option (QPredicate n)
  | .atom a => (Symbolic.forwardReference c a).map .atom
  | .cap as => (forwardAssertionsReference c as).map .cap
  | .cup p q => do
      let p' ← forwardReference c p
      let q' ← forwardReference c q
      pure (.cup p' q')
  | .bottom => some .bottom

theorem forward_eq_reference (c : SQIR.Circuit n) (p : QPredicate n) :
    forward c p = forwardReference c p := by
  induction p with
  | atom a => simp only [forward, forwardReference, Symbolic.forward_eq_reference]
  | cap as => simp only [forward, forwardReference, forwardAssertions_eq_reference]
  | cup p q ihp ihq => simp only [forward, forwardReference, ihp, ihq]
  | bottom => rfl

/-- Universal forward soundness on the common semantic predicate meaning. -/
theorem forward_sound {c : SQIR.Circuit n} {p q : QPredicate n}
    (h : forward c p = some q) : Predicate.Triple c p.denote q.denote := by
  induction p generalizing q with
  | atom a =>
    cases hb : Symbolic.forward c a with
    | none => simp [forward, hb] at h
    | some b =>
      simp only [forward, hb, Option.map_some, Option.some.injEq] at h
      cases h
      exact Symbolic.forward_triple hb
  | cap as =>
    cases hb : forwardAssertions c as with
    | none => simp [forward, hb] at h
    | some bs =>
      simp only [forward, hb, Option.map_some, Option.some.injEq] at h
      cases h
      exact forwardAssertions_sound hb
  | cup p r ihp ihr =>
    cases hp : forward c p with
    | none => simp [forward, hp] at h
    | some p' =>
      cases hr : forward c r with
      | none => simp [forward, hp, hr] at h
      | some r' =>
        simp only [forward, hp, hr, bind, Option.bind, pure, Option.some.injEq] at h
        cases h
        exact Predicate.Triple.cup (ihp hp) (ihr hr)
  | bottom =>
    simp only [forward, Option.some.injEq] at h
    cases h
    intro ψ hψ
    exact hψ.elim

/-- Sufficient predicate entailment with order-independent exact atom comparison.
Intersections may discard extra actual constraints. Disjunction shape is compared recursively. -/
def entailsCheck : QPredicate n → QPredicate n → Bool
  | .atom a, .atom b => Symbolic.Equality.check a b
  | .cap as, .cap bs => bs.all (fun b => as.any (fun a => Symbolic.Equality.check a b))
  | .cup p q, .cup r s => entailsCheck p r && entailsCheck q s
  | .bottom, _ => true
  | _, _ => false

/-- Transparent reference comparison for closed kernel certificates. -/
def entailsCheckReference : QPredicate n → QPredicate n → Bool
  | .atom a, .atom b => if a.collectTerms = b.collectTerms then true else
      decide (Symbolic.Equality.canonicalReference a = Symbolic.Equality.canonicalReference b)
  | .cap as, .cap bs => bs.all (fun b => as.any (fun a =>
      if a.collectTerms = b.collectTerms then true else
        decide (Symbolic.Equality.canonicalReference a = Symbolic.Equality.canonicalReference b)))
  | .cup p q, .cup r s => entailsCheckReference p r && entailsCheckReference q s
  | .bottom, _ => true
  | _, _ => false

/-- Fast runtime sorting and the transparent closed-certificate reference agree exactly. -/
theorem entailsCheck_eq_reference (p q : QPredicate n) :
    entailsCheck p q = entailsCheckReference p q := by
  induction p generalizing q <;> cases q <;>
    simp_all only [entailsCheck, entailsCheckReference, Symbolic.Equality.check_eq_reference]

/-- Accepted predicate comparisons have genuine semantic implication. -/
theorem entailsCheck_sound {p q : QPredicate n} (h : entailsCheck p q = true) :
    Predicate.Entails p.denote q.denote := by
  induction p generalizing q with
  | atom a =>
    cases q with
    | atom b =>
      have he := Symbolic.Equality.check_sound h
      intro ψ hψ
      simpa only [denote, ← he] using hψ
    | cap bs => simp [entailsCheck] at h
    | cup r s => simp [entailsCheck] at h
    | bottom => simp [entailsCheck] at h
  | cap as =>
    cases q with
    | cap bs =>
      intro ψ hψ A hA
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hA
      obtain ⟨a, ha, he⟩ := List.any_eq_true.mp (List.all_eq_true.mp h b hb)
      rw [← Symbolic.Equality.check_sound he]
      exact hψ _ (List.mem_map.mpr ⟨a, ha, rfl⟩)
    | atom b => simp [entailsCheck] at h
    | cup r s => simp [entailsCheck] at h
    | bottom => simp [entailsCheck] at h
  | cup p r ihp ihr =>
    cases q with
    | cup q s =>
      obtain ⟨hp, hr⟩ := Bool.and_eq_true_iff.mp h
      exact Predicate.Entails.cup (ihp hp) (ihr hr)
    | atom b => simp [entailsCheck] at h
    | cap bs => simp [entailsCheck] at h
    | bottom => simp [entailsCheck] at h
  | bottom => exact Predicate.Entails.bottom _

/-- Compute and compare an exact additive postcondition. -/
def check (c : SQIR.Circuit n) (p q : QPredicate n) : Bool :=
  match forward c p with
  | none => false
  | some actual => entailsCheck actual q

/-- Expose the proved transparent comparison when checking a closed certificate in the kernel. -/
theorem check_eq_reference (c : SQIR.Circuit n) (p q : QPredicate n) :
    check c p q = match forwardReference c p with
      | none => false
      | some actual => entailsCheckReference actual q := by
  unfold check
  rw [forward_eq_reference]
  split <;> simp only [entailsCheck_eq_reference]

/-- The exact predicate verifier proves a semantic Hoare triple. -/
theorem check_sound {c : SQIR.Circuit n} {p q : QPredicate n}
    (h : check c p q = true) : Predicate.Triple c p.denote q.denote := by
  unfold check at h
  cases hf : forward c p with
  | none => simp [hf] at h
  | some actual =>
    have he : entailsCheck actual q = true := by simpa only [hf] using h
    exact (forward_sound hf).consequence (Predicate.Entails.refl _) (entailsCheck_sound he)

/-- A checked computation may finish at any semantic postcondition, including a partitioned
`Sep` predicate, once its explicit semantic implication has been proved. -/
theorem check_sound_of_entails {c : SQIR.Circuit n} {p q : QPredicate n} {post : Predicate n}
    (h : check c p q = true) (hpost : Predicate.Entails q.denote post) :
    Predicate.Triple c p.denote post :=
  (check_sound h).consequence (Predicate.Entails.refl _) hpost

end QPredicate
end HeisenbergLogic.Automation
