/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HeisenbergLogic.Measurement.Classical

/-! # Certified finite-support classical reasoning

Conditions are Boolean, while each referenced register has three observable lookup states:
absent, false, or true. Exhaustive finite-support checks therefore retain the source's partial
store semantics. Forgetting a register existentially quantifies these three lookup states and
supports sound overwrite updates without a freshness restriction.
-/

@[expose] public section

namespace HeisenbergLogic.Automation

open Measurement

/-- All partial-store valuations of a finite register list; unlisted registers remain absent. -/
def valuations : List Nat → List Store
  | [] => [Store.empty]
  | i :: is => (valuations is).flatMap fun s =>
      [Function.update s i none, Function.update s i (some false),
       Function.update s i (some true)]

/-- Every arbitrary store has a representative agreeing on the observed finite registers. -/
theorem valuations_complete (is : List Nat) (s : Store) :
    ∃ t ∈ valuations is, ∀ i ∈ is, t i = s i := by
  induction is with
  | nil => exact ⟨Store.empty, by simp [valuations], by simp⟩
  | cons i is ih =>
    obtain ⟨t, ht, h⟩ := ih
    refine ⟨Function.update t i (s i), ?_, ?_⟩
    · apply List.mem_flatMap.mpr
      refine ⟨t, ht, ?_⟩
      cases hs : s i with
      | none => simp
      | some b => cases b <;> simp
    · intro j hj
      by_cases hji : j = i
      · subst j; simp
      · rw [Function.update_of_ne hji]
        exact h j ((List.mem_cons.mp hj).resolve_left hji)

/-- Executable register occurrences; repeated occurrences are removed before enumeration. -/
def registers : ClassicalPred → List Nat
  | .truth | .falsity => []
  | .reg i _ => [i]
  | .conj a b | .disj a b => registers a ++ registers b
  | .neg a => registers a

@[simp] theorem mem_registers (p : ClassicalPred) (i : Nat) :
    i ∈ registers p ↔ i ∈ p.support := by
  induction p <;> simp_all [registers, ClassicalPred.support]

/-- The finite, executable register set used by one comparison. -/
def observed (p q : ClassicalPred) : List Nat := (registers p ++ registers q).eraseDups

@[simp] theorem mem_observed (p q : ClassicalPred) (i : Nat) :
    i ∈ observed p q ↔ i ∈ p.support ∪ q.support := by
  simp [observed]

/-- Decide equivalence on all partial stores by enumerating the actual finite support. -/
def classicalEq (p q : ClassicalPred) : Bool :=
  (valuations (observed p q)).all (fun s => decide (p.eval s = q.eval s))

/-- The finite classical checker is sound and complete for the partial-lookup semantics. -/
theorem classicalEq_iff (p q : ClassicalPred) :
    classicalEq p q = true ↔ ∀ s, p.eval s = q.eval s := by
  constructor
  · intro hc s
    obtain ⟨t, ht, hagree⟩ := valuations_complete (observed p q) s
    have he : p.eval t = q.eval t := of_decide_eq_true (List.all_eq_true.mp hc t ht)
    have hp : p.eval t = p.eval s := p.eval_eq_of_agree t s (by
      intro i hi
      exact hagree i ((mem_observed p q i).mpr (Finset.mem_union_left _ hi)))
    have hq : q.eval t = q.eval s := q.eval_eq_of_agree t s (by
      intro i hi
      exact hagree i ((mem_observed p q i).mpr (Finset.mem_union_right _ hi)))
    exact hp.symm.trans (he.trans hq)
  · intro h
    apply List.all_eq_true.mpr
    intro s _
    exact decide_eq_true (h s)

/-- A certified implication check, including absent register valuations. -/
def classicalImplies (p q : ClassicalPred) : Bool :=
  classicalEq (.disj (.neg p) q) .truth

theorem classicalImplies_sound {p q : ClassicalPred} (h : classicalImplies p q = true)
    (s : Store) (hp : p.eval s = true) : q.eval s = true := by
  have he := (classicalEq_iff _ _).mp h s
  simpa [hp] using he

/-- Substitute a chosen lookup state for one register. -/
def substitute (i : Nat) (value : Option Bool) : ClassicalPred → ClassicalPred
  | .truth => .truth
  | .falsity => .falsity
  | .reg j b => if j = i then
      if value = some b then .truth else .falsity
      else .reg j b
  | .conj a b => .conj (substitute i value a) (substitute i value b)
  | .disj a b => .disj (substitute i value a) (substitute i value b)
  | .neg a => .neg (substitute i value a)

@[simp] theorem substitute_eval (i : Nat) (v : Option Bool) (p : ClassicalPred) (s : Store) :
    (substitute i v p).eval s = p.eval (Function.update s i v) := by
  induction p with
  | truth => rfl
  | falsity => rfl
  | reg j b =>
    by_cases h : j = i
    · subst j
      cases v with
      | none => simp [substitute, ClassicalPred.eval]
      | some a => cases a <;> cases b <;> simp [substitute, ClassicalPred.eval]
    · simp [substitute, ClassicalPred.eval, h]
  | conj a b iha ihb => simp [substitute, iha, ihb]
  | disj a b iha ihb => simp [substitute, iha, ihb]
  | neg a iha => simp [substitute, iha]

/-- Existentially forget the previous contents of a register, retaining absence as a case. -/
def forgetCases (i : Nat) (p : ClassicalPred) : ClassicalPred :=
  .disj (substitute i none p)
    (.disj (substitute i (some false) p) (substitute i (some true) p))

/-- Any old satisfying store still satisfies the forgotten condition after a write. -/
theorem forgetCases_write (i : Nat) (p : ClassicalPred) (s : Store) (b : Bool)
    (hp : p.eval s = true) : (forgetCases i p).eval (s.write i b) = true := by
  have h : p.eval (Function.update (s.write i b) i (s i)) = true := by
    have he : Function.update (s.write i b) i (s i) = s := by
      funext j
      by_cases hj : j = i
      · subst j; simp
      · simp [Store.write, hj]
    simpa only [he] using hp
  cases hs : s i with
  | none => simp [forgetCases, ClassicalPred.eval_disj, substitute_eval, hs] at h ⊢; exact Or.inl h
  | some a =>
    cases a <;>
      simp [forgetCases, ClassicalPred.eval_disj, substitute_eval, hs] at h ⊢
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

/-- Forget an overwritten register, keeping a fresh condition literally unchanged. -/
def forget (i : Nat) (p : ClassicalPred) : ClassicalPred :=
  if i ∈ registers p then forgetCases i p else p

/-- The fresh-register path and the three-state overwrite path have the same soundness. -/
theorem forget_write (i : Nat) (p : ClassicalPred) (s : Store) (b : Bool)
    (hp : p.eval s = true) : (forget i p).eval (s.write i b) = true := by
  unfold forget
  split_ifs with hi
  · exact forgetCases_write i p s b hp
  · have hs : i ∉ p.support := fun h => hi ((mem_registers p i).mpr h)
    simpa only [ClassicalPred.eval_write_of_not_mem p s i b hs] using hp

end HeisenbergLogic.Automation
