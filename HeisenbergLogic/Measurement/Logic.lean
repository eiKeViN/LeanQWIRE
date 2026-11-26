/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HeisenbergLogic.Measurement.Program
public import HeisenbergLogic.Measurement.Update

/-! # Hoare rules for unnormalized classical/quantum branches

A branch assertion combines one classical condition with a conjunction of operator fixed-point
constraints. Zero vectors satisfy every individual branch assertion; a disjunction still needs
an actual member, so the empty assertion is false even on a zero branch. Program execution keeps
both measurement branches and their unnormalized vectors.

The rules compose actual program execution, reuse unitary `TripleAll` judgments, and connect
phase-aware generator measurement updates to classical outcome assignments. The measurement
rule requires that the written register not occur in the old classical condition.
-/

@[expose] public section

namespace HeisenbergLogic.Measurement

variable {n : Nat}

/-- One classical condition and a conjunction of quantum fixed-point constraints. -/
structure BranchAssertion (n : Nat) where
  condition : ClassicalPred
  quantum : List (Operator n)

namespace BranchAssertion

/-- An impossible quantum branch satisfies every individual assertion. -/
def Holds (a : BranchAssertion n) (s : CQState n) : Prop :=
  s.vector = 0 ∨ a.condition.eval s.store = true ∧ SatisfiesAll a.quantum s.vector

theorem holds_of_zero (a : BranchAssertion n) (s : CQState n) (h : s.vector = 0) :
    a.Holds s := Or.inl h

/-- Classical and quantum entailments can be checked independently on a single disjunct. -/
theorem holds_mono {a b : BranchAssertion n} {s : CQState n}
    (hc : ∀ store, a.condition.eval store = true → b.condition.eval store = true)
    (hq : ∀ ψ, SatisfiesAll a.quantum ψ → SatisfiesAll b.quantum ψ)
    (ha : a.Holds s) : b.Holds s := by
  rcases ha with hz | ⟨hcondition, hquantum⟩
  · exact Or.inl hz
  · exact Or.inr ⟨hc s.store hcondition, hq s.vector hquantum⟩

/-- Restrict a classical condition without changing the quantum constraints. -/
def restrict (test : ClassicalPred) (a : BranchAssertion n) : BranchAssertion n :=
  { a with condition := .conj a.condition test }

theorem restrict_holds {a : BranchAssertion n} {s : CQState n} (test : ClassicalPred)
    (ha : a.Holds s) (ht : test.eval s.store = true) : (a.restrict test).Holds s := by
  rcases ha with hz | ⟨hc, hq⟩
  · exact Or.inl hz
  · exact Or.inr ⟨by simp [restrict, hc, ht], hq⟩

end BranchAssertion

/-- A finite disjunction of classical/quantum branch assertions. -/
abbrev Assertion (n : Nat) := List (BranchAssertion n)

/-- Branch satisfaction chooses an actual assertion from the disjunction. -/
def Holds (P : Assertion n) (s : CQState n) : Prop := ∃ a ∈ P, a.Holds s

/-- Every retained branch satisfies the same disjunctive assertion. -/
def StateHolds (P : Assertion n) (ss : List (CQState n)) : Prop :=
  ∀ s ∈ ss, Holds P s

@[simp] theorem holds_nil (s : CQState n) : ¬ Holds ([] : Assertion n) s := by
  simp [Holds]

@[simp] theorem holds_singleton (a : BranchAssertion n) (s : CQState n) :
    Holds [a] s ↔ a.Holds s := by simp [Holds]

@[simp] theorem holds_append (P Q : Assertion n) (s : CQState n) :
    Holds (P ++ Q) s ↔ Holds P s ∨ Holds Q s := by
  simp only [Holds, List.mem_append, or_and_right, exists_or]

@[simp] theorem stateHolds_nil (P : Assertion n) : StateHolds P [] := by
  simp [StateHolds]

@[simp] theorem stateHolds_cons (P : Assertion n) (s : CQState n) (ss : List (CQState n)) :
    StateHolds P (s :: ss) ↔ Holds P s ∧ StateHolds P ss := by
  simp [StateHolds]

/-- Semantic entailment between finite disjunctions. -/
def Entails (P Q : Assertion n) : Prop := ∀ s, Holds P s → Holds Q s

namespace Entails

theorem refl (P : Assertion n) : Entails P P := fun _ h => h

theorem trans {P Q R : Assertion n} (hPQ : Entails P Q) (hQR : Entails Q R) :
    Entails P R := fun s hs => hQR s (hPQ s hs)

theorem append_left (P Q : Assertion n) : Entails P (P ++ Q) := by
  intro s hs
  exact (holds_append P Q s).mpr (Or.inl hs)

theorem append_right (P Q : Assertion n) : Entails Q (P ++ Q) := by
  intro s hs
  exact (holds_append P Q s).mpr (Or.inr hs)

/-- Lift separate classical and quantum entailments to singleton assertions. -/
theorem singleton {a b : BranchAssertion n}
    (hc : ∀ store, a.condition.eval store = true → b.condition.eval store = true)
    (hq : ∀ ψ, SatisfiesAll a.quantum ψ → SatisfiesAll b.quantum ψ) :
    Entails [a] [b] := by
  intro s hs
  exact (holds_singleton b s).mpr (BranchAssertion.holds_mono hc hq
    ((holds_singleton a s).mp hs))

end Entails

/-- Add a guard to every disjunct, preserving its quantum assertions. -/
def restrict (test : ClassicalPred) (P : Assertion n) : Assertion n :=
  P.map (BranchAssertion.restrict test)

theorem holds_restrict_of {P : Assertion n} {s : CQState n} (test : ClassicalPred)
    (hP : Holds P s) (ht : test.eval s.store = true) : Holds (restrict test P) s := by
  obtain ⟨a, ha, hs⟩ := hP
  exact ⟨a.restrict test, List.mem_map.mpr ⟨a, ha, rfl⟩,
    BranchAssertion.restrict_holds test hs ht⟩

/-- Hoare validity for every actual output branch from one input branch.
`run_sound` lifts this judgment to arbitrary finite classical/quantum states. -/
def MTriple (p : Program n) (P Q : Assertion n) : Prop :=
  ∀ s, Holds P s → ∀ t ∈ p.run [s], Holds Q t

namespace MTriple

/-- A valid branch judgment applies to every retained branch of a finite state. -/
theorem run_sound {p : Program n} {P Q : Assertion n} (h : MTriple p P Q)
    {ss : List (CQState n)} (hss : StateHolds P ss) : StateHolds Q (p.run ss) := by
  intro t ht
  rw [Program.run_eq_flatMap_singleton] at ht
  obtain ⟨s, hs, hst⟩ := List.mem_flatMap.mp ht
  exact h s (hss s hs) t hst

/-- Strengthen the input assertion and weaken the output assertion. -/
theorem consequence {p : Program n} {P Q P' Q' : Assertion n}
    (h : MTriple p P Q) (hpre : Entails P' P) (hpost : Entails Q Q') :
    MTriple p P' Q' := by
  intro s hs t ht
  exact hpost t (h s (hpre s hs) t ht)

/-- Execute the first program before the second, retaining all intermediate branches. -/
theorem seq {p q : Program n} {P Q R : Assertion n}
    (hp : MTriple p P Q) (hq : MTriple q Q R) : MTriple (.seq p q) P R := by
  intro s hs t ht
  change t ∈ q.run (p.run [s]) at ht
  exact hq.run_sound (hp.run_sound (by simpa using hs)) t ht

/-- A disjunctive precondition may choose the corresponding sound output disjunction. -/
theorem disj {p : Program n} {P P' Q Q' : Assertion n}
    (h : MTriple p P Q) (h' : MTriple p P' Q') : MTriple p (P ++ P') (Q ++ Q') := by
  intro s hs t ht
  rcases (holds_append P P' s).mp hs with hs | hs
  · exact (holds_append Q Q' t).mpr (Or.inl (h s hs t ht))
  · exact (holds_append Q Q' t).mpr (Or.inr (h' s hs t ht))

/-- An actual unitary triple lifts while keeping the classical condition unchanged. -/
theorem unitary_lift {c : SQIR.Circuit n} {As Bs : List (Operator n)}
    (condition : ClassicalPred) (h : TripleAll c As Bs) :
    MTriple (.unitary c) [⟨condition, As⟩] [⟨condition, Bs⟩] := by
  intro s hs t ht
  have ha := (holds_singleton _ s).mp hs
  change t ∈ [s.applyUnitary c] at ht
  have ht' := List.mem_singleton.mp ht
  subst t
  apply (holds_singleton _ _).mpr
  rcases ha with hz | ⟨hc, hq⟩
  · exact Or.inl (by simp [hz])
  · exact Or.inr ⟨hc, h s.vector hq⟩

/-- The empty unitary command preserves every disjunctive assertion. -/
theorem skip (P : Assertion n) : MTriple (.unitary []) P P := by
  intro s hs t ht
  change t ∈ [s.applyUnitary []] at ht
  have ht' := List.mem_singleton.mp ht
  subst t
  have he : s.applyUnitary [] = s := by
    cases s
    simp [CQState.applyUnitary]
  simpa only [he] using hs

/-- Classical guards choose actual unitary branches; zero inputs remain admissible. -/
theorem ite {test : ClassicalPred} {c d : SQIR.Circuit n} {P Q : Assertion n}
    (hc : MTriple (.unitary c) (restrict test P) Q)
    (hd : MTriple (.unitary d) (restrict (.neg test) P) Q) :
    MTriple (.ite test c d) P Q := by
  intro s hs t ht
  change t ∈ [s.applyUnitary (if test.eval s.store then c else d)] at ht
  have ht' := List.mem_singleton.mp ht
  subst t
  by_cases htest : test.eval s.store = true
  · apply hc s (holds_restrict_of test hs htest)
    change s.applyUnitary (if test.eval s.store then c else d) ∈ [s.applyUnitary c]
    simp [htest]
  · have hf : test.eval s.store = false := Bool.eq_false_of_not_eq_true htest
    apply hd s (holds_restrict_of (.neg test) hs (by simp [hf]))
    change s.applyUnitary (if test.eval s.store then c else d) ∈ [s.applyUnitary d]
    simp [hf]

end MTriple

/-- A classical condition together with all rows of the maintained tableau. -/
noncomputable def generatorAssertion {m : Nat} (condition : ClassicalPred)
    (t : Stabilizer.Tableau n m) : BranchAssertion n :=
  ⟨condition, t.toList.map Stabilizer.PhasedPauli.matrix⟩

/-- The retained generator constraints and the written classical measurement result. -/
noncomputable def measurementAssertion {m : Nat} (condition : ClassicalPred) (q : Fin n)
    (destination : Nat) (outcome : Bool) (t : Stabilizer.Tableau n m) : BranchAssertion n :=
  ⟨.conj condition (.reg destination outcome),
    (update q outcome t).map Stabilizer.PhasedPauli.matrix⟩

/-- Measurement's two source-sign outcomes, in the actual execution order. -/
noncomputable def measurementPost {m : Nat} (condition : ClassicalPred) (q : Fin n)
    (destination : Nat) (t : Stabilizer.Tableau n m) : Assertion n :=
  [measurementAssertion condition q destination true t,
    measurementAssertion condition q destination false t]

namespace BranchAssertion

/-- A fresh classical destination preserves the old condition on either projected branch. -/
theorem measure {m : Nat} (condition : ClassicalPred) (q : Fin n) (destination : Nat)
    (outcome : Bool) (t : Stabilizer.Tableau n m) (s : CQState n)
    (hfresh : destination ∉ condition.support) (hs : (generatorAssertion condition t).Holds s) :
    (measurementAssertion condition q destination outcome t).Holds
      (s.measure q destination outcome) := by
  rcases hs with hz | ⟨hc, hq⟩
  · exact Or.inl (by simp [hz])
  · apply Or.inr
    constructor
    · simp only [measurementAssertion, CQState.measure_store, ClassicalPred.eval_conj,
        ClassicalPred.eval_write_of_not_mem condition s.store destination outcome hfresh,
        ClassicalPred.eval_reg_write, decide_true, Bool.and_true]
      exact hc
    · have ht : Stabilizer.Tableau.Holds t s.vector :=
        (Stabilizer.Tableau.holds_iff_satisfiesAll t s.vector).mpr hq
      exact update_sound q outcome t s.vector ht

end BranchAssertion

namespace MTriple

/-- Phase-aware generator measurement is sound for both retained classical/quantum branches.
Freshness concerns occurrence in the old condition, not whether the store was already written. -/
theorem measure {m : Nat} (condition : ClassicalPred) (q : Fin n) (destination : Nat)
    (t : Stabilizer.Tableau n m) (hfresh : destination ∉ condition.support) :
    MTriple (.measure q destination) [generatorAssertion condition t]
      (measurementPost condition q destination t) := by
  intro s hs v hv
  have ha := (holds_singleton _ s).mp hs
  change v ∈ [s.measure q destination true, s.measure q destination false] at hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl
  · exact ⟨measurementAssertion condition q destination true t,
      by simp [measurementPost], BranchAssertion.measure condition q destination true t s hfresh ha⟩
  · exact ⟨measurementAssertion condition q destination false t,
      by simp [measurementPost], BranchAssertion.measure condition q destination false t s hfresh ha⟩

end MTriple

end HeisenbergLogic.Measurement
