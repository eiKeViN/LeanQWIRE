/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HeisenbergLogic.Automation.Generators

/-! # Certified postcondition comparison for measured generator programs

Row comparison uses the source normalizer and exact generator inclusion. This is a sufficient
entailment test, not a decision procedure for arbitrary operator equivalence. Classically or
quantumly impossible assertions retain a single zero-vector witness. Checking against an empty
postcondition therefore fails whenever an actual symbolic input disjunct needs a witness.
-/

@[expose] public section

namespace HeisenbergLogic.Automation

open Measurement Stabilizer

variable {n : Nat}

attribute [local instance] rowDecidableEq

/-- Sufficient quantum entailment after exact constraint-preserving normalization. -/
def quantumCheck (rs ss : List (PhasedPauli n)) : Bool :=
  let actual := normalizeRows rs
  let expected := normalizeRows ss
  hasScalarContradiction actual || expected.all (fun r => decide (r ∈ actual))

/-- Successful quantum comparison transports every satisfying vector. -/
theorem quantumCheck_sound {rs ss : List (PhasedPauli n)}
    (h : quantumCheck rs ss = true) (ψ : SQIR.Register n → ℂ)
    (hψ : SatisfiesAll (rs.map PhasedPauli.matrix) ψ) :
    SatisfiesAll (ss.map PhasedPauli.matrix) ψ := by
  have ha := (normalizeRows_satisfies rs ψ).mp hψ
  apply (normalizeRows_satisfies ss ψ).mpr
  rcases Bool.or_eq_true_iff.mp h with hz | hall
  · have he : ψ = 0 := hasScalarContradiction_sound hz ha
    subst ψ
    intro A _
    exact satisfies_zero_vector A
  · intro A hA
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hA
    have hmem : r ∈ normalizeRows rs := of_decide_eq_true (List.all_eq_true.mp hall r hr)
    exact ha _ (List.mem_map.mpr ⟨r, hmem, rfl⟩)

/-- Separate sufficient classical and quantum checks for one output disjunct. -/
def branchCheck (actual expected : GeneratorBranch n) : Bool :=
  deadCheck actual ||
    (classicalImplies actual.condition expected.condition && quantumCheck actual.rows expected.rows)

/-- A checked disjunct entailment includes the zero-vector boundary. -/
theorem branchCheck_sound {a b : GeneratorBranch n} (h : branchCheck a b = true)
    (s : CQState n) (ha : a.denote.Holds s) : b.denote.Holds s := by
  rcases Bool.or_eq_true_iff.mp h with hdead | hboth
  · exact Or.inl (deadCheck_sound hdead ha)
  · rcases ha with hz | ⟨hc, hq⟩
    · exact Or.inl hz
    · obtain ⟨hclass, hquantum⟩ := Bool.and_eq_true_iff.mp hboth
      exact Or.inr ⟨classicalImplies_sound hclass s.store hc,
        quantumCheck_sound hquantum s.vector hq⟩

/-- Every actual symbolic disjunct must have an accepted expected disjunct. -/
def postCheck (actual expected : List (GeneratorBranch n)) : Bool :=
  actual.all (fun a => expected.any (branchCheck a))

/-- A successful comparison is semantic entailment of complete measured assertions. -/
theorem postCheck_sound {actual expected : List (GeneratorBranch n)}
    (h : postCheck actual expected = true) : Entails (denote actual) (denote expected) := by
  intro s hs
  obtain ⟨a, ha, hs⟩ := hs
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
  have he := List.all_eq_true.mp h b hb
  obtain ⟨c, hc, hbc⟩ := List.any_eq_true.mp he
  exact ⟨c.denote, List.mem_map.mpr ⟨c, hc, rfl⟩, branchCheck_sound hbc s hs⟩

/-- Execute the whole program and check its generated disjunction against a supplied postcondition. -/
def check (p : Program n) (pre post : List (GeneratorBranch n)) : Bool :=
  match forward p pre with
  | none => false
  | some actual => postCheck actual post

/-- The whole-program Boolean verifier proves the actual measured branch Hoare triple. -/
theorem check_sound {p : Program n} {pre post : List (GeneratorBranch n)}
    (h : check p pre post = true) : MTriple p (denote pre) (denote post) := by
  unfold check at h
  cases hf : forward p pre with
  | none => simp [hf] at h
  | some actual =>
    have hc : postCheck actual post = true := by simpa only [hf] using h
    exact (forward_sound hf).consequence (Entails.refl _) (postCheck_sound hc)

/-- Check all outcomes against a common quantum row postcondition, forgetting classical results. -/
def finalize (p : Program n) (pre : List (GeneratorBranch n))
    (rows : List (PhasedPauli n)) : Bool := check p pre [⟨.truth, rows⟩]

/-- Finalization discharges the complete classical-feedback program into one quantum postcondition. -/
theorem finalize_sound {p : Program n} {pre : List (GeneratorBranch n)}
    {rows : List (PhasedPauli n)} (h : finalize p pre rows = true) :
    MTriple p (denote pre) (denote [⟨.truth, rows⟩]) := check_sound h

end HeisenbergLogic.Automation
