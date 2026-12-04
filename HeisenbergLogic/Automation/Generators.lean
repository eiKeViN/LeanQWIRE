/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HeisenbergLogic.Automation.Classical
public import HeisenbergLogic.Automation.CliffordLocal
public import HeisenbergLogic.Measurement.Logic
public import HeisenbergLogic.Stabilizer.Certificate
public import HeisenbergLogic.Symbolic.Propagation

/-! # Certified forward execution of measured generator programs

The executable branch representation retains exact four-phase Pauli rows. Unitary transport
uses direct finite-phase Clifford execution, falling back to the actual additive symbolic
implementation and checked monomial decoding. Measurement uses the actual selected-column update. Classical
writes existentially forget the old lookup state, allowing repeated destinations soundly.
No operational zero branch is deleted. The success theorem concerns the actual SQIR vector
semantics and includes every input store and every possibly unnormalized input vector.
-/

@[expose] public section

namespace HeisenbergLogic.Automation

open Measurement Stabilizer

variable {n : Nat}

/-- Decide row equality through its finite phase/label code, avoiding function-equality casts. -/
abbrev rowDecidableEq : DecidableEq (PhasedPauli n) := fun a b =>
  decidable_of_iff (a.code = b.code) (PhasedPauli.code_eq_iff a b)

attribute [local instance] rowDecidableEq

/-- An executable disjunct: a classical condition and exact phase-aware generator rows. -/
structure GeneratorBranch (n : Nat) where
  condition : ClassicalPred
  rows : List (PhasedPauli n)
  deriving DecidableEq

namespace GeneratorBranch

/-- Denote one executable branch using the existing measured Hoare semantics. -/
noncomputable def denote (b : GeneratorBranch n) : BranchAssertion n :=
  ⟨b.condition, b.rows.map PhasedPauli.matrix⟩

/-- Add a guard without changing any quantum constraint. -/
def restrict (b : GeneratorBranch n) (test : ClassicalPred) : GeneratorBranch n :=
  ⟨.conj b.condition test, b.rows⟩

@[simp] theorem denote_restrict (b : GeneratorBranch n) (test : ClassicalPred) :
    (b.restrict test).denote = b.denote.restrict test := rfl

end GeneratorBranch

/-- Interpret an executable disjunction. An empty list still has no witness. -/
noncomputable def denote (bs : List (GeneratorBranch n)) : Measurement.Assertion n :=
  bs.map GeneratorBranch.denote

@[simp] theorem denote_nil : denote ([] : List (GeneratorBranch n)) = [] := rfl
@[simp] theorem denote_cons (b : GeneratorBranch n) (bs : List (GeneratorBranch n)) :
    denote (b :: bs) = b.denote :: denote bs := rfl
@[simp] theorem denote_append (bs cs : List (GeneratorBranch n)) :
    denote (bs ++ cs) = denote bs ++ denote cs := List.map_append

/-- Additive symbolic circuit transport followed by checked phase-row decoding. -/
def forwardRows (c : SQIR.Circuit n) : List (PhasedPauli n) → Option (List (PhasedPauli n))
  | [] => some []
  | r :: rs => do
    let a ← Symbolic.forward c r.toAssertion
    let s ← PhasedPauli.ofAssertion? a
    let ss ← forwardRows c rs
    pure (s :: ss)

/-- Successful row transport proves the whole conjunction, with no supplied gate-correctness premise. -/
theorem forwardRows_sound {c : SQIR.Circuit n} {rs ss : List (PhasedPauli n)}
    (h : forwardRows c rs = some ss) :
    TripleAll c (rs.map PhasedPauli.matrix) (ss.map PhasedPauli.matrix) := by
  induction rs generalizing ss with
  | nil =>
    simp only [forwardRows, Option.some.injEq] at h
    cases h
    exact TripleAll.nil c
  | cons r rs ih =>
    cases ha : Symbolic.forward c r.toAssertion with
    | none => simp [forwardRows, ha] at h
    | some a =>
      cases hs : PhasedPauli.ofAssertion? a with
      | none => simp [forwardRows, ha, hs] at h
      | some s =>
        cases hss : forwardRows c rs with
        | none => simp [forwardRows, ha, hss] at h
        | some ss' =>
          simp only [forwardRows, ha, hs, hss, bind, Option.bind, pure,
            Option.some.injEq] at h
          cases h
          apply TripleAll.cons
          · simpa only [PhasedPauli.denote_toAssertion, ← PhasedPauli.ofAssertion?_sound hs]
              using Symbolic.forward_triple ha
          · exact ih hss

/-- Transport rows through the finite-phase Clifford path when possible. The additive
fallback retains circuits, such as two T gates, whose intermediate image is a genuine sum. -/
def forwardRowsClifford (c : SQIR.Circuit n) (rs : List (PhasedPauli n)) :
    Option (List (PhasedPauli n)) :=
  match CliffordLocal.forwardRows c rs with
  | some ss => some ss
  | none => forwardRows c rs

/-- The local Clifford fast path preserves the exact previous fallback behavior. -/
theorem forwardRowsClifford_eq_reference (c : SQIR.Circuit n) (rs : List (PhasedPauli n)) :
    forwardRowsClifford c rs =
      (match Clifford.forwardRows c rs with
       | some ss => some ss
       | none => forwardRows c rs) := by
  simp only [forwardRowsClifford, CliffordLocal.forwardRows_eq]

/-- Successful row transport proves the whole conjunction through the actual circuit. -/
theorem forwardRowsClifford_sound {c : SQIR.Circuit n} {rs ss : List (PhasedPauli n)}
    (h : forwardRowsClifford c rs = some ss) :
    TripleAll c (rs.map PhasedPauli.matrix) (ss.map PhasedPauli.matrix) := by
  unfold forwardRowsClifford at h
  rw [CliffordLocal.forwardRows_eq] at h
  cases hc : Clifford.forwardRows c rs with
  | none => exact forwardRows_sound (by simpa only [hc] using h)
  | some out =>
    have he : out = ss := by simpa only [hc, Option.some.injEq] using h
    cases he
    exact Clifford.forwardRows_sound hc

/-- Remove exact +I rows and repeated rows from an assertion, without changing row semantics. -/
def cleanRows (rs : List (PhasedPauli n)) : List (PhasedPauli n) :=
  (rs.filter (fun r => decide (r ≠ PhasedPauli.identity))).eraseDups

theorem cleanRows_satisfies (rs : List (PhasedPauli n)) (ψ : SQIR.Register n → ℂ) :
    SatisfiesAll (rs.map PhasedPauli.matrix) ψ ↔
      SatisfiesAll ((cleanRows rs).map PhasedPauli.matrix) ψ := by
  constructor
  · intro h A hA
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hA
    have hmem : r ∈ rs := (List.mem_filter.mp (List.mem_eraseDups.mp hr)).1
    exact h _ (List.mem_map.mpr ⟨r, hmem, rfl⟩)
  · intro h A hA
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hA
    by_cases he : r = PhasedPauli.identity
    · subst r
      simp
    · exact h _ (List.mem_map.mpr ⟨r, List.mem_eraseDups.mpr
        (List.mem_filter.mpr ⟨hr, decide_eq_true he⟩), rfl⟩)

/-- Source sweep in stable row-index order followed by assertion-only removal of +I and duplicate rows.
The source-style maintained tableau remains unchanged; this is a separate client view. -/
def normalizeRows (rs : List (PhasedPauli n)) : List (PhasedPauli n) :=
  cleanRows (Stabilizer.normalize (Tableau.ofList rs)).tableau.toList

theorem normalizeRows_satisfies (rs : List (PhasedPauli n)) (ψ : SQIR.Register n → ℂ) :
    SatisfiesAll (rs.map PhasedPauli.matrix) ψ ↔
      SatisfiesAll ((normalizeRows rs).map PhasedPauli.matrix) ψ :=
  (((Tableau.holds_ofList_iff rs ψ).symm.trans
    (normalize_equiv (Tableau.ofList rs) ψ)).trans
      (Tableau.holds_iff_satisfiesAll _ ψ)).trans (cleanRows_satisfies _ ψ)

/-- A canonical assertion for zero quantum vectors. It remains a disjunct, never an empty list. -/
def deadBranch : GeneratorBranch n := ⟨.falsity, []⟩

/-- Sufficient impossibility detection, respecting classical absence and scalar phases. -/
def deadCheck (b : GeneratorBranch n) : Bool :=
  hasScalarContradiction b.rows || classicalEq b.condition .falsity

theorem deadCheck_sound {b : GeneratorBranch n} (h : deadCheck b = true)
    {s : CQState n} (hs : b.denote.Holds s) : s.vector = 0 := by
  rcases hs with hz | ⟨hc, hq⟩
  · exact hz
  · rcases Bool.or_eq_true_iff.mp h with hquantum | hclass
    · exact hasScalarContradiction_sound hquantum hq
    · have he := (classicalEq_iff _ _).mp hclass s.store
      change b.condition.eval s.store = true at hc
      simp only [ClassicalPred.eval_falsity, hc] at he
      cases he

/-- Canonicalize a proved-impossible assertion without deleting its zero-vector witness. -/
def simplifyBranch (b : GeneratorBranch n) : GeneratorBranch n :=
  if deadCheck b then deadBranch else b

theorem simplifyBranch_sound (b : GeneratorBranch n) (s : CQState n)
    (h : b.denote.Holds s) : (simplifyBranch b).denote.Holds s := by
  unfold simplifyBranch
  split_ifs with hd
  · exact Or.inl (deadCheck_sound hd h)
  · exact h

/-- Execute one actual unitary circuit on a generator branch. Impossible assertions use the
canonical zero assertion. The empty circuit retains the input rows instead of repeatedly
normalizing an identity step. -/
def unitaryBranch (c : SQIR.Circuit n) (b : GeneratorBranch n) :
    Option (List (GeneratorBranch n)) :=
  match c with
  | [] => some [simplifyBranch b]
  | _ :: _ => if deadCheck b then some [deadBranch] else
      (forwardRowsClifford c b.rows).map (fun rs => [simplifyBranch ⟨b.condition, normalizeRows rs⟩])

theorem unitaryBranch_sound {c : SQIR.Circuit n} {b : GeneratorBranch n}
    {bs : List (GeneratorBranch n)} (h : unitaryBranch c b = some bs) :
    MTriple (.unitary c) [b.denote] (denote bs) := by
  cases c with
  | nil =>
    simp only [unitaryBranch, Option.some.injEq] at h
    cases h
    apply (MTriple.skip [b.denote]).consequence (Entails.refl _)
    intro s hs
    exact (holds_singleton _ _).mpr (simplifyBranch_sound _ _ ((holds_singleton _ _).mp hs))
  | cons g gs =>
    simp only [unitaryBranch] at h
    split_ifs at h with hd
    · cases h
      intro s hs t ht
      have hz := deadCheck_sound hd ((holds_singleton _ _).mp hs)
      change t ∈ [s.applyUnitary (g :: gs)] at ht
      have he := List.mem_singleton.mp ht
      subst t
      exact (holds_singleton _ _).mpr (Or.inl (by simp [hz]))
    · cases hr : forwardRowsClifford (g :: gs) b.rows with
      | none => simp [hr] at h
      | some rs =>
        simp only [hr, Option.map_some, Option.some.injEq] at h
        cases h
        have ht : MTriple (.unitary (g :: gs)) [b.denote]
            [GeneratorBranch.denote ⟨b.condition, normalizeRows rs⟩] := by
          apply MTriple.unitary_lift
          intro ψ hψ
          exact (normalizeRows_satisfies rs _).mp (forwardRowsClifford_sound hr ψ hψ)
        apply ht.consequence (Entails.refl _)
        intro s hs
        exact (holds_singleton _ _).mpr (simplifyBranch_sound _ _ ((holds_singleton _ _).mp hs))

/-- Update one measured branch, forgetting the overwritten register's former lookup value. -/
def measuredBranchRaw (q : Fin n) (i : Nat) (outcome : Bool) (b : GeneratorBranch n) :
    GeneratorBranch n :=
  ⟨.conj (forget i b.condition) (.reg i outcome),
    normalizeRows (update q outcome (Tableau.ofList b.rows))⟩

theorem measuredBranchRaw_sound (q : Fin n) (i : Nat) (outcome : Bool)
    (b : GeneratorBranch n) (s : CQState n) (hs : b.denote.Holds s) :
    (measuredBranchRaw q i outcome b).denote.Holds (s.measure q i outcome) := by
  rcases hs with hz | ⟨hc, hq⟩
  · exact Or.inl (by simp [hz])
  · refine Or.inr ⟨?_, ?_⟩
    · simpa only [measuredBranchRaw, GeneratorBranch.denote, CQState.measure_store,
        ClassicalPred.eval_conj, ClassicalPred.eval_reg_write, decide_true, Bool.and_true]
        using forget_write i b.condition s.store outcome hc
    · apply (normalizeRows_satisfies _ _).mp
      exact update_sound q outcome (Tableau.ofList b.rows) s.vector
        ((Tableau.holds_ofList_iff _ _).mpr hq)

/-- A measured assertion with proved-impossible outcomes canonicalized, not deleted. -/
def measuredBranch (q : Fin n) (i : Nat) (outcome : Bool) (b : GeneratorBranch n) :
    GeneratorBranch n := simplifyBranch (measuredBranchRaw q i outcome b)

theorem measuredBranch_sound (q : Fin n) (i : Nat) (outcome : Bool)
    (b : GeneratorBranch n) (s : CQState n) (hs : b.denote.Holds s) :
    (measuredBranch q i outcome b).denote.Holds (s.measure q i outcome) :=
  simplifyBranch_sound _ _ (measuredBranchRaw_sound q i outcome b s hs)

/-- Remove duplicate assertion disjuncts, preserving the need for a witness. -/
def merge (bs : List (GeneratorBranch n)) : List (GeneratorBranch n) := bs.eraseDups

theorem merge_entails (bs : List (GeneratorBranch n)) : Entails (denote bs) (denote (merge bs)) := by
  intro s hs
  obtain ⟨a, ha, hs⟩ := hs
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
  exact ⟨b.denote, List.mem_map.mpr ⟨b, List.mem_eraseDups.mpr hb, rfl⟩, hs⟩

/-- Concatenate optional branch results, failing if any input branch fails. -/
def mapBranches (f : GeneratorBranch n → Option (List (GeneratorBranch n))) :
    List (GeneratorBranch n) → Option (List (GeneratorBranch n))
  | [] => some []
  | b :: bs => do
      let cs ← f b
      let ds ← mapBranches f bs
      pure (merge (cs ++ ds))

/-- Lift sound singleton executions to an entire executable disjunction. -/
theorem mapBranches_sound {p : Program n}
    {f : GeneratorBranch n → Option (List (GeneratorBranch n))}
    (hf : ∀ b cs, f b = some cs → MTriple p [b.denote] (denote cs))
    {bs cs : List (GeneratorBranch n)} (h : mapBranches f bs = some cs) :
    MTriple p (denote bs) (denote cs) := by
  induction bs generalizing cs with
  | nil =>
    simp only [mapBranches, Option.some.injEq] at h
    cases h
    intro s hs
    exact False.elim (holds_nil s hs)
  | cons b bs ih =>
    cases hb : f b with
    | none => simp [mapBranches, hb] at h
    | some ds =>
      cases ht : mapBranches f bs with
      | none => simp [mapBranches, hb, ht] at h
      | some es =>
        simp only [mapBranches, hb, ht, bind, Option.bind, pure, Option.some.injEq] at h
        cases h
        have hh := MTriple.disj (hf b ds hb) (ih ht)
        apply hh.consequence
        · simpa only [denote_cons, List.singleton_append] using Entails.refl (denote (b :: bs))
        · simpa only [denote_append] using merge_entails (ds ++ es)

/-- Execute a measured program on one symbolic generator branch. -/
def forwardBranch : Program n → GeneratorBranch n → Option (List (GeneratorBranch n))
  | .unitary c, b => unitaryBranch c b
  | .measure q i, b => some [measuredBranch q i true b, measuredBranch q i false b]
  | .ite test c d, b => do
      let bs ← unitaryBranch c (b.restrict test)
      let cs ← unitaryBranch d (b.restrict (.neg test))
      pure (bs ++ cs)
  | .seq p q, b => do
      let bs ← forwardBranch p b
      mapBranches (forwardBranch q) bs

/-- Every successful whole-program computation proves its actual branch Hoare judgment. -/
theorem forwardBranch_sound (p : Program n) (b : GeneratorBranch n)
    {bs : List (GeneratorBranch n)} (h : forwardBranch p b = some bs) :
    MTriple p [b.denote] (denote bs) := by
  induction p generalizing b bs with
  | unitary c => exact unitaryBranch_sound h
  | measure q i =>
    simp only [forwardBranch, Option.some.injEq] at h
    cases h
    intro s hs t ht
    have hb := (holds_singleton _ _).mp hs
    change t ∈ [s.measure q i true, s.measure q i false] at ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact ⟨_, by simp [denote], measuredBranch_sound q i true b s hb⟩
    · exact ⟨_, by simp [denote], measuredBranch_sound q i false b s hb⟩
  | ite test c d =>
    cases hc : unitaryBranch c (b.restrict test) with
    | none => simp [forwardBranch, hc] at h
    | some cs =>
      cases hd : unitaryBranch d (b.restrict (.neg test)) with
      | none => simp [forwardBranch, hc, hd] at h
      | some ds =>
        simp only [forwardBranch, hc, hd, bind, Option.bind, pure, Option.some.injEq] at h
        cases h
        apply MTriple.ite
        · exact (unitaryBranch_sound hc).consequence
            (by intro s hs; simpa [Measurement.restrict] using hs)
            (by simpa only [denote_append] using Entails.append_left (denote cs) (denote ds))
        · exact (unitaryBranch_sound hd).consequence
            (by intro s hs; simpa [Measurement.restrict] using hs)
            (by simpa only [denote_append] using Entails.append_right (denote cs) (denote ds))
  | seq p q ihp ihq =>
    cases hp : forwardBranch p b with
    | none => simp [forwardBranch, hp] at h
    | some cs =>
      have hq : mapBranches (forwardBranch q) cs = some bs := by
        simpa only [forwardBranch, hp, bind, Option.bind] using h
      exact (ihp b hp).seq (mapBranches_sound (fun b cs hc => ihq b hc) hq)

/-- Execute a whole program on a finite disjunction of generator constraints. -/
def forward (p : Program n) (bs : List (GeneratorBranch n)) :
    Option (List (GeneratorBranch n)) := mapBranches (forwardBranch p) bs

/-- Universal soundness of the public whole-program executable interface. -/
theorem forward_sound {p : Program n} {bs cs : List (GeneratorBranch n)}
    (h : forward p bs = some cs) : MTriple p (denote bs) (denote cs) :=
  mapBranches_sound (fun b _cs hb => forwardBranch_sound p b hb) h

end HeisenbergLogic.Automation
