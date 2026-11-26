/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HeisenbergLogic.Stabilizer.Normalization

/-! # Checked source column forms and additive-assertion clients

The shape certificate checks the first processed wire on the result's underlying tableau.
Pivot identifiers refer to those stable rows, before the final output-order permutation.
Acceptance certifies the source column form and semantic equivalence. Universal success is
proved separately in `Structure`; no reduced-row-echelon-form claim is made.

The client bridge decodes additive assertions as phase-aware Pauli rows and transports their
simultaneous +1-eigenspace semantics through the actual normalizer. Scalar-identity detection
retains all four phases and is a sufficient contradiction test, not a complete consistency test.
-/

@[expose] public section

namespace HeisenbergLogic.Stabilizer

variable {n m : Nat}

/-- The source's first-column alternatives after clearing one chosen pivot. -/
def PivotColumnForm (t : Tableau n m) (q : Fin n) (p : Fin m) : PivotKind → Prop
  | .xy => (t p).isXY q = true ∧ ∀ j, j ≠ p → (t j).isXY q = false
  | .z => (t p).word q = .z ∧ ∀ j, j ≠ p → (t j).word q = .i

instance (t : Tableau n m) (q : Fin n) (p : Fin m) (k : PivotKind) :
    Decidable (PivotColumnForm t q p k) := by
  cases k <;> unfold PivotColumnForm <;> infer_instance

/-- Verify the first wire using the source's actual initial pivot selection and stable row IDs.
At width zero there is no first wire. No-pivot columns must remain entirely identity-labelled. -/
def FirstWireForm (input : Tableau n m) (r : Result n m) : Prop :=
  if hn : 0 < n then
    let q : Fin n := ⟨0, hn⟩
    match choosePivot input [] q with
    | none => (∀ j, (r.tableau j).word q = .i) ∧ ∀ p, (q, p) ∉ r.pivots
    | some (p, k) => r.pivots.head? = some (q, p) ∧ PivotColumnForm r.tableau q p k
  else True

instance (input : Tableau n m) (r : Result n m) : Decidable (FirstWireForm input r) := by
  unfold FirstWireForm
  split
  · dsimp only
    split <;> infer_instance
  · infer_instance

/-- Executable acceptance of the source's first processed-wire form. -/
def checkFirstWire (input : Tableau n m) (r : Result n m) : Bool :=
  decide (FirstWireForm input r)

@[simp] theorem checkFirstWire_eq_true (input : Tableau n m) (r : Result n m) :
    checkFirstWire input r = true ↔ FirstWireForm input r := by
  simp [checkFirstWire]

theorem checkFirstWire_sound {input : Tableau n m} {r : Result n m}
    (h : checkFirstWire input r = true) : FirstWireForm input r :=
  (checkFirstWire_eq_true input r).mp h

/-- Run the actual normalizer and accept its separately checked first-wire form. -/
def normalizeChecked (input : Tableau n m) : Option (Result n m) :=
  let r := normalize input
  if checkFirstWire input r then some r else none

/-- Accepted normalization preserves the simultaneous eigenspace and has the checked shape. -/
theorem normalizeChecked_sound {input : Tableau n m} {r : Result n m}
    (h : normalizeChecked input = some r) :
    Tableau.Equivalent input r.tableau ∧ FirstWireForm input r := by
  unfold normalizeChecked at h
  dsimp only at h
  split_ifs at h with hc
  · cases h
    exact ⟨normalize_equiv input, checkFirstWire_sound hc⟩

namespace PhasedPauli

/-- Detect a nontrivial scalar identity, retaining iI, -I and -iI distinctly. -/
def isContradiction (r : PhasedPauli n) : Bool := r.isScalar && decide (r.phase ≠ 0)

private theorem phase_pow_ne_one {p : Fin 4} (h : p ≠ 0) :
    (Complex.I : ℂ) ^ p.val ≠ 1 := by
  have hp0 : p.val ≠ 0 := by
    intro hz
    exact h (Fin.ext hz)
  have hp : p.val = 1 ∨ p.val = 2 ∨ p.val = 3 := by
    have := p.isLt
    omega
  rcases hp with hp | hp | hp
  · intro heq
    have him := congrArg Complex.im heq
    norm_num [hp] at him
  · norm_num [hp, pow_succ]
  · intro heq
    have him := congrArg Complex.im heq
    norm_num [hp, pow_succ] at him

private theorem scalar_satisfies_iff (a : ℂ) (ha : a ≠ 1)
    (ψ : SQIR.Register n → ℂ) :
    Satisfies (a • (1 : Operator n)) ψ ↔ ψ = 0 := by
  constructor
  · intro h
    unfold Satisfies at h
    rw [Matrix.smul_mulVec, Matrix.one_mulVec] at h
    funext x
    have hx := congrFun h x
    change a * ψ x = ψ x at hx
    have hz : (a - 1) * ψ x = 0 := by rw [sub_mul, one_mul, hx, sub_self]
    exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr ha)
  · rintro rfl
    exact satisfies_zero_vector _

/-- A detected scalar contradiction has only the zero vector in its +1 eigenspace. -/
theorem contradiction_satisfies_iff {r : PhasedPauli n} (h : r.isContradiction = true)
    (ψ : SQIR.Register n → ℂ) : Satisfies r.matrix ψ ↔ ψ = 0 := by
  have hs : r.isScalar = true ∧ r.phase ≠ 0 := by simpa [isContradiction] using h
  rw [scalar_matrix r hs.1]
  exact scalar_satisfies_iff _ (phase_pow_ne_one hs.2) ψ

end PhasedPauli

/-- A sufficient, executable contradiction test on a row family. -/
def hasScalarContradiction (rows : List (PhasedPauli n)) : Bool :=
  rows.any PhasedPauli.isContradiction

/-- Any family containing a detected scalar contradiction admits only the zero vector. -/
theorem hasScalarContradiction_sound {rows : List (PhasedPauli n)}
    (h : hasScalarContradiction rows = true) {ψ : SQIR.Register n → ℂ}
    (hψ : SatisfiesAll (rows.map PhasedPauli.matrix) ψ) : ψ = 0 := by
  obtain ⟨r, hr, hc⟩ := List.any_eq_true.mp h
  have hs : Satisfies r.matrix ψ := hψ r.matrix (List.mem_map.mpr ⟨r, hr, rfl⟩)
  exact (PhasedPauli.contradiction_satisfies_iff hc ψ).mp hs

theorem hasScalarContradiction_iff_zero {rows : List (PhasedPauli n)}
    (h : hasScalarContradiction rows = true) (ψ : SQIR.Register n → ℂ) :
    SatisfiesAll (rows.map PhasedPauli.matrix) ψ ↔ ψ = 0 := by
  constructor
  · exact hasScalarContradiction_sound h
  · rintro rfl
    intro A _
    exact satisfies_zero_vector A

/-- Decode every additive assertion through the checked single-row boundary. -/
def decodeAssertions? : List (Symbolic.Assertion n) → Option (List (PhasedPauli n))
  | [] => some []
  | a :: as => do
      let r ← PhasedPauli.ofAssertion? a
      let rs ← decodeAssertions? as
      pure (r :: rs)

/-- Successful row decoding preserves the complete list of assertion operators. -/
theorem decodeAssertions_sound {as : List (Symbolic.Assertion n)}
    {rows : List (PhasedPauli n)} (h : decodeAssertions? as = some rows) :
    rows.map PhasedPauli.matrix = as.map Symbolic.Assertion.denote := by
  induction as generalizing rows with
  | nil =>
    simp only [decodeAssertions?, Option.some.injEq] at h
    cases h
    rfl
  | cons a as ih =>
    cases hr : PhasedPauli.ofAssertion? a with
    | none => simp [decodeAssertions?, hr] at h
    | some r =>
      cases hrs : decodeAssertions? as with
      | none => simp [decodeAssertions?, hr, hrs] at h
      | some rs =>
        simp only [decodeAssertions?, hr, hrs, pure] at h
        cases h
        simp only [List.map_cons, PhasedPauli.ofAssertion?_sound hr, ih hrs]

/-- Normalize additive assertions that decode as phase-aware Pauli rows.
Assertions still containing several terms after collection, or a non-phase coefficient, are
rejected by the row decoder. -/
def normalizeAssertions? (as : List (Symbolic.Assertion n)) : Option (List (PhasedPauli n)) :=
  (decodeAssertions? as).map fun rows => (normalize (Tableau.ofList rows)).outputRows

/-- The complete additive-assertion client pipeline preserves simultaneous satisfaction. -/
theorem normalizeAssertions_sound {as : List (Symbolic.Assertion n)}
    {rows : List (PhasedPauli n)} (h : normalizeAssertions? as = some rows)
    (ψ : SQIR.Register n → ℂ) :
    SatisfiesAll (as.map Symbolic.Assertion.denote) ψ ↔
      SatisfiesAll (rows.map PhasedPauli.matrix) ψ := by
  unfold normalizeAssertions? at h
  cases hd : decodeAssertions? as with
  | none => simp [hd] at h
  | some rs =>
    simp only [hd, Option.map_some, Option.some.injEq] at h
    cases h
    rw [← decodeAssertions_sound hd]
    exact (Tableau.holds_ofList_iff rs ψ).symm.trans
      (normalize_outputRows_holds (Tableau.ofList rs) ψ)

/-- Normalization is an admissible postcondition transformation for an existing Hoare proof. -/
theorem normalizeAssertions_tripleAll {c : SQIR.Circuit n} {As : List (Operator n)}
    {as : List (Symbolic.Assertion n)} {rows : List (PhasedPauli n)}
    (h : normalizeAssertions? as = some rows)
    (prior : TripleAll c As (as.map Symbolic.Assertion.denote)) :
    TripleAll c As (rows.map PhasedPauli.matrix) := by
  intro ψ hψ
  exact (normalizeAssertions_sound h _).mp (prior ψ hψ)

/-- A detected contradiction after successful normalization rules out every nonzero input vector. -/
theorem normalizeAssertions_contradiction {as : List (Symbolic.Assertion n)}
    {rows : List (PhasedPauli n)} (h : normalizeAssertions? as = some rows)
    (hc : hasScalarContradiction rows = true) {ψ : SQIR.Register n → ℂ}
    (hψ : SatisfiesAll (as.map Symbolic.Assertion.denote) ψ) : ψ = 0 :=
  hasScalarContradiction_sound hc ((normalizeAssertions_sound h ψ).mp hψ)

end HeisenbergLogic.Stabilizer
