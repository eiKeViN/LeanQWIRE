/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HeisenbergLogic.Stabilizer.Certificate
public import Mathlib.Data.List.Rotate

/-! # Structural guarantees for the source normalization sweep

The first processed column has the source X/Y, Z or all-identity form at every width and
row count. Later fresh pivots preserve that form without a commutativity premise. Cyclic
starts retain the same row semantics, source output order and stable row identifiers.
-/

@[expose] public section

namespace HeisenbergLogic.Stabilizer

variable {n m : Nat}

private theorem clearRow_apply_ne (q : Fin n) (p target r : Fin m) (k : PivotKind)
    (t : Tableau n m) (h : r ≠ target) : clearRow q p k t target r = t r := by
  unfold clearRow
  split
  · rfl
  · split
    · exact Tableau.replaceMul_apply_ne t p target r h
    · rfl

private theorem clearRow_hasX (q q' : Fin n) (p target r : Fin m) (k : PivotKind)
    (t : Tableau n m) (hp : (t p).hasX q = false) :
    (clearRow q' p k t target r).hasX q = (t r).hasX q := by
  by_cases hr : r = target
  · subst r
    unfold clearRow
    split
    · rfl
    · split
      · simp only [Tableau.replaceMul_target, PhasedPauli.hasX_mul, hp, Bool.false_xor]
      · rfl
  · rw [clearRow_apply_ne q' p target r k t hr]

private theorem clearRows_hasX (q q' : Fin n) (p r : Fin m) (k : PivotKind)
    (targets : List (Fin m)) (t : Tableau n m) (hp : (t p).hasX q = false) :
    (clearRows q' p k targets t r).hasX q = (t r).hasX q := by
  induction targets generalizing t with
  | nil => rfl
  | cons target targets ih =>
    rw [clearRows, ih _ (by simpa only [clearRow_pivot] using hp)]
    exact clearRow_hasX q q' p target r k t hp

private theorem clearRow_word (q q' : Fin n) (p target r : Fin m) (k : PivotKind)
    (t : Tableau n m) (hp : (t p).word q = .i) :
    (clearRow q' p k t target r).word q = (t r).word q := by
  by_cases hr : r = target
  · subst r
    unfold clearRow
    split
    · rfl
    · split
      · simp only [Tableau.replaceMul_target, PhasedPauli.word_mul, PauliString.product,
          hp, Pauli.product]
      · rfl
  · rw [clearRow_apply_ne q' p target r k t hr]

private theorem clearRows_word (q q' : Fin n) (p r : Fin m) (k : PivotKind)
    (targets : List (Fin m)) (t : Tableau n m) (hp : (t p).word q = .i) :
    (clearRows q' p k targets t r).word q = (t r).word q := by
  induction targets generalizing t with
  | nil => rfl
  | cons target targets ih =>
    rw [clearRows, ih _ (by simpa only [clearRow_pivot] using hp)]
    exact clearRow_word q q' p target r k t hp

private theorem choosePivot_noXY (q : Fin n) (t : Tableau n m)
    (h : ∀ p, choosePivot t [] q ≠ some (p, .xy)) :
    ∀ r, (t r).isXY q = false := by
  cases hf : (List.finRange m).find?
      (fun r => decide (r ∉ ([] : List (Fin m))) && (t r).isXY q) with
  | none =>
    intro r
    have hn := List.find?_eq_none.mp hf r (List.mem_finRange r)
    simpa using hn
  | some p => exact False.elim (h p (by simp only [choosePivot, hf]))

private theorem choosePivot_none_allI (q : Fin n) (t : Tableau n m)
    (h : choosePivot t [] q = none) : ∀ r, (t r).word q = .i := by
  have hxy := choosePivot_noXY q t (by intro p; simp [h])
  have hz : (List.finRange m).find? (fun r => decide (r ∉ ([] : List (Fin m))) &&
      (t r).isZ q) = none := by
    unfold choosePivot at h
    split at h
    · contradiction
    · simpa using h
  intro r
  have hn := List.find?_eq_none.mp hz r (List.mem_finRange r)
  have hz' : (t r).isZ q = false := by simpa [PhasedPauli.isZ] using hn
  have hxy' := hxy r
  cases hw : (t r).word q <;> simp_all [PhasedPauli.isXY, PhasedPauli.hasX,
    PhasedPauli.isZ]

private theorem clearRow_noXY (q : Fin n) (p target r : Fin m) (t : Tableau n m)
    (hr : (t r).isXY q = false) : (clearRow q p .xy t target r).isXY q = false := by
  by_cases hrt : r = target
  · subst r
    simp only [clearRow]
    split
    · exact hr
    · simp [PivotKind.accepts, hr]
  · simpa only [clearRow_apply_ne q p target r .xy t hrt] using hr

private theorem clearRows_noXY (q : Fin n) (p r : Fin m) (targets : List (Fin m))
    (t : Tableau n m) (hr : (t r).isXY q = false) :
    (clearRows q p .xy targets t r).isXY q = false := by
  induction targets generalizing t with
  | nil => exact hr
  | cons target targets ih => exact ih _ (clearRow_noXY q p target r t hr)

private theorem clearRow_xy_clears (q : Fin n) (p r : Fin m) (t : Tableau n m)
    (hp : (t p).isXY q = true) (hr : r ≠ p) :
    (clearRow q p .xy t r r).isXY q = false := by
  unfold clearRow
  simp only [hr, ↓reduceIte]
  split
  next hxy =>
    simpa only [Tableau.replaceMul_target] using PhasedPauli.isXY_mul_clear _ _ q hp hxy
  next hxy => simpa only [PivotKind.accepts, Bool.not_eq_true] using hxy

private theorem clearRows_xy_clears (q : Fin n) (p r : Fin m)
    (targets : List (Fin m)) (t : Tableau n m) (hp : (t p).isXY q = true)
    (hr : r ≠ p) (hm : r ∈ targets) : (clearRows q p .xy targets t r).isXY q = false := by
  induction targets generalizing t with
  | nil => simp at hm
  | cons target targets ih =>
    by_cases hrt : r = target
    · subst r
      exact clearRows_noXY q p target targets _ (clearRow_xy_clears q p target t hp hr)
    · exact ih _ (by simpa only [clearRow_pivot] using hp)
        ((List.mem_cons.mp hm).resolve_left hrt)

private theorem clearRow_identity (q : Fin n) (p target r : Fin m) (t : Tableau n m)
    (hr : (t r).word q = .i) : (clearRow q p .z t target r).word q = .i := by
  by_cases hrt : r = target
  · subst r
    simp [clearRow, PivotKind.accepts, PhasedPauli.isZ, hr]
  · simpa only [clearRow_apply_ne q p target r .z t hrt] using hr

private theorem clearRows_identity (q : Fin n) (p r : Fin m) (targets : List (Fin m))
    (t : Tableau n m) (hr : (t r).word q = .i) :
    (clearRows q p .z targets t r).word q = .i := by
  induction targets generalizing t with
  | nil => exact hr
  | cons target targets ih => exact ih _ (clearRow_identity q p target r t hr)

private theorem clearRow_z_clears (q : Fin n) (p r : Fin m) (t : Tableau n m)
    (hp : (t p).word q = .z) (hxy : (t r).isXY q = false) (hr : r ≠ p) :
    (clearRow q p .z t r r).word q = .i := by
  cases hw : (t r).word q <;>
    simp_all [clearRow, PivotKind.accepts, PhasedPauli.isXY, PhasedPauli.hasX,
      PhasedPauli.isZ, PhasedPauli.mul, Tableau.replaceMul, PauliString.product,
      Pauli.product]

private theorem clearRows_z_clears (q : Fin n) (p r : Fin m)
    (targets : List (Fin m)) (t : Tableau n m) (hp : (t p).word q = .z)
    (hxy : ∀ r, (t r).isXY q = false) (hr : r ≠ p) (hm : r ∈ targets) :
    (clearRows q p .z targets t r).word q = .i := by
  induction targets generalizing t with
  | nil => simp at hm
  | cons target targets ih =>
    by_cases hrt : r = target
    · subst r
      exact clearRows_identity q p target targets _ (clearRow_z_clears q p target t hp
        (hxy target) hr)
    · apply ih _ (by simpa only [clearRow_pivot] using hp) ?_
        ((List.mem_cons.mp hm).resolve_left hrt)
      intro j
      simpa only [PhasedPauli.isXY, clearRow_hasX q q p target j .z t
        (by simp [PhasedPauli.hasX, hp])] using hxy j

/-- The chosen first pivot is cleared into the source's complete first-column form. -/
theorem clearColumn_pivotColumnForm (q : Fin n) (t : Tableau n m) (p : Fin m)
    (kind : PivotKind) (h : choosePivot t [] q = some (p, kind)) :
    PivotColumnForm (clearColumn t q p kind) q p kind := by
  cases kind with
  | xy =>
    have hp : (t p).isXY q = true := choosePivot_matches h
    refine ⟨by simpa only [clearColumn_pivot] using hp, ?_⟩
    intro r hr
    exact clearRows_xy_clears q p r (List.finRange m) t hp hr (List.mem_finRange r)
  | z =>
    have hp : (t p).word q = .z := (PhasedPauli.isZ_iff _ _).mp (choosePivot_matches h)
    refine ⟨by simpa only [clearColumn_pivot] using hp, ?_⟩
    intro r hr
    exact clearRows_z_clears q p r (List.finRange m) t hp
      (choosePivot_noXY q t (by intro p'; simp [h])) hr (List.mem_finRange r)

private theorem step_pivot_mem (q : Fin n) (r : Result n m) (p : Fin m)
    (h : p ∈ r.pivots.map Prod.snd) : p ∈ (step q r).pivots.map Prod.snd := by
  unfold step
  split
  · exact h
  · simp only [List.map_append, List.mem_append]
    exact Or.inl h

private theorem step_head (q : Fin n) (r : Result n m) (qp : Fin n × Fin m)
    (h : r.pivots.head? = some qp) : (step q r).pivots.head? = some qp := by
  unfold step
  split
  · exact h
  · simp only [List.head?_append, h, Option.some_or]

/-- A later fresh pivot preserves the already processed first column. -/
theorem step_preserves_pivotColumnForm (q q' : Fin n) (r : Result n m) (p : Fin m)
    (kind : PivotKind) (hused : p ∈ r.pivots.map Prod.snd)
    (h : PivotColumnForm r.tableau q p kind) :
    PivotColumnForm (step q' r).tableau q p kind := by
  unfold step
  split
  · exact h
  next s k hs =>
    have hsp : s ≠ p := by
      intro he
      exact choosePivot_fresh hs (he ▸ hused)
    simp only [Tableau.materialize_eq]
    cases kind with
    | xy =>
      have hfalse : (r.tableau s).hasX q = false := h.2 s hsp
      refine ⟨?_, ?_⟩
      · simpa only [clearColumn, PhasedPauli.isXY,
          clearRows_hasX q q' s p k (List.finRange m) r.tableau hfalse] using h.1
      · intro j hj
        simpa only [clearColumn, PhasedPauli.isXY,
          clearRows_hasX q q' s j k (List.finRange m) r.tableau hfalse] using h.2 j hj
    | z =>
      have hi : (r.tableau s).word q = .i := h.2 s hsp
      refine ⟨?_, ?_⟩
      · simpa only [clearColumn,
          clearRows_word q q' s p k (List.finRange m) r.tableau hi] using h.1
      · intro j hj
        simpa only [clearColumn,
          clearRows_word q q' s j k (List.finRange m) r.tableau hi] using h.2 j hj

private theorem step_allI (q q' : Fin n) (r : Result n m)
    (h : ∀ j, (r.tableau j).word q = .i) : ∀ j, ((step q' r).tableau j).word q = .i := by
  unfold step
  split
  · exact h
  next p k hp =>
    intro j
    simpa only [Tableau.materialize_getElem, clearColumn,
      clearRows_word q q' p j k (List.finRange m) r.tableau (h p)] using h j

private theorem sweep_allI (q : Fin n) (wires : List (Fin n)) (r : Result n m)
    (h : ∀ j, (r.tableau j).word q = .i) :
    ∀ j, ((sweep wires r).tableau j).word q = .i := by
  induction wires generalizing r with
  | nil => exact h
  | cons q' qs ih => exact ih _ (step_allI q q' r h)

private theorem sweep_head (wires : List (Fin n)) (r : Result n m)
    (qp : Fin n × Fin m) (h : r.pivots.head? = some qp) :
    (sweep wires r).pivots.head? = some qp := by
  induction wires generalizing r with
  | nil => exact h
  | cons q qs ih => exact ih _ (step_head q r qp h)

/-- The first-column form persists through all later choices of fresh pivot rows. -/
theorem sweep_preserves_pivotColumnForm (q : Fin n) (wires : List (Fin n))
    (r : Result n m) (p : Fin m) (kind : PivotKind)
    (hused : p ∈ r.pivots.map Prod.snd) (h : PivotColumnForm r.tableau q p kind) :
    PivotColumnForm (sweep wires r).tableau q p kind := by
  induction wires generalizing r with
  | nil => exact h
  | cons q' qs ih =>
    exact ih _ (step_pivot_mem q' r p hused)
      (step_preserves_pivotColumnForm q q' r p kind hused h)

/-- The source first-processed-column form, with stable underlying row identities. -/
def FirstProcessedForm (input : Tableau n m) (q : Fin n) (r : Result n m) : Prop :=
  match choosePivot input [] q with
  | none => (∀ j, (r.tableau j).word q = .i) ∧ ∀ p, (q, p) ∉ r.pivots
  | some (p, kind) => r.pivots.head? = some (q, p) ∧
      PivotColumnForm r.tableau q p kind

/-- Starting with any chosen wire establishes its full source column form. No commuting
or physical-consistency assumption is needed, and the remaining wires may be in any order. -/
theorem sweep_firstProcessedForm (q : Fin n) (wires : List (Fin n)) (t : Tableau n m)
    (hq : q ∉ wires) : FirstProcessedForm t q (sweep (q :: wires) ⟨t, []⟩) := by
  unfold FirstProcessedForm
  cases hp : choosePivot t [] q with
  | none =>
    have hs : step q (Result.mk t []) = ⟨t, []⟩ := by simp [step, hp]
    simp only [sweep, hs]
    refine ⟨sweep_allI q wires ⟨t, []⟩ (choosePivot_none_allI q t hp), ?_⟩
    intro p hmem
    have hwire : q ∈ ((sweep wires (Result.mk t [])).pivots.map Prod.fst) :=
      List.mem_map.mpr ⟨(q, p), hmem, rfl⟩
    have hsub := sweep_wires_sublist wires (Result.mk t [])
    exact hq (by simpa using hsub.subset hwire)
  | some pivot =>
    rcases pivot with ⟨p, kind⟩
    have hs : step q (Result.mk t []) = ⟨clearColumn t q p kind, [(q, p)]⟩ := by
      simp only [step, List.map_nil, hp, List.nil_append, Tableau.materialize_eq]
    simp only [sweep, hs]
    refine ⟨sweep_head wires _ (q, p) rfl, ?_⟩
    exact sweep_preserves_pivotColumnForm q wires _ p kind (by simp)
      (clearColumn_pivotColumnForm q t p kind hp)

/-- The existing normalizer always has the certified first-wire form. -/
theorem normalize_firstWireForm (t : Tableau n m) : FirstWireForm t (normalize t) := by
  unfold FirstWireForm
  split
  next hn =>
    let q : Fin n := ⟨0, hn⟩
    have hh : (List.finRange n).head? = some q := by
      simp [List.head?_eq_getElem?, q, hn]
    obtain ⟨wires, hw⟩ := List.head?_eq_some_iff.mp hh
    have hq : q ∉ wires := by
      have hd := List.nodup_finRange n
      rw [hw, List.nodup_cons] at hd
      exact hd.1
    change FirstProcessedForm t q (normalize t)
    simpa only [normalize, Tableau.materialize_eq, hw] using
      sweep_firstProcessedForm q wires t hq
  · trivial

/-- The first-wire checker succeeds universally, including empty and zero-width tableaus. -/
@[simp] theorem checkFirstWire_normalize (t : Tableau n m) :
    checkFirstWire t (normalize t) = true :=
  (checkFirstWire_eq_true _ _).mpr (normalize_firstWireForm t)

/-- The checked interface returns the actual normalizer result on every input. -/
@[simp] theorem normalizeChecked_eq_some (t : Tableau n m) :
    normalizeChecked t = some (normalize t) := by simp [normalizeChecked]

/-- Source cyclic wire order, starting at an intrinsically valid coordinate. -/
def cyclicWires (start : Fin n) : List (Fin n) := (List.finRange n).rotate start.val

theorem cyclicWires_perm (start : Fin n) : (cyclicWires start).Perm (List.finRange n) :=
  List.rotate_perm _ _

@[simp] theorem cyclicWires_nodup (start : Fin n) : (cyclicWires start).Nodup :=
  (cyclicWires_perm start).nodup_iff.mpr (List.nodup_finRange n)

@[simp] theorem cyclicWires_head (start : Fin n) :
    (cyclicWires start).head? = some start := by
  have h : start.val < (List.finRange n).length := by
    simpa only [List.length_finRange] using start.isLt
  rw [cyclicWires, List.head?_rotate h]
  simp

/-- Normalize from the source's selected cyclic start. Storage is explicit at the result
boundary, preserving the executable representation used by `normalize`. -/
def normalizeFrom (start : Fin n) (t : Tableau n m) : Result n m :=
  let rows := Tableau.materialize t
  sweep (cyclicWires start) ⟨(fun row => rows[row.val]), []⟩

/-- Cyclic normalization preserves the complete simultaneous +1 eigenspace. -/
theorem normalizeFrom_equiv (start : Fin n) (t : Tableau n m) :
    Tableau.Equivalent t (normalizeFrom start t).tableau := by
  simpa only [normalizeFrom, Tableau.materialize_eq] using
    sweep_equiv (cyclicWires start) (Result.mk t [])

/-- Every cyclic start satisfies the source form on its first processed wire. -/
theorem normalizeFrom_firstProcessedForm (start : Fin n) (t : Tableau n m) :
    FirstProcessedForm t start (normalizeFrom start t) := by
  obtain ⟨wires, hw⟩ := List.head?_eq_some_iff.mp (cyclicWires_head start)
  have hn := cyclicWires_nodup start
  rw [hw, List.nodup_cons] at hn
  simpa only [normalizeFrom, Tableau.materialize_eq, hw] using
    sweep_firstProcessedForm start wires t hn.1

@[simp] theorem normalizeFrom_zero (hn : 0 < n) (t : Tableau n m) :
    normalizeFrom (⟨0, hn⟩ : Fin n) t = normalize t := by
  simp only [normalizeFrom, cyclicWires, List.rotate_zero, normalize]

theorem normalizeFrom_pivots_rows_nodup (start : Fin n) (t : Tableau n m) :
    ((normalizeFrom start t).pivots.map Prod.snd).Nodup := by
  unfold normalizeFrom
  exact sweep_pivots_rows_nodup _ _ (by simp)

theorem normalizeFrom_wires_sublist (start : Fin n) (t : Tableau n m) :
    ((normalizeFrom start t).pivots.map Prod.fst).Sublist (cyclicWires start) := by
  simpa only [normalizeFrom, List.map_nil, List.nil_append] using
    sweep_wires_sublist (cyclicWires start)
      (Result.mk (fun row : Fin m => (Tableau.materialize t)[row.val]) [])

theorem normalizeFrom_pivots_wires_nodup (start : Fin n) (t : Tableau n m) :
    ((normalizeFrom start t).pivots.map Prod.fst).Nodup :=
  (normalizeFrom_wires_sublist start t).nodup (cyclicWires_nodup start)

theorem normalizeFrom_outputIndices_perm (start : Fin n) (t : Tableau n m) :
    (normalizeFrom start t).outputIndices.Perm (List.finRange m) :=
  (normalizeFrom start t).outputIndices_perm (normalizeFrom_pivots_rows_nodup start t)

@[simp] theorem normalizeFrom_outputRows_length (start : Fin n) (t : Tableau n m) :
    (normalizeFrom start t).outputRows.length = m := by
  have h := ((normalizeFrom start t).outputRows_perm
    (normalizeFrom_pivots_rows_nodup start t)).length_eq
  simpa only [Tableau.length_toList] using h

/-- Source display order for any cyclic start retains exactly the original row conjunction. -/
theorem normalizeFrom_outputRows_holds (start : Fin n) (t : Tableau n m)
    (ψ : SQIR.Register n → ℂ) :
    Tableau.Holds t ψ ↔ SatisfiesAll ((normalizeFrom start t).outputRows.map PhasedPauli.matrix) ψ :=
  (normalizeFrom_equiv start t ψ).trans
    ((normalizeFrom start t).outputRows_holds (normalizeFrom_pivots_rows_nodup start t) ψ)

/-- Source-facing first-column form on the reordered row list. -/
def OutputColumnForm (rows : List (PhasedPauli n)) (q : Fin n)
    (pivot : PhasedPauli n) : PivotKind → Prop
  | .xy => pivot.isXY q = true ∧ ∀ r ∈ rows, r ≠ pivot → r.isXY q = false
  | .z => pivot.word q = .z ∧ ∀ r ∈ rows, r ≠ pivot → r.word q = .i

namespace Result

/-- The source's displayed pivot-wire annotations. Nonpivot rows have no wire tag. -/
def outputWithWires (r : Result n m) : List (Option (Fin n) × PhasedPauli n) :=
  r.pivots.map (fun qp => (some qp.1, r.tableau qp.2)) ++
    r.sortedNonPivotIndices.map (fun j => (none, r.tableau j))

/-- Erasing display annotations gives exactly the public reordered output rows. -/
@[simp] theorem outputWithWires_rows (r : Result n m) :
    r.outputWithWires.map Prod.snd = r.outputRows := by
  simp only [outputWithWires, outputRows, outputIndices, List.map_append, List.map_map,
    Function.comp_def]

theorem outputWithWires_head (r : Result n m) (q : Fin n) (p : Fin m)
    (h : r.pivots.head? = some (q, p)) :
    r.outputWithWires.head? = some (some q, r.tableau p) := by
  obtain ⟨tail, ht⟩ := List.head?_eq_some_iff.mp h
  simp [outputWithWires, ht]

theorem outputWithWires_no_wire (r : Result n m) (q : Fin n)
    (h : ∀ p, (q, p) ∉ r.pivots) :
    ∀ entry ∈ r.outputWithWires, entry.1 ≠ some q := by
  intro entry he
  rcases List.mem_append.mp he with he | he
  · rcases List.mem_map.mp he with ⟨⟨q', p⟩, hp, rfl⟩
    intro heq
    cases Option.some.inj heq
    exact h p hp
  · rcases List.mem_map.mp he with ⟨j, hj, rfl⟩
    simp

/-- Structural conclusions transfer from stable tableau row IDs to reordered values. -/
theorem pivotColumnForm_outputRows (r : Result n m) (q : Fin n) (p : Fin m)
    (kind : PivotKind) (h : PivotColumnForm r.tableau q p kind) :
    OutputColumnForm r.outputRows q (r.tableau p) kind := by
  have go : ∀ row ∈ r.outputRows, row ≠ r.tableau p →
      ∃ j, j ≠ p ∧ row = r.tableau j := by
    intro row hrow hne
    rcases List.mem_map.mp hrow with ⟨j, hj, rfl⟩
    exact ⟨j, fun he => hne (congrArg r.tableau he), rfl⟩
  cases kind with
  | xy =>
    refine ⟨h.1, ?_⟩
    intro row hrow hne
    obtain ⟨j, hj, rfl⟩ := go row hrow hne
    exact h.2 j hj
  | z =>
    refine ⟨h.1, ?_⟩
    intro row hrow hne
    obtain ⟨j, hj, rfl⟩ := go row hrow hne
    exact h.2 j hj

end Result

/-- The first processed column, expressed on the final source-style annotated output. -/
def FirstOutputForm (input : Tableau n m) (q : Fin n) (r : Result n m) : Prop :=
  match choosePivot input [] q with
  | none => (∀ row ∈ r.outputRows, row.word q = .i) ∧
      ∀ entry ∈ r.outputWithWires, entry.1 ≠ some q
  | some (p, kind) => r.outputWithWires.head? = some (some q, r.tableau p) ∧
      OutputColumnForm r.outputRows q (r.tableau p) kind

/-- Stable-row certificates imply the matching final-output form without any new checks. -/
theorem FirstProcessedForm.output {input : Tableau n m} {q : Fin n} {r : Result n m}
    (h : FirstProcessedForm input q r) : FirstOutputForm input q r := by
  unfold FirstProcessedForm at h
  unfold FirstOutputForm
  cases hp : choosePivot input [] q with
  | none =>
    simp only [hp] at h
    refine ⟨?_, r.outputWithWires_no_wire q h.2⟩
    intro row hrow
    rcases List.mem_map.mp hrow with ⟨j, hj, rfl⟩
    exact h.1 j
  | some pivot =>
    rcases pivot with ⟨p, kind⟩
    simp only [hp] at h
    exact ⟨r.outputWithWires_head q p h.1, r.pivotColumnForm_outputRows q p kind h.2⟩

/-- The source's cyclic first-column statement holds on its actual annotated output. -/
theorem normalizeFrom_firstOutputForm (start : Fin n) (t : Tableau n m) :
    FirstOutputForm t start (normalizeFrom start t) :=
  (normalizeFrom_firstProcessedForm start t).output

end HeisenbergLogic.Stabilizer
