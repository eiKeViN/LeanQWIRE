/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HeisenbergLogic.Measurement.Projector
public import HeisenbergLogic.Stabilizer.Normalization

/-! # Selected-wire generator measurement updates

The measured wire chooses its first X/Y pivot, otherwise its first Z pivot. Only that
column is cleared. The X/Y pivot is discarded; every other row, including scalar rows,
is retained. A signed Z outcome row is prepended. Source outcome `true` denotes the
positive Z branch and `false` the negative branch.

The theorem transports simultaneous input constraints to the unnormalized projected
vector. It does not assert nonzero branch probability, generator independence or a
physical stabilizer-family premise.
-/

@[expose] public section

namespace HeisenbergLogic.Measurement

open Stabilizer

variable {n m : Nat}

/-- Prepare only the measured column, using the same pivot choice and ordered row products
as the existing generator normalizer. No later-wire sweep is performed. -/
def prepare (q : Fin n) (t : Tableau n m) : Tableau n m :=
  match choosePivot t [] q with
  | none => t
  | some (p, kind) => clearColumn t q p kind

/-- Retain all rows except an X/Y pivot, which is replaced by the measured Z assertion. -/
def retainedIndices (q : Fin n) (t : Tableau n m) : List (Fin m) :=
  match choosePivot t [] q with
  | some (p, .xy) => (List.finRange m).filter (fun r => decide (r ≠ p))
  | _ => List.finRange m

/-- The prepared tableau describes exactly the original simultaneous constraints. -/
theorem prepare_equiv (q : Fin n) (t : Tableau n m) :
    Tableau.Equivalent t (prepare q t) := by
  unfold prepare
  split
  · exact Tableau.Equivalent.refl t
  next p kind h => exact clearColumn_equiv t q p kind

private theorem noXY_of_no_xy_pivot (q : Fin n) (t : Tableau n m)
    (h : ∀ p, choosePivot t [] q ≠ some (p, .xy)) :
    ∀ r, (t r).isXY q = false := by
  cases hf : (List.finRange m).find?
      (fun r => decide (r ∉ ([] : List (Fin m))) && (t r).isXY q) with
  | none =>
    intro r
    have hn := List.find?_eq_none.mp hf r (List.mem_finRange r)
    simpa using hn
  | some p =>
    exact False.elim (h p (by simp only [choosePivot, hf]))

private theorem clearRow_xy_preserves_noXY (q : Fin n) (p target r : Fin m)
    (t : Tableau n m) (hr : (t r).isXY q = false) :
    (clearRow q p .xy t target r).isXY q = false := by
  unfold clearRow
  split
  · exact hr
  next htp =>
    by_cases hrt : r = target
    · subst r
      simp [PivotKind.accepts, hr]
    · split
      · simpa only [Tableau.replaceMul_apply_ne t p target r hrt] using hr
      · exact hr

private theorem clearRows_xy_preserves_noXY (q : Fin n) (p r : Fin m)
    (targets : List (Fin m)) (t : Tableau n m) (hr : (t r).isXY q = false) :
    (clearRows q p .xy targets t r).isXY q = false := by
  induction targets generalizing t with
  | nil => exact hr
  | cons target targets ih =>
    exact ih _ (clearRow_xy_preserves_noXY q p target r t hr)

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
    (targets : List (Fin m)) (t : Tableau n m)
    (hp : (t p).isXY q = true) (hr : r ≠ p) (hm : r ∈ targets) :
    (clearRows q p .xy targets t r).isXY q = false := by
  induction targets generalizing t with
  | nil => simp at hm
  | cons target targets ih =>
    by_cases hrt : r = target
    · subst r
      exact clearRows_xy_preserves_noXY q p target targets _
        (clearRow_xy_clears q p target t hp hr)
    · have hm' : r ∈ targets := (List.mem_cons.mp hm).resolve_left hrt
      exact ih _ (by simpa only [clearRow_pivot] using hp) hm'

private theorem clearRow_preserves_noXY_all (q : Fin n) (p target : Fin m)
    (kind : PivotKind) (t : Tableau n m) (h : ∀ r, (t r).isXY q = false) :
    ∀ r, (clearRow q p kind t target r).isXY q = false := by
  intro r
  unfold clearRow
  split
  · exact h r
  next htp =>
    split
    · by_cases hrt : r = target
      · subst r
        simp only [Tableau.replaceMul_target, PhasedPauli.isXY,
          PhasedPauli.hasX_mul, h p, h target, Bool.xor_self]
      · simpa only [Tableau.replaceMul_apply_ne t p target r hrt] using h r
    · exact h r

private theorem clearRows_preserves_noXY_all (q : Fin n) (p : Fin m)
    (kind : PivotKind) (targets : List (Fin m)) (t : Tableau n m)
    (h : ∀ r, (t r).isXY q = false) :
    ∀ r, (clearRows q p kind targets t r).isXY q = false := by
  induction targets generalizing t with
  | nil => exact h
  | cons target targets ih =>
    exact ih _ (clearRow_preserves_noXY_all q p target kind t h)

/-- Every retained generator commutes with a computational-basis measurement on the wire.
The only possible X/Y row after clearing is precisely the discarded pivot. -/
theorem prepared_isXY_false_of_retained (q : Fin n) (t : Tableau n m)
    (r : Fin m) (hr : r ∈ retainedIndices q t) : (prepare q t r).isXY q = false := by
  cases hp : choosePivot t [] q with
  | none =>
    simp only [prepare, hp]
    exact noXY_of_no_xy_pivot q t (by intro p; simp [hp]) r
  | some pivot =>
    rcases pivot with ⟨p, kind⟩
    cases kind with
    | xy =>
      have hrp : r ≠ p := by
        simpa only [retainedIndices, hp, List.mem_filter, List.mem_finRange, true_and,
          decide_eq_true_eq] using hr
      simpa only [prepare, hp, clearColumn] using
        clearRows_xy_clears q p r (List.finRange m) t
          (choosePivot_matches hp) hrp (List.mem_finRange r)
    | z =>
      have hn : ∀ r, (t r).isXY q = false :=
        noXY_of_no_xy_pivot q t (by intro p'; simp [hp])
      simpa only [prepare, hp, clearColumn] using
        clearRows_preserves_noXY_all q p .z (List.finRange m) t hn r

/-- Compute the measurement generators, storing the prepared row data before extracting the
retained rows. Positive and negative outcome rows remain exact, without a phase quotient. -/
def update (q : Fin n) (outcome : Bool) (t : Tableau n m) : List (PhasedPauli n) :=
  let rows := Tableau.materialize (prepare q t)
  resultRow q outcome :: (retainedIndices q t).map (fun r => rows[r.val])

/-- Mathematical view of the stored-vector implementation of the update. -/
theorem update_eq (q : Fin n) (outcome : Bool) (t : Tableau n m) :
    update q outcome t = resultRow q outcome :: (retainedIndices q t).map (prepare q t) := by
  simp only [update, Tableau.materialize_eq]

/-- X/Y measurement replaces one generator; a commuting column adds the outcome row.
Every row other than the selected X/Y pivot is retained, including residual dependent and
scalar rows. -/
theorem update_length (q : Fin n) (outcome : Bool) (t : Tableau n m) :
    (update q outcome t).length =
      match choosePivot t [] q with
      | some (_, .xy) => m
      | _ => m + 1 := by
  rw [update_eq]
  cases hp : choosePivot t [] q with
  | none => simp [retainedIndices, hp]
  | some pivot =>
    rcases pivot with ⟨p, kind⟩
    cases kind with
    | z => simp [retainedIndices, hp]
    | xy =>
      have he : (List.finRange m).filter (fun r => decide (r ≠ p)) =
          (List.finRange m).erase p := by
        rw [(List.nodup_finRange m).erase_eq_filter p]
        congr 1
      simp only [retainedIndices, hp, List.length_cons, List.length_map, he,
        List.length_erase_of_mem (List.mem_finRange p), List.length_finRange]
      have := p.isLt
      omega

/-- Every input common fixed vector projects into the computed outcome generator family.
The statement includes impossible outcomes, whose unnormalized projected vector is zero. -/
theorem update_sound (q : Fin n) (outcome : Bool) (t : Tableau n m)
    (ψ : SQIR.Register n → ℂ) (hψ : Tableau.Holds t ψ) :
    SatisfiesAll ((update q outcome t).map PhasedPauli.matrix) (project q outcome ψ) := by
  rw [update_eq, List.map_cons, satisfiesAll_cons]
  refine ⟨resultRow_satisfies q outcome ψ, ?_⟩
  have hp := (prepare_equiv q t ψ).mp hψ
  intro A hA
  rcases List.mem_map.mp hA with ⟨r, hr, rfl⟩
  rcases List.mem_map.mp hr with ⟨j, hj, rfl⟩
  exact satisfies_project (prepare q t j) q outcome ψ
    (prepared_isXY_false_of_retained q t j hj) (hp j)

end HeisenbergLogic.Measurement
