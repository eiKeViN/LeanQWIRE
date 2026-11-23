/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.DensitySem.Program
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Reachable pure branches and their exact density sum

Vectors are unnormalized. A measurement branch is reachable exactly when its projected vector
is nonzero. The finite outcome list retains repeated branches, so its density sum counts path
multiplicities rather than treating reachable outputs as a set.
-/

@[expose] public section

namespace SQIR

abbrev StateVector (n : Nat) := Register n → ℂ

/-- The genuine finite-dimensional Euclidean norm, used only for branch admissibility. -/
noncomputable def Program.vectorNorm {n : Nat} (ψ : StateVector n) : ℝ :=
  ‖(WithLp.toLp 2 ψ : EuclideanSpace ℂ (Register n))‖

@[simp] theorem Program.vectorNorm_eq_zero_iff {n : Nat} (ψ : StateVector n) :
    vectorNorm ψ = 0 ↔ ψ = 0 := by simp [vectorNorm]

theorem Program.vectorNorm_ne_zero_iff {n : Nat} (ψ : StateVector n) :
    vectorNorm ψ ≠ 0 ↔ ψ ≠ 0 := not_congr (vectorNorm_eq_zero_iff ψ)

/-- Source nondeterministic evaluation, with true measurement branch first. -/
inductive Program.Evaluates {n : Nat} : Program n → StateVector n → StateVector n → Prop
  | skip (ψ) : Evaluates .skip ψ ψ
  | unitary (u : UnitaryProgram n) (ψ) : Evaluates (.unitary u) ψ (u.matrix.val.mulVec ψ)
  | measureTrue (q : Fin n) (t f : Program n) (ψ φ : StateVector n)
      (possible : (Measurement.projector q true).mulVec ψ ≠ 0)
      (branch : Evaluates t ((Measurement.projector q true).mulVec ψ) φ) :
      Evaluates (.measure q t f) ψ φ
  | measureFalse (q : Fin n) (t f : Program n) (ψ φ : StateVector n)
      (possible : (Measurement.projector q false).mulVec ψ ≠ 0)
      (branch : Evaluates f ((Measurement.projector q false).mulVec ψ) φ) :
      Evaluates (.measure q t f) ψ φ
  | seq {first second : Program n} {ψ χ φ : StateVector n}
      (left : Evaluates first ψ χ) (right : Evaluates second χ φ) :
      Evaluates (.seq first second) ψ φ

@[simp] theorem Program.evaluates_skip_iff {n : Nat} (ψ φ : StateVector n) :
    Evaluates (.skip : Program n) ψ φ ↔ φ = ψ := by
  constructor
  · intro h; cases h; rfl
  · intro h; subst φ; exact .skip ψ

@[simp] theorem Program.evaluates_unitary_iff {n : Nat} (u : UnitaryProgram n)
    (ψ φ : StateVector n) :
    Evaluates (.unitary u) ψ φ ↔ φ = u.matrix.val.mulVec ψ := by
  constructor
  · intro h; cases h; rfl
  · intro h; subst φ; exact .unitary u ψ

@[simp] theorem Program.evaluates_seq_iff {n : Nat} (p q : Program n)
    (ψ φ : StateVector n) :
    Evaluates (.seq p q) ψ φ ↔ ∃ χ, Evaluates p ψ χ ∧ Evaluates q χ φ := by
  constructor
  · intro h; cases h with | seq h₁ h₂ => exact ⟨_, h₁, h₂⟩
  · rintro ⟨χ, h₁, h₂⟩; exact .seq h₁ h₂

@[simp] theorem Program.evaluates_measure_iff {n : Nat} (q : Fin n) (t f : Program n)
    (ψ φ : StateVector n) :
    Evaluates (.measure q t f) ψ φ ↔
      ((Measurement.projector q true).mulVec ψ ≠ 0 ∧
        Evaluates t ((Measurement.projector q true).mulVec ψ) φ) ∨
      ((Measurement.projector q false).mulVec ψ ≠ 0 ∧
        Evaluates f ((Measurement.projector q false).mulVec ψ) φ) := by
  constructor
  · intro h
    cases h with
    | measureTrue _ _ _ _ _ hn hb => exact Or.inl ⟨hn, hb⟩
    | measureFalse _ _ _ _ _ hn hb => exact Or.inr ⟨hn, hb⟩
  · rintro (⟨hn, hb⟩ | ⟨hn, hb⟩)
    · exact .measureTrue q t f ψ φ hn hb
    · exact .measureFalse q t f ψ φ hn hb

/-- The source's nonzero Euclidean-norm guard is exactly the vector guard used above. -/
theorem Program.Evaluates.measureTrue_of_norm {n : Nat} (q : Fin n) (t f : Program n)
    (ψ φ : StateVector n)
    (h : vectorNorm ((Measurement.projector q true).mulVec ψ) ≠ 0)
    (hb : Evaluates t ((Measurement.projector q true).mulVec ψ) φ) :
    Evaluates (.measure q t f) ψ φ :=
  .measureTrue q t f ψ φ ((vectorNorm_ne_zero_iff _).mp h) hb

def Program.NDEquivalent {n : Nat} (p q : Program n) : Prop :=
  ∀ ψ φ, Evaluates p ψ φ ↔ Evaluates q ψ φ

theorem Program.ndEquivalent_refl {n : Nat} (p : Program n) : p.NDEquivalent p :=
  fun _ _ => Iff.rfl

theorem Program.NDEquivalent.symm {n : Nat} {p q : Program n} (h : p.NDEquivalent q) :
    q.NDEquivalent p := fun ψ φ => (h ψ φ).symm

theorem Program.NDEquivalent.trans {n : Nat} {p q r : Program n}
    (h : p.NDEquivalent q) (k : q.NDEquivalent r) : p.NDEquivalent r :=
  fun ψ φ => (h ψ φ).trans (k ψ φ)

theorem Program.nd_seq_assoc {n : Nat} (p q r : Program n) :
    ((p.seq q).seq r).NDEquivalent (p.seq (q.seq r)) := by
  intro ψ φ
  simp only [evaluates_seq_iff]
  constructor
  · rintro ⟨b, ⟨a, hp, hq⟩, hr⟩
    exact ⟨a, hp, b, hq, hr⟩
  · rintro ⟨a, hp, b, hq, hr⟩
    exact ⟨b, ⟨a, hp, hq⟩, hr⟩

theorem Program.nd_seq_congr {n : Nat} {p p' q q' : Program n}
    (hp : p.NDEquivalent p') (hq : q.NDEquivalent q') :
    (p.seq q).NDEquivalent (p'.seq q') := by
  intro ψ φ
  simp only [evaluates_seq_iff]
  constructor
  · rintro ⟨χ, h₁, h₂⟩; exact ⟨χ, (hp ψ χ).mp h₁, (hq χ φ).mp h₂⟩
  · rintro ⟨χ, h₁, h₂⟩; exact ⟨χ, (hp ψ χ).mpr h₁, (hq χ φ).mpr h₂⟩

theorem Program.nd_measure_congr {n : Nat} (q : Fin n) {t t' f f' : Program n}
    (ht : t.NDEquivalent t') (hf : f.NDEquivalent f') :
    (Program.measure q t f).NDEquivalent (.measure q t' f') := by
  intro ψ φ
  simp only [evaluates_measure_iff]
  rw [ht _ _, hf _ _]

/-- Orthogonal projections either repeat the same branch or erase a contradictory branch. -/
theorem Program.projected_twice {n : Nat} (q : Fin n) (a b : Bool) (ψ : StateVector n) :
    (Measurement.projector q a).mulVec ((Measurement.projector q b).mulVec ψ) =
      if a = b then (Measurement.projector q a).mulVec ψ else 0 := by
  funext x
  cases a <;> cases b <;> cases h : x q <;> simp [Measurement.projector_mulVec, h]

/-- A zero input has no admissible measurement branch, while skip and unitary still accept it. -/
theorem Program.not_evaluates_measure_zero {n : Nat} (q : Fin n) (t f : Program n)
    (φ : StateVector n) : ¬ Evaluates (.measure q t f) 0 φ := by simp

/-- An unread measurement immediately before the same test has no new reachable outputs. -/
theorem Program.nd_observe_measure {n : Nat} (q : Fin n) (t f : Program n) :
    (Program.seq (.observe q) (.measure q t f)).NDEquivalent (.measure q t f) := by
  intro ψ φ
  constructor
  · intro h
    rcases (evaluates_seq_iff _ _ _ _).mp h with ⟨χ, ho, hm⟩
    simp only [observe, evaluates_measure_iff, evaluates_skip_iff] at ho
    rcases ho with ⟨ht, rfl⟩ | ⟨hf, rfl⟩
    · have hb : (Measurement.projector q true).mulVec ψ ≠ 0 ∧
          Evaluates t ((Measurement.projector q true).mulVec ψ) φ := by
        rw [evaluates_measure_iff, projected_twice, projected_twice] at hm
        simpa using hm
      exact (evaluates_measure_iff _ _ _ _ _).mpr (Or.inl hb)
    · have hb : (Measurement.projector q false).mulVec ψ ≠ 0 ∧
          Evaluates f ((Measurement.projector q false).mulVec ψ) φ := by
        rw [evaluates_measure_iff, projected_twice, projected_twice] at hm
        simpa using hm
      exact (evaluates_measure_iff _ _ _ _ _).mpr (Or.inr hb)
  · intro h
    rcases (evaluates_measure_iff _ _ _ _ _).mp h with ⟨ht, hb⟩ | ⟨hf, hb⟩
    · refine Evaluates.seq (χ := (Measurement.projector q true).mulVec ψ) ?_ ?_
      · exact .measureTrue q .skip .skip ψ _ ht (.skip _)
      · apply Evaluates.measureTrue q t f _ φ
        · simpa [projected_twice] using ht
        · simpa [projected_twice] using hb
    · refine Evaluates.seq (χ := (Measurement.projector q false).mulVec ψ) ?_ ?_
      · exact .measureFalse q .skip .skip ψ _ hf (.skip _)
      · apply Evaluates.measureFalse q t f _ φ
        · simpa [projected_twice] using hf
        · simpa [projected_twice] using hb

/-- Source `meas_reset`: measuring before reset does not change nondeterministic evaluation. -/
theorem Program.nd_observe_reset0 {n : Nat} (q : Fin n) :
    (Program.seq (.observe q) (.reset0 q)).NDEquivalent (.reset0 q) :=
  nd_observe_measure q (.X q) .skip

theorem Program.nd_observe_reset1 {n : Nat} (q : Fin n) :
    (Program.seq (.observe q) (.reset1 q)).NDEquivalent (.reset1 q) :=
  nd_observe_measure q .skip (.X q)

noncomputable local instance {n : Nat} : DecidableEq (StateVector n) := Classical.decEq _

/-- A finite branch enumeration: identical outputs from distinct paths stay duplicated. -/
noncomputable def Program.outcomes {n : Nat} : Program n → StateVector n → List (StateVector n)
  | .skip, ψ => [ψ]
  | .unitary u, ψ => [u.matrix.val.mulVec ψ]
  | .seq p q, ψ => (p.outcomes ψ).flatMap q.outcomes
  | .measure q t f, ψ =>
    (if (Measurement.projector q true).mulVec ψ = 0 then []
      else t.outcomes ((Measurement.projector q true).mulVec ψ)) ++
    (if (Measurement.projector q false).mulVec ψ = 0 then []
      else f.outcomes ((Measurement.projector q false).mulVec ψ))

/-- Finite branch enumeration and the independent inductive relation agree exactly. -/
theorem Program.evaluates_iff_mem_outcomes {n : Nat} (p : Program n)
    (ψ φ : StateVector n) : p.Evaluates ψ φ ↔ φ ∈ p.outcomes ψ := by
  induction p generalizing ψ φ with
  | skip => simp [outcomes]
  | unitary u => simp [outcomes]
  | seq p q ihp ihq => simp [outcomes, List.mem_flatMap, ← ihp, ← ihq]
  | measure q t f iht ihf =>
    by_cases ht : (Measurement.projector q true).mulVec ψ = 0 <;>
      by_cases hf : (Measurement.projector q false).mulVec ψ = 0 <;>
      simp [outcomes, ht, hf, ← iht, ← ihf]

/-- Rank-one density of an arbitrary, possibly unnormalized or zero amplitude vector. -/
def Program.pureDensity {n : Nat} (ψ : StateVector n) :
    Matrix (Register n) (Register n) ℂ := Matrix.vecMulVec ψ (star ψ)

@[simp] theorem Program.pureDensity_zero {n : Nat} : pureDensity (0 : StateVector n) = 0 := by
  ext i j; simp [pureDensity]

/-- Actual matrix conjugation sends a rank-one density to its propagated vector density. -/
theorem Program.conj_pureDensity {n : Nat}
    (M : Matrix (Register n) (Register n) ℂ) (ψ : StateVector n) :
    MatrixMap.conj M (pureDensity ψ) = pureDensity (M.mulVec ψ) := by
  change M * Matrix.vecMulVec ψ (star ψ) * M.conjTranspose =
    Matrix.vecMulVec (M.mulVec ψ) (star (M.mulVec ψ))
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec]

/-- The density sum of a path list counts repeated vectors with their full multiplicity. -/
def Program.ensemble {n : Nat} : List (StateVector n) → Matrix (Register n) (Register n) ℂ
  | [] => 0
  | ψ :: l => pureDensity ψ + ensemble l

@[simp] theorem Program.ensemble_nil {n : Nat} : ensemble ([] : List (StateVector n)) = 0 := rfl

@[simp] theorem Program.ensemble_cons {n : Nat} (ψ : StateVector n) (l : List (StateVector n)) :
    ensemble (ψ :: l) = pureDensity ψ + ensemble l := rfl

theorem Program.ensemble_append {n : Nat} (l r : List (StateVector n)) :
    ensemble (l ++ r) = ensemble l + ensemble r := by
  induction l with
  | nil => simp
  | cons ψ l ih => simp [ih, add_assoc]

private theorem map_ensemble {n : Nat} (F : MatrixMap (Register n) (Register n) ℂ)
    (f : StateVector n → List (StateVector n))
    (h : ∀ ψ, F (Program.pureDensity ψ) = Program.ensemble (f ψ))
    (l : List (StateVector n)) :
    F (Program.ensemble l) = Program.ensemble (l.flatMap f) := by
  induction l with
  | nil => simp
  | cons ψ l ih => simp [List.flatMap_cons, map_add, h, ih, Program.ensemble_append]

/-- The general density semantics is the sum of all reachable, unnormalized pure branches.
The list sum retains equal outputs from distinct measurement histories. -/
theorem Program.denote_pureDensity {n : Nat} (p : Program n) (ψ : StateVector n) :
    p.denote (pureDensity ψ) = ensemble (p.outcomes ψ) := by
  induction p generalizing ψ with
  | skip => simp [denote, outcomes]
  | unitary u =>
    change MatrixMap.conj u.matrix.val (pureDensity ψ) = pureDensity (u.matrix.val.mulVec ψ) + 0
    rw [conj_pureDensity, add_zero]
  | seq p q ihp ihq =>
    change q.denote (p.denote (pureDensity ψ)) = ensemble ((p.outcomes ψ).flatMap q.outcomes)
    rw [ihp]
    exact map_ensemble q.denote q.outcomes ihq _
  | measure q t f iht ihf =>
    have ht0 : ensemble (t.outcomes 0) = 0 := by rw [← iht, pureDensity_zero, map_zero]
    have hf0 : ensemble (f.outcomes 0) = 0 := by rw [← ihf, pureDensity_zero, map_zero]
    change t.denote (MatrixMap.conj (Measurement.projector q true) (pureDensity ψ)) +
      f.denote (MatrixMap.conj (Measurement.projector q false) (pureDensity ψ)) = _
    rw [conj_pureDensity, conj_pureDensity, iht, ihf]
    by_cases ht : (Measurement.projector q true).mulVec ψ = 0 <;>
      by_cases hf : (Measurement.projector q false).mulVec ψ = 0 <;>
      simp [outcomes, ht, hf, ht0, hf0, ensemble_append]

/-- The branch decomposition also propagates arbitrary finite mixtures of pure inputs. -/
theorem Program.denote_ensemble {n : Nat} (p : Program n) (inputs : List (StateVector n)) :
    p.denote (ensemble inputs) = ensemble (inputs.flatMap p.outcomes) :=
  map_ensemble p.denote p.outcomes p.denote_pureDensity inputs

/-- The exact density sum retains the complete input weight, including unnormalized inputs. -/
theorem Program.outcomes_trace {n : Nat} (p : Program n) (ψ : StateVector n) :
    Matrix.trace (ensemble (p.outcomes ψ)) = Matrix.trace (pureDensity ψ) := by
  rw [← denote_pureDensity]
  exact p.denote_isTracePreserving _

end SQIR
