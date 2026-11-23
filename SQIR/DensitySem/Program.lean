/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.Syntax.Program
public import SQIR.DensitySem.Measurement

/-! # Unnormalized density semantics of general SQIR programs

Measurement executes its true branch after P₁ and its false branch after P₀, then sums their
outputs. This is a linear channel on arbitrary input matrices, with no purity, product-state or
normalization premise. Equivalence is equality of these complete channels.
-/

@[expose] public section
namespace SQIR

noncomputable def Program.denote {n} : Program n → MatrixMap (Register n) (Register n) ℂ
  | .skip => LinearMap.id
  | .seq first second => second.denote.comp first.denote
  | .unitary body => body.channel
  | .measure q whenTrue whenFalse =>
      whenTrue.denote.comp (Measurement.branch q true) +
        whenFalse.denote.comp (Measurement.branch q false)

noncomputable abbrev Program.density {n} (p : Program n) := p.denote

@[simp] theorem Program.denote_skip {n} : (Program.skip : Program n).denote = LinearMap.id := rfl
@[simp] theorem Program.denote_seq {n} (p q : Program n) :
    (p.seq q).denote = q.denote.comp p.denote := rfl
@[simp] theorem Program.denote_unitary {n} (u : UnitaryProgram n) :
    (Program.unitary u).denote = u.channel := rfl
@[simp] theorem Program.denote_measure {n} (q : Fin n) (t f : Program n) :
    (Program.measure q t f).denote = t.denote.comp (Measurement.branch q true) +
      f.denote.comp (Measurement.branch q false) := rfl

/-- Every branch sum, sequential composition and embedded unitary remains completely positive. -/
theorem Program.denote_isCompletelyPositive {n} (p : Program n) :
    p.denote.IsCompletelyPositive := by
  induction p with
  | skip => exact MatrixMap.IsCompletelyPositive.id
  | seq first second ihfirst ihsecond => exact ihfirst.comp ihsecond
  | unitary u => exact u.channel_isCompletelyPositive
  | measure q t f iht ihf =>
    exact ((Measurement.branch_isCompletelyPositive q true).comp iht).add
      ((Measurement.branch_isCompletelyPositive q false).comp ihf)

/-- All general programs preserve trace, even on nonpositive or unnormalized input matrices. -/
theorem Program.denote_isTracePreserving {n} (p : Program n) :
    p.denote.IsTracePreserving := by
  induction p with
  | skip => exact MatrixMap.IsTracePreserving.id
  | seq first second ihfirst ihsecond => exact ihfirst.comp ihsecond
  | unitary u => exact u.channel_isTracePreserving
  | measure q t f iht ihf =>
    intro ρ
    change Matrix.trace (t.denote (Measurement.branch q true ρ) +
      f.denote (Measurement.branch q false ρ)) = ρ.trace
    rw [Matrix.trace_add, iht, ihf, add_comm]
    exact Measurement.branch_trace_sum q ρ

@[simp] theorem Program.denote_zero {n} (p : Program n) :
    p.denote (0 : Matrix (Register n) (Register n) ℂ) = 0 := map_zero p.denote

theorem Program.denote_add {n} (p : Program n) (ρ σ : Matrix (Register n) (Register n) ℂ) :
    p.denote (ρ + σ) = p.denote ρ + p.denote σ := map_add p.denote ρ σ

theorem Program.denote_smul {n} (p : Program n) (a : ℂ) (ρ : Matrix (Register n) (Register n) ℂ) :
    p.denote (a • ρ) = a • p.denote ρ := map_smul p.denote a ρ

/-- Channel equivalence quantifies over every input matrix and includes zero register width. -/
def Program.Equivalent {n} (p q : Program n) : Prop := p.denote = q.denote

theorem Program.equivalent_refl {n} (p : Program n) : p.Equivalent p := rfl

theorem Program.Equivalent.symm {n} {p q : Program n} (h : p.Equivalent q) : q.Equivalent p := Eq.symm h

theorem Program.Equivalent.trans {n} {p q r : Program n} (hpq : p.Equivalent q)
    (hqr : q.Equivalent r) : p.Equivalent r := Eq.trans hpq hqr

instance Program.instSetoid (n : Nat) : Setoid (Program n) where
  r := Program.Equivalent
  iseqv := ⟨Program.equivalent_refl, fun h => h.symm, fun h k => h.trans k⟩

theorem Program.equivalent_iff {n} (p q : Program n) :
    p.Equivalent q ↔ ∀ ρ, p.denote ρ = q.denote ρ := by
  constructor
  · intro h ρ; exact congrArg (fun f => f ρ) h
  · intro h; exact LinearMap.ext h

/-- Sequencing is associative as an actual channel, independent of evaluation state. -/
theorem Program.seq_assoc {n} (a b c : Program n) :
    ((a.seq b).seq c).Equivalent (a.seq (b.seq c)) := by
  unfold Equivalent
  ext ρ i j
  rfl

theorem Program.seq_congr {n} {p p' q q' : Program n}
    (hp : p.Equivalent p') (hq : q.Equivalent q') :
    (p.seq q).Equivalent (p'.seq q') := by
  change q.denote.comp p.denote = q'.denote.comp p'.denote
  rw [hp, hq]

theorem Program.measure_congr {n} (q : Fin n) {t t' f f' : Program n}
    (ht : t.Equivalent t') (hf : f.Equivalent f') :
    (measure q t f).Equivalent (measure q t' f') := by
  change t.denote.comp _ + f.denote.comp _ = t'.denote.comp _ + f'.denote.comp _
  rw [ht, hf]

theorem Program.unitary_congr {n} {u v : UnitaryProgram n} (h : u.matrix = v.matrix) :
    (Program.unitary u).Equivalent (.unitary v) := by
  simp only [Equivalent, denote_unitary, UnitaryProgram.channel, h]

@[simp] theorem Program.skip_seq {n} (p : Program n) :
    (Program.seq .skip p).Equivalent p := by unfold Equivalent; ext ρ i j; rfl

@[simp] theorem Program.seq_skip {n} (p : Program n) :
    (Program.seq p .skip).Equivalent p := by unfold Equivalent; ext ρ i j; rfl

/-- The genuine empty unitary program agrees with the general skip command at every width. -/
theorem Program.unitary_skip {n} :
    (Program.unitary (.skip n)).Equivalent (.skip : Program n) := by
  change MatrixMap.conj (1 : Matrix (Register n) (Register n) ℂ) = LinearMap.id
  exact MatrixMap.congruence_one_eq_id

/-- Source c_eval_measure: branches recombine as an unread projective measurement. -/
@[simp] theorem Program.denote_observe {n} (q : Fin n) :
    (observe q).denote = Measurement.measure q := by
  change LinearMap.id.comp (Measurement.branch q true) +
    LinearMap.id.comp (Measurement.branch q false) = Measurement.branch q false +
      Measurement.branch q true
  simp [add_comm]

/-- The source X command has the existing exact Pauli-X channel. -/
theorem Program.denote_X {n} (q : Fin n) :
    (Program.X q).denote = MatrixMap.conj (Matrix.unitaryAt q (qubitUnitary Qubit.X)).val := by
  simp only [Program.X, denote_unitary, UnitaryProgram.channel, UnitaryProgram.matrix,
    Qubit.U3_X]

/-- Source c_eval_reset: keep the zero branch and lower the one branch with X P₁. -/
theorem Program.denote_reset0_kraus {n} (q : Fin n) :
    (reset0 q).denote = Measurement.branch q false +
      MatrixMap.conj ((Matrix.unitaryAt q (qubitUnitary Qubit.X)).val *
        Measurement.projector q true) := by
  simp only [reset0, denote_measure, denote_X, denote_skip, LinearMap.id_comp,
    Measurement.branch, MatrixMap.conj_comp]
  exact add_comm _ _

/-- Source c_eval_reset1: raise the zero branch with X P₀ and keep the one branch. -/
theorem Program.denote_reset1_kraus {n} (q : Fin n) :
    (reset1 q).denote =
      MatrixMap.conj ((Matrix.unitaryAt q (qubitUnitary Qubit.X)).val *
        Measurement.projector q false) + Measurement.branch q true := by
  simp only [reset1, denote_measure, denote_X, denote_skip, LinearMap.id_comp,
    Measurement.branch, MatrixMap.conj_comp]
  exact add_comm _ _

/-- Reset syntax agrees with the reusable full-register reset channel. -/
@[simp] theorem Program.denote_reset0 {n} (q : Fin n) :
    (reset0 q).denote = Measurement.reset q false := by
  simp only [reset0, denote_measure, denote_X, denote_skip, LinearMap.id_comp,
    Measurement.reset, Measurement.flip, Gate.matrix, Bool.not_false]
  exact add_comm _ _

@[simp] theorem Program.denote_reset1 {n} (q : Fin n) :
    (reset1 q).denote = Measurement.reset q true := by
  simp only [reset1, denote_measure, denote_X, denote_skip, LinearMap.id_comp,
    Measurement.reset, Measurement.flip, Gate.matrix, Bool.not_true]

@[simp] theorem Program.denote_set {n} (q : Fin n) (value : Bool) :
    (Program.set q value).denote = Measurement.reset q value := by
  cases value <;> simp [Program.set]

/-- Exact reset-to-zero formula, including every spectator coherence and correlation. -/
theorem Program.denote_reset0_apply {n} (q : Fin n)
    (ρ : Matrix (Register n) (Register n) ℂ) (a b : Register n) :
    (reset0 q).denote ρ a b =
      if a q = false ∧ b q = false then
        ρ (Function.update a q false) (Function.update b q false) +
        ρ (Function.update a q true) (Function.update b q true) else 0 := by
  rw [denote_reset0, Measurement.reset_apply]

/-- Exact reset-to-one formula in the original register layout. -/
theorem Program.denote_reset1_apply {n} (q : Fin n)
    (ρ : Matrix (Register n) (Register n) ℂ) (a b : Register n) :
    (reset1 q).denote ρ a b =
      if a q = true ∧ b q = true then
        ρ (Function.update a q false) (Function.update b q false) +
        ρ (Function.update a q true) (Function.update b q true) else 0 := by
  rw [denote_reset1, Measurement.reset_apply]

/-- Repeated unread measurement is idempotent, including spectator coherences. -/
theorem Program.observe_twice {n} (q : Fin n) :
    (Program.seq (observe q) (observe q)).Equivalent (observe q) := by
  simp only [Equivalent, denote_seq, denote_observe, Measurement.measure_idempotent]

@[simp] theorem Program.denote_repeat_zero {n} (p : Program n) :
    (p.repeat 0).denote = LinearMap.id := rfl

@[simp] theorem Program.denote_repeat_succ {n} (k : Nat) (p : Program n) :
    (Program.repeat (k+1) p).denote = (Program.repeat k p).denote.comp p.denote := rfl

@[simp] theorem Program.denote_boundedWhile_zero {n} (q : Fin n) (body : Program n) :
    (boundedWhile 0 q body).denote = LinearMap.id := rfl

/-- The finite loop's semantic unrolling tests first and preserves the original true-first order. -/
theorem Program.denote_boundedWhile_succ {n} (fuel : Nat) (q : Fin n) (body : Program n) :
    (boundedWhile (fuel+1) q body).denote =
      ((boundedWhile fuel q body).denote.comp body.denote).comp (Measurement.branch q true) +
        Measurement.branch q false := by
  simp [boundedWhile]

/-- Finite repetition is the exact endomorphism power, with no approximation. -/
theorem Program.denote_repeat {n} (k : Nat) (p : Program n) :
    (Program.repeat k p).denote = p.denote ^ k := by
  induction k with
  | zero => ext ρ i j; rfl
  | succ k ih =>
    rw [denote_repeat_succ, ih, pow_succ]
    rfl

/-- A positive number of no-op loop iterations is exactly one unread measurement. -/
theorem Program.denote_boundedWhile_skip {n} (fuel : Nat) (q : Fin n) :
    (boundedWhile (fuel+1) q (.skip : Program n)).denote = Measurement.measure q := by
  induction fuel with
  | zero => simp [boundedWhile, Measurement.measure, add_comm]
  | succ fuel ih =>
    rw [denote_boundedWhile_succ, denote_skip, LinearMap.comp_id, ih]
    ext ρ a b
    simp only [LinearMap.add_apply, LinearMap.comp_apply, Matrix.add_apply,
      Measurement.measure_apply, Measurement.branch_apply]
    cases a q <;> cases b q <;> simp

/-- One bounded iteration with an X body is exactly reset to zero. -/
theorem Program.denote_boundedWhile_one_X {n} (q : Fin n) :
    (boundedWhile 1 q (Program.X q)).denote = (reset0 q).denote := by
  simp [boundedWhile, reset0]

end SQIR
