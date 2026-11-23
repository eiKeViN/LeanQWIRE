/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VOQC.PropagateClassical.Projection

/-! # Unitary-block propagation of one known computational bit -/

@[expose] public section
namespace VOQC.Classical
open SQIR
set_option backward.isDefEq.respectTransparency false

/-- Replace a classically controlled CNOT and update the tracked bit; H/target-CNOT lose it. -/
def gate {n} (q : Fin n) (b : Bool) (g : Gate n) : Circuit n × Option Bool :=
  match g with
  | .h r => ([g],if q = r then none else some b)
  | .x r => ([g],some (if q = r then !b else b))
  | .z _ | .phase _ _ => ([g],some b)
  | .cx c t _ => if q = c then (if b then [.x t] else [],some b)
      else ([g],if q = t then none else some b)

def unitary {n} (q : Fin n) (b : Bool) : Circuit n → Circuit n × Option Bool
  | [] => ([],some b)
  | g :: t =>
      let (out,known) := gate q b g
      match known with
      | none => (out ++ t,none)
      | some b' => let (rest,final) := unitary q b' t; (out ++ rest,final)

theorem gate_correct {n} (q : Fin n) (b : Bool) (g : Gate n) :
    (gate q b g).1.channel.comp (Measurement.branch q b) =
      (Circuit.channel [g]).comp (Measurement.branch q b) := by
  cases g with
  | h r | x r | z r | phase a r => rfl
  | cx c t hct =>
    by_cases hc : q = c
    · subst q
      cases b <;>
        simp only [gate,ite_true,Bool.false_eq_true,ite_false,Circuit.channel,
          Circuit.matrix_nil,Circuit.matrix_cons,one_mul,Matrix.UnitaryGroup.one_val]
      · apply selected_conj_eq
        simpa using (cnot_selected c t hct false).symm
      · apply selected_conj_eq
        simpa using (cnot_selected c t hct true).symm
    · simp only [gate,hc,ite_false]

private theorem phase_commute {n} (q r : Fin n) (b : Bool) (a : ℚ) :
    Commute (Measurement.projector q b) (Gate.phase a r).matrix.val := by
  simpa only [UnitaryProgram.Rz,UnitaryProgram.U1,UnitaryProgram.matrix,
    Qubit.U3_phase,Gate.matrix,Qubit.phaseQ] using
    CoreEquivalences.projector_phase_commute q r b ((a : ℝ)*Real.pi)

/-- The reported bit is certified by projection on the original output, not by a truth table. -/
theorem gate_known {n} (q : Fin n) (b : Bool) (g : Gate n) (b' : Bool)
    (h : (gate q b g).2 = some b') :
    (Measurement.branch q b').comp ((Circuit.channel [g]).comp (Measurement.branch q b)) =
      (Circuit.channel [g]).comp (Measurement.branch q b) := by
  simp only [Circuit.channel,Circuit.matrix_cons,Circuit.matrix_nil,one_mul]
  cases g with
  | h r =>
    by_cases hqr : q = r
    · simp [gate,hqr] at h
    · have he : b = b' := by simpa [gate,hqr] using h
      subst b'
      apply commute_selected_closed
      simpa only [Circuit.matrix_cons,Circuit.matrix_nil,one_mul] using
        noRef_projector_commute q b [.h r] (by simpa [NoRef,Gate.support] using hqr)
  | x r =>
    by_cases hqr : q = r
    · subst r
      have he : (!b) = b' := by simpa [gate] using h
      subst b'
      exact selected_closed q b (!b) _ (projector_flip_selected q b)
    · have he : b = b' := by simpa [gate,hqr] using h
      subst b'
      apply commute_selected_closed
      simpa only [Circuit.matrix_cons,Circuit.matrix_nil,one_mul] using
        noRef_projector_commute q b [.x r] (by simpa [NoRef,Gate.support] using hqr)
  | z r =>
    have he : b = b' := by simpa [gate] using h
    subst b'
    apply commute_selected_closed
    simpa only [Gate.matrix,Qubit.phaseQ_one_eq_Z] using phase_commute q r b 1
  | phase a r =>
    have he : b = b' := by simpa [gate] using h
    subst b'
    exact commute_selected_closed q b _ (phase_commute q r b a)
  | cx c t hct =>
    by_cases hc : q = c
    · subst q
      have he : b = b' := by simpa [gate] using h
      subst b'
      exact commute_selected_closed c b _
        (CoreEquivalences.projector_cnot_commute c c t b hct hct)
    · by_cases ht : q = t
      · simp [gate,ht,hct.symm] at h
      · have he : b = b' := by simpa [gate,hc,ht] using h
        subst b'
        exact commute_selected_closed q b _
          (CoreEquivalences.projector_cnot_commute q c t b hct ht)

end VOQC.Classical

namespace VOQC.Classical
open SQIR
set_option backward.isDefEq.respectTransparency false

abbrev Channel (n : Nat) := MatrixMap (Register n) (Register n) ℂ

/-- Exact replacement and retained-bit evidence on the selected computational subspace. -/
structure Certificate {n : Nat} (q : Fin n) (b : Bool)
    (original optimized : Channel n) (known : Option Bool) : Prop where
  correct : optimized * Measurement.branch q b = original * Measurement.branch q b
  known : ∀ d, known = some d →
    Measurement.branch q d * (original * Measurement.branch q b) =
      original * Measurement.branch q b

/-- Equality restricted to a projector applies to every map whose image is in that projector. -/
theorem selected_congr {n : Nat} (P A E F : Channel n) (hA : P*A=A) (hEF : E*P=F*P) :
    E*A=F*A := by
  calc
    E*A = (E*P)*A := by rw [mul_assoc,hA]
    _ = (F*P)*A := by rw [hEF]
    _ = F*A := by rw [mul_assoc,hA]

theorem Certificate.chain {n : Nat} {q : Fin n} {b d : Bool}
    {A A' B B' : Channel n} {known : Option Bool}
    (ha : Certificate q b A A' (some d)) (hb : Certificate q d B B' known) :
    Certificate q b (B*A) (B'*A') known := by
  constructor
  · calc
      (B'*A')*Measurement.branch q b = B'*(A*Measurement.branch q b) := by rw [mul_assoc,ha.correct]
      _ = B*(A*Measurement.branch q b) := selected_congr _ _ _ _ (ha.known d rfl) hb.correct
      _ = _ := (mul_assoc _ _ _).symm
  · intro e he
    simpa only [mul_assoc] using
      selected_congr (Measurement.branch q d) (A*Measurement.branch q b)
        (Measurement.branch q e * B) B (ha.known d rfl)
        (by simpa only [mul_assoc] using hb.known e he)

theorem Certificate.stop {n : Nat} {q : Fin n} {b : Bool} {A A' : Channel n}
    (h : Certificate q b A A' none) (B : Channel n) :
    Certificate q b (B*A) (B*A') none := by
  exact ⟨by simpa only [mul_assoc] using congrArg (B * ·) h.correct,by simp⟩

theorem Certificate.identity {n : Nat} (q : Fin n) (b : Bool) :
    Certificate q b 1 1 (some b) := by
  constructor
  · rfl
  · intro d hd
    cases hd
    simpa only [one_mul,Module.End.mul_eq_comp,ite_true] using Measurement.branch_comp_branch q b b

theorem gate_certificate {n : Nat} (q : Fin n) (b : Bool) (g : Gate n) :
    Certificate q b (Circuit.channel [g]) (gate q b g).1.channel (gate q b g).2 :=
  ⟨gate_correct q b g,gate_known q b g⟩

theorem circuit_channel_cons {n : Nat} (g : Gate n) (tail : Circuit n) :
    Circuit.channel (g::tail) = tail.channel * Circuit.channel [g] :=
  Circuit.channel_append [g] tail

/-- Full unitary-block correctness, retaining a semantic certificate for every reported bit. -/
theorem unitary_certificate {n : Nat} (q : Fin n) (b : Bool) (c : Circuit n) :
    Certificate q b c.channel (unitary q b c).1.channel (unitary q b c).2 := by
  induction c generalizing b with
  | nil =>
    simp only [unitary,circuit_channel_nil]
    change Certificate q b 1 1 (some b)
    exact Certificate.identity q b
  | cons g tail ih =>
    rw [circuit_channel_cons]
    cases hg : gate q b g with
    | mk out known =>
      have hc := gate_certificate q b g
      simp only [hg] at hc
      cases known with
      | none =>
        simpa only [unitary,hg,Circuit.channel_append,← Module.End.mul_eq_comp ] using hc.stop (Circuit.channel tail)
      | some d =>
        cases ht : unitary q d tail with
        | mk rest final =>
          have hr := ih d
          simp only [ht] at hr
          simpa only [unitary,hg,ht,Circuit.channel_append,← Module.End.mul_eq_comp ] using hc.chain hr

theorem unitary_correct {n : Nat} (q : Fin n) (b : Bool) (c : Circuit n) :
    (unitary q b c).1.channel.comp (Measurement.branch q b) =
      c.channel.comp (Measurement.branch q b) := (unitary_certificate q b c).correct

theorem unitary_known {n : Nat} (q : Fin n) (b : Bool) (c : Circuit n) (d : Bool)
    (h : (unitary q b c).2 = some d) :
    (Measurement.branch q d).comp (c.channel.comp (Measurement.branch q b)) =
      c.channel.comp (Measurement.branch q b) := (unitary_certificate q b c).known d h

end VOQC.Classical
