/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VOQC.GateCancellation.SourceMoves
public import VOQC.UnitaryListRepresentation.Rewrite
public import SQIR.Equivalences.Basic
public import SQIR.Equivalences.HadamardDuality

/-! # Exact semantics of every named source propagation family

The first-reference guards protect the skipped gaps. The proof explicitly accounts for those
gaps, including the two CNOT rules which return a skipped block to the unprocessed suffix.
-/

@[expose] public section

namespace VOQC

open SQIR

private theorem unary_noRef_commute {n : Nat} (g : Gate n) (q : Fin n) (l : Circuit n)
    (hg : g.support = {q}) (hl : NoRef q l) : Commute g.matrix (Circuit.matrix l) := by
  apply Rewrite.gate_commute_matrix g l
  intro a ha
  apply Gate.matrix_commute
  rw [hg]
  exact Finset.disjoint_singleton_left.mpr (hl a ha)

private theorem binary_noRef_commute {n : Nat} (c t : Fin n) (hct : c ≠ t)
    (l : Circuit n) (hc : NoRef c l) (ht : NoRef t l) :
    Commute (Gate.cx c t hct).matrix (Circuit.matrix l) := by
  apply Rewrite.gate_commute_matrix
  intro a ha
  apply Gate.matrix_commute
  apply Finset.disjoint_left.mpr
  intro q hq hqa
  have hqt : q = c ∨ q = t := by simpa [Gate.support] using hq
  rcases hqt with rfl | rfl
  · exact hc a ha hqa
  · exact ht a ha hqa

private theorem move_right {n : Nat} (g : Gate n) (pre tail : Circuit n)
    (h : Commute g.matrix (Circuit.matrix pre)) :
    Circuit.matrix (pre ++ g :: tail) = Circuit.matrix (g :: (pre ++ tail)) := by
  simpa only [Circuit.matrix_append, Circuit.matrix_cons, mul_assoc] using
    congrArg (fun U => Circuit.matrix tail * U) h.eq

private theorem hch_factor {M : Type*} [Monoid M] (H A B C : M)
    (ha : Commute H A) (hb : Commute H B) :
    H * B * C * A * H = B * (H * C * H) * A := by
  calc
    _ = B * H * C * A * H := by rw [hb.eq]
    _ = B * H * C * (A * H) := by simp only [mul_assoc]
    _ = B * H * C * (H * A) := by rw [ha.symm.eq]
    _ = _ := by simp only [mul_assoc]

private theorem cpc_factor {M : Type*} [Monoid M] (C A B P : M)
    (ha : Commute C A) (hb : Commute C B) (hpa : Commute P A) :
    C * B * P * A * C = B * A * (C * P * C) := by
  calc
    _ = B * C * P * A * C := by rw [hb.eq]
    _ = B * C * (P * A) * C := by simp only [mul_assoc]
    _ = B * C * (A * P) * C := by rw [hpa.eq]
    _ = B * (C * A) * P * C := by simp only [mul_assoc]
    _ = B * (A * C) * P * C := by rw [ha.eq]
    _ = _ := by simp only [mul_assoc]

set_option maxHeartbeats 2000000 in
/-- Every source-family move preserves the exact full-register unitary matrix. -/
theorem SourceMove.correct {n : Nat} {g : Gate n} {input pre rest : Circuit n}
    (h : SourceMove g input pre rest) :
    Circuit.matrix (pre ++ g :: rest) = Circuit.matrix (g :: input) := by
  cases h with
  | phaseH a c t hct l₁ l₃ l₅ tail h₁ h₃ h₅ =>
    let P := (Gate.phase a t).matrix
    let H := (Gate.h t).matrix
    let C := (Gate.cx c t hct).matrix
    let block := l₁ ++ [.h t] ++ l₃ ++ [.cx c t hct] ++ l₅ ++ [.h t]
    have hh₃ := unary_noRef_commute (.h t) t l₃ rfl h₃
    have hh₅ := unary_noRef_commute (.h t) t l₅ rfl h₅
    have hcore : Commute P (H * C * H) := by
      change P * (H * C * H) = (H * C * H) * P
      simpa only [Circuit.matrix_cons, Circuit.matrix_nil, one_mul, mul_assoc] using
        (SQIR.phase_hch_commute a c t hct).symm
    have hm : Circuit.matrix block =
        (Circuit.matrix l₅ * (H * C * H) * Circuit.matrix l₃) * Circuit.matrix l₁ := by
      calc
        _ = (H * Circuit.matrix l₅ * C * Circuit.matrix l₃ * H) * Circuit.matrix l₁ := by
          simp only [block, Circuit.matrix_append, Circuit.matrix_cons,
            Circuit.matrix_nil, one_mul, mul_assoc]
          rfl
        _ = _ := by rw [hch_factor H (Circuit.matrix l₃) (Circuit.matrix l₅) C hh₃ hh₅]
    have hp : Commute P (Circuit.matrix block) := by
      rw [hm]
      exact (((unary_noRef_commute (.phase a t) t l₅ rfl h₅).mul_right hcore).mul_right
        (unary_noRef_commute (.phase a t) t l₃ rfl h₃)).mul_right
        (unary_noRef_commute (.phase a t) t l₁ rfl h₁)
    simpa only [block, List.append_assoc] using move_right (.phase a t) block rest hp
  | phaseC a b c t hct l₁ l₃ l₅ tail h₁ h₃ h₅ hc₃ hc₅ =>
    let P := (Gate.phase a t).matrix
    let B := (Gate.phase b t).matrix
    let C := (Gate.cx c t hct).matrix
    let block := l₁ ++ [.cx c t hct] ++ l₃ ++ [.phase b t] ++ l₅ ++ [.cx c t hct]
    have hc3 := binary_noRef_commute c t hct l₃ hc₃ h₃
    have hc5 := binary_noRef_commute c t hct l₅ hc₅ h₅
    have hb3 := unary_noRef_commute (.phase b t) t l₃ rfl h₃
    have hcore : Commute P (C * B * C) := by
      change P * (C * B * C) = (C * B * C) * P
      simpa only [Circuit.matrix_cons, Circuit.matrix_nil, one_mul, mul_assoc] using
        (SQIR.phase_cpc_commute a b c t hct).symm
    have hm : Circuit.matrix block =
        (Circuit.matrix l₅ * Circuit.matrix l₃ * (C * B * C)) * Circuit.matrix l₁ := by
      calc
        _ = (C * Circuit.matrix l₅ * B * Circuit.matrix l₃ * C) * Circuit.matrix l₁ := by
          simp only [block, Circuit.matrix_append, Circuit.matrix_cons,
            Circuit.matrix_nil, one_mul, mul_assoc]
          rfl
        _ = _ := by rw [cpc_factor C (Circuit.matrix l₃) (Circuit.matrix l₅) B hc3 hc5 hb3]
    have hp : Commute P (Circuit.matrix block) := by
      rw [hm]
      exact (((unary_noRef_commute (.phase a t) t l₅ rfl h₅).mul_right
        (unary_noRef_commute (.phase a t) t l₃ rfl h₃)).mul_right hcore).mul_right
        (unary_noRef_commute (.phase a t) t l₁ rfl h₁)
    simpa only [block, List.append_assoc] using move_right (.phase a t) block rest hp
  | phaseControl a c t hct l tail hl =>
    have hp : Commute (Gate.phase a c).matrix
        (Circuit.matrix (l ++ [.cx c t hct])) := by
      simpa only [Circuit.matrix_append, Circuit.matrix_cons, Circuit.matrix_nil, one_mul] using
        (Gate.phase_control_commute a c t hct).mul_right
          (unary_noRef_commute (.phase a c) c l rfl hl)
    exact move_right (.phase a c) (l ++ [.cx c t hct]) rest hp
  | xTarget c t hct l tail hl =>
    have hp : Commute (Gate.x t).matrix (Circuit.matrix (l ++ [.cx c t hct])) := by
      simpa only [Circuit.matrix_append, Circuit.matrix_cons, Circuit.matrix_nil, one_mul] using
        (Gate.x_target_commute c t hct).mul_right
          (unary_noRef_commute (.x t) t l rfl hl)
    exact move_right (.x t) (l ++ [.cx c t hct]) rest hp
  | cnotPhase a c t hct l tail hl =>
    have hp := (unary_noRef_commute (.phase a c) c l rfl hl).mul_right
      (Gate.phase_control_commute a c t hct)
    simpa only [Circuit.matrix_append, Circuit.matrix_cons, Circuit.matrix_nil,
      one_mul, mul_assoc] using congrArg (fun U => Circuit.matrix tail * U) hp.eq.symm
  | cnotTarget c d t hct hdt l tail hl hc =>
    have hp : Commute (Gate.cx c t hct).matrix (Circuit.matrix (l ++ [.cx d t hdt])) := by
      simpa only [Circuit.matrix_append, Circuit.matrix_cons, Circuit.matrix_nil, one_mul] using
        (Gate.cnot_shared_target_commute c d t hct hdt).mul_right
          (binary_noRef_commute c t hct l hc hl)
    exact move_right (.cx c t hct) (l ++ [.cx d t hdt]) rest hp
  | cnotControl c t u hct hcu l tail hl ht =>
    have hp : Commute (Gate.cx c t hct).matrix (Circuit.matrix (l ++ [.cx c u hcu])) := by
      simpa only [Circuit.matrix_append, Circuit.matrix_cons, Circuit.matrix_nil, one_mul] using
        (Gate.cnot_shared_control_commute c t u hct hcu).mul_right
          (binary_noRef_commute c t hct l hl ht)
    exact move_right (.cx c t hct) (l ++ [.cx c u hcu]) rest hp
  | cnotH c t u hct htu hcu l₁ l₃ l₅ tail h₁ h₃ h₅ hc₁ hc₃ =>
    let G := (Gate.cx c t hct).matrix
    let H := (Gate.h t).matrix
    let C := (Gate.cx t u htu).matrix
    let block := l₁ ++ [.h t] ++ l₃ ++ [.cx t u htu] ++ [.h t]
    have hh₃ := unary_noRef_commute (.h t) t l₃ rfl h₃
    have hh₅ := unary_noRef_commute (.h t) t l₅ rfl h₅
    have hcore : Commute G (H * C * H) := by
      change G * (H * C * H) = (H * C * H) * G
      simpa only [Circuit.matrix_cons, Circuit.matrix_nil, one_mul, mul_assoc] using
        (SQIR.cnot_hch_commute c t u hct htu hcu).symm
    have hm : Circuit.matrix block = (H * C * H) * Circuit.matrix l₃ * Circuit.matrix l₁ := by
      calc
        _ = (H * 1 * C * Circuit.matrix l₃ * H) * Circuit.matrix l₁ := by
          simp only [block, Circuit.matrix_append, Circuit.matrix_cons,
            Circuit.matrix_nil, one_mul, mul_one, mul_assoc]
          rfl
        _ = _ := by rw [hch_factor H (Circuit.matrix l₃) 1 C hh₃ (Commute.one_right H), one_mul]
    have hp : Commute G (Circuit.matrix block) := by
      rw [hm]
      exact (hcore.mul_right (binary_noRef_commute c t hct l₃ hc₃ h₃)).mul_right
        (binary_noRef_commute c t hct l₁ hc₁ h₁)
    have hi : Circuit.matrix
        (l₁ ++ [.h t] ++ l₃ ++ [.cx t u htu] ++ l₅ ++ [.h t] ++ tail) =
        Circuit.matrix (block ++ l₅ ++ tail) := by
      simp only [block, Circuit.matrix_append, Circuit.matrix_cons,
        Circuit.matrix_nil, one_mul]
      rw [hh₅.left_comm]
    calc
      _ = Circuit.matrix (.cx c t hct :: (block ++ l₅ ++ tail)) := by
        simpa only [block, List.append_assoc] using move_right (.cx c t hct) block (l₅ ++ tail) hp
      _ = _ := by simp only [Circuit.matrix_cons]; rw [← hi]
  | cnotSwap a b c t hct l₁ l₃ l₅ tail h₁ h₃ h₅ hc₁ hc₃ =>
    let G := (Gate.cx c t hct).matrix
    let P := (Gate.phase a t).matrix
    let Q := (Gate.phase b t).matrix
    let A := Circuit.matrix l₁
    let B := Circuit.matrix l₃
    let D := Circuit.matrix l₅
    let T := Circuit.matrix tail
    have hq5 := unary_noRef_commute (.phase b t) t l₅ rfl h₅
    have hq3 := unary_noRef_commute (.phase b t) t l₃ rfl h₃
    have hp3 := unary_noRef_commute (.phase a t) t l₃ rfl h₃
    have hg1 := binary_noRef_commute c t hct l₁ hc₁ h₁
    have hg3 := binary_noRef_commute c t hct l₃ hc₃ h₃
    have hlocal : G * P * G * Q = Q * G * P * G := by
      simpa only [Circuit.matrix_cons, Circuit.matrix_nil, one_mul, mul_assoc] using
        (SQIR.cnot_pcp_swap a b c t hct).symm
    have hout : Circuit.matrix
        ((l₁ ++ [.phase b t] ++ l₃ ++ [.cx c t hct] ++ [.phase a t]) ++
          .cx c t hct :: (l₅ ++ tail)) = T * D * (G * P * G * Q) * (B * A) := by
      calc
        _ = T * D * G * P * G * (B * Q) * A := by
          simp only [T, D, G, P, Q, B, A, Circuit.matrix_append,
            Circuit.matrix_cons, Circuit.matrix_nil, one_mul, mul_assoc]
        _ = T * D * G * P * G * (Q * B) * A := by rw [hq3.symm.eq]
        _ = _ := by simp only [mul_assoc]
    have hin : Circuit.matrix (.cx c t hct ::
        (l₁ ++ [.phase a t] ++ l₃ ++ [.cx c t hct] ++ l₅ ++ [.phase b t] ++ tail)) =
        T * D * (Q * G * P * G) * (B * A) := by
      calc
        _ = T * (Q * D) * G * B * P * A * G := by
          simp only [T, D, G, P, Q, B, A, Circuit.matrix_append,
            Circuit.matrix_cons, Circuit.matrix_nil, one_mul, mul_assoc]
        _ = T * (D * Q) * G * B * P * A * G := by rw [hq5.eq]
        _ = T * D * Q * G * (B * P) * A * G := by simp only [mul_assoc]
        _ = T * D * Q * G * (P * B) * A * G := by rw [hp3.symm.eq]
        _ = T * D * Q * G * P * B * (A * G) := by simp only [mul_assoc]
        _ = T * D * Q * G * P * B * (G * A) := by rw [hg1.symm.eq]
        _ = T * D * Q * G * P * (B * G) * A := by simp only [mul_assoc]
        _ = T * D * Q * G * P * (G * B) * A := by rw [hg3.symm.eq]
        _ = _ := by simp only [mul_assoc]
    rw [hout, hin, hlocal]

end VOQC
