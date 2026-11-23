/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VOQC.MappingConstraints.Main
public import VOQC.Main.Lcr

/-! # Full-basis wrapper of the checked Nam LCR optimizer -/

@[expose] public section
namespace VOQC.Main
open SQIR
set_option backward.isDefEq.respectTransparency false

noncomputable def optimizeNamLcr {n : Nat} (c : Full.Circuit n) :
    Option (Full.Circuit n × Full.Circuit n × Full.Circuit n) := do
  let rational ← Full.toRzQ c
  let parts ← VOQC.optimizeNamLcr rational
  pure (liftRzQ parts.1,liftRzQ parts.2.1,liftRzQ parts.2.2)

theorem programPhase_repeat {n : Nat} {p q : UnitaryProgram n} (h : p.PhaseEquivalent q) (k : Nat) :
    (p.repeat k).PhaseEquivalent (q.repeat k) := by
  induction k with
  | zero => exact UnitaryProgram.PhaseEquivalent.refl _
  | succ k ih => exact h.seq ih

theorem optimizeNamLcr_correct {n : Nat} (body left center right : Full.Circuit n)
    (h : optimizeNamLcr body = some (left,center,right)) (k : Nat) :
    (((Full.toProgram left).seq ((Full.toProgram center).repeat k)).seq (Full.toProgram right)).PhaseEquivalent
      ((Full.toProgram body).repeat (k+2)) := by
  cases hc : Full.toRzQ body with
  | none => simp [optimizeNamLcr,hc,Option.bind_eq_bind] at h
  | some rational =>
    cases hl : VOQC.optimizeNamLcr rational with
    | none => simp [optimizeNamLcr,hc,hl,Option.bind_eq_bind] at h
    | some parts =>
      obtain ⟨l,c,r⟩ := parts
      have he : (liftRzQ l,liftRzQ c,liftRzQ r) = (left,center,right) := by
        simpa [optimizeNamLcr,hc,hl,Option.bind_eq_bind] using h
      obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.inj he |>.imp id Prod.mk.inj
      have loop := VOQC.optimizeNamLcr_correct hl k
      have hloop : (((Full.toProgram (liftRzQ l)).seq ((Full.toProgram (liftRzQ c)).repeat k)).seq
          (Full.toProgram (liftRzQ r))).PhaseEquivalent ((rational.repeat (k+2)).toProgram) := by
        rcases loop with ⟨z,hz,hzEq⟩
        refine ⟨z,hz,?_⟩
        simpa only [UnitaryProgram.matrix,Full.toProgram_matrix,liftRzQ_matrix,
          UnitaryProgram.matrix_repeat,Circuit.toProgram_matrix,Circuit.matrix_append,
          Circuit.matrix_repeat,Matrix.UnitaryGroup.mul_val] using hzEq
      have hbridge : (rational.repeat (k+2)).toProgram.PhaseEquivalent
          ((Full.toProgram body).repeat (k+2)) := by
        apply UnitaryProgram.PhaseEquivalent.trans _ (programPhase_repeat (Full.toRzQ_correct body hc).symm (k+2))
        apply UnitaryProgram.PhaseEquivalent.of_matrix_eq
        simp only [Circuit.toProgram_matrix,Circuit.matrix_repeat,UnitaryProgram.matrix_repeat]
      exact hloop.trans hbridge

theorem optimizeNamLcr_respects {n : Nat} (edge : Fin n → Fin n → Prop)
    (body left center right : Full.Circuit n) (hb : FullRespects edge body)
    (h : optimizeNamLcr body = some (left,center,right)) :
    FullRespects edge left ∧ FullRespects edge center ∧ FullRespects edge right := by
  cases hc : Full.toRzQ body with
  | none => simp [optimizeNamLcr,hc,Option.bind_eq_bind] at h
  | some rational =>
    cases hl : VOQC.optimizeNamLcr rational with
    | none => simp [optimizeNamLcr,hc,hl,Option.bind_eq_bind] at h
    | some parts =>
      obtain ⟨l,c,r⟩ := parts
      have he : (liftRzQ l,liftRzQ c,liftRzQ r) = (left,center,right) := by
        simpa [optimizeNamLcr,hc,hl,Option.bind_eq_bind] using h
      obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.inj he |>.imp id Prod.mk.inj
      have hr : Respects edge rational := (rational_nativeRespects edge rational).mp
        (nativeRespects_of_edges edge (Full.toRzQ_edges body hc).symm hb)
      have hs := VOQC.optimizeNamLcr_respects edge hr hl
      exact ⟨liftRzQ_respects edge l hs.1,liftRzQ_respects edge c hs.2.1,liftRzQ_respects edge r hs.2.2⟩

end VOQC.Main
