/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VyZX.CoreData.Controlizer
public import VyZX.CoreRules.ChoiJamiolkowski
public import VyZX.CoreRules.GadgetChoi
public import VyZX.CoreRules.StateRules

/-! # Exact controlizer contracts and matrix-column interfaces -/
@[expose] public section
namespace VyZX
open SQIR
open scoped Matrix BigOperators
set_option backward.isDefEq.respectTransparency false
namespace ZX

theorem isControlledState_iff_entries {n : Nat} (c : ZX 1 n) :
    IsControlledState c ↔ ∀ y, c.denote y (constant 1 false) = 1 := by
  constructor
  · intro h y
    change ((stateBit false).compose c).denote = _ at h
    simpa only [compose_stateBit, denote_uniformState] using
      congrArg (fun A : Operator 0 n => A y (constant 0 false)) h
  · intro h
    change ((stateBit false).compose c).denote = _
    ext y x
    simpa only [compose_stateBit, denote_uniformState] using h y

theorem isControlized_iff_entries {n m : Nat} (d : ZX n m) (c : ZX 1 (n+m)) :
    IsControlized d c ↔ ∀ y b, c.denote y (constant 1 b) =
      if b then (Real.sqrt 2 : ℂ)^(n+m) *
        d.denote (Register.splitAdd n m y).2 (Register.splitAdd n m y).1 else 1 := by
  constructor
  · rintro ⟨h₀,h₁⟩ y b
    cases b
    · exact (isControlledState_iff_entries c).mp h₀ y
    · change ((stateBit true).compose c).denote = _ at h₁
      simpa only [compose_stateBit, denote_scale, Matrix.smul_apply, smul_eq_mul,
        denote_procToState_apply, Bool.true_eq, ite_true] using
          congrArg (fun A : Operator 0 (n+m) => A y (constant 0 false)) h₁
  · intro h
    constructor
    · exact (isControlledState_iff_entries c).mpr (fun y => h y false)
    · change ((stateBit true).compose c).denote = _
      ext y x
      simpa only [compose_stateBit, denote_scale, Matrix.smul_apply, smul_eq_mul,
        denote_procToState_apply, Bool.true_eq, ite_true] using h y true

theorem isControlledScalar_iff_bool (z : ℂ) (c : ZX 1 0) :
    IsControlledScalar z c ↔ ∀ b,
      Exact ((stateBit b).compose c) (scale (if b then z else 1) empty) := by
  constructor
  · rintro ⟨h₀,h₁⟩ b
    cases b
    · exact h₀.trans (scale_one empty).symm
    · exact h₁
  · intro h
    exact ⟨(h false).trans (scale_one empty), h true⟩

theorem isControlledScalar_iff_entries (z : ℂ) (c : ZX 1 0) :
    IsControlledScalar z c ↔ ∀ y b, c.denote y (constant 1 b) = if b then z else 1 := by
  rw [isControlledScalar_iff_bool]
  constructor
  · intro h y b
    simpa only [compose_stateBit, denote_scale, Matrix.smul_apply, denote_empty,
      Matrix.one_apply, eq_iff_true_of_subsingleton, ite_true, smul_eq_mul, mul_one] using
      congrArg (fun A : Operator 0 0 => A y (constant 0 false)) (h b)
  · intro h b
    ext y x
    simpa only [compose_stateBit, denote_scale, Matrix.smul_apply, denote_empty,
      Matrix.one_apply, eq_iff_true_of_subsingleton, ite_true, smul_eq_mul, mul_one] using h y b

theorem controlledScalar_semantics {z : ℂ} {c : ZX 1 0} (h : IsControlledScalar z c) :
    c.denote = fun _ x => if x 0 then z else 1 := by
  ext y x
  have hx : x = constant 1 (x 0) := (registerOneEquiv.left_inv x).symm
  rw [hx, (isControlledScalar_iff_entries z c).mp h]
  rfl

theorem isControlledState_congr {n : Nat} {c c' : ZX 1 n} (h : Exact c c') :
    IsControlledState c ↔ IsControlledState c' := by
  rw [isControlledState_iff_entries, isControlledState_iff_entries]
  change c.denote = c'.denote at h
  rw [h]

theorem isControlledScalar_congr {z : ℂ} {c c' : ZX 1 0} (h : Exact c c') :
    IsControlledScalar z c ↔ IsControlledScalar z c' := by
  rw [isControlledScalar_iff_entries, isControlledScalar_iff_entries]
  change c.denote = c'.denote at h
  rw [h]

theorem isControlledState_cast {n m : Nat} (c : ZX 1 n) (h : n = m) :
    IsControlledState (c.cast rfl h) ↔ IsControlledState c := by subst m; rfl

theorem isControlized_congr {n m : Nat} {d d' : ZX n m} {c c' : ZX 1 (n+m)}
    (hd : Exact d d') (hc : Exact c c') : IsControlized d c ↔ IsControlized d' c' := by
  rw [isControlized_iff_entries, isControlized_iff_entries]
  change d.denote = d'.denote at hd
  change c.denote = c'.denote at hc
  rw [hd,hc]

private theorem invSqrt_pow_cancel (n : Nat) :
    ((Real.sqrt 2 : ℂ)⁻¹)^n * (Real.sqrt 2 : ℂ)^n = 1 := by
  rw [← mul_pow, inv_mul_cancel₀ sqrtTwo_ne_zero, one_pow]

/-- Equivalence with the source's inverse-normalized unbent process equation. -/
theorem isControlized_iff_source {n m : Nat} (d : ZX n m) (c : ZX 1 (n+m)) :
    IsControlized d c ↔ IsControlledState c ∧
      Exact d (scale (((Real.sqrt 2 : ℂ)⁻¹)^(n+m)) ((state1.compose c).stateToProc)) := by
  apply and_congr_right
  intro _
  constructor
  · intro h
    change (state1.compose c).denote = _ at h
    change d.denote = _
    rw [denote_scale, denote_stateToProc, h, denote_scale, unvectorize_smul,
      denote_procToState, unvectorize_vectorize, smul_smul, invSqrt_pow_cancel, one_smul]
  · intro h
    change d.denote = _ at h
    change (state1.compose c).denote = _
    rw [denote_scale, denote_procToState, h, denote_scale, denote_stateToProc,
      vectorize_smul, vectorize_unvectorize, smul_smul]
    rw [mul_comm, invSqrt_pow_cancel, one_smul]

/-- The controlizer property depends only on the process's Choi vector. -/
private def ControlledFor {N : Nat} (s : ZX 0 N) (c : ZX 1 N) : Prop :=
  IsControlledState c ∧ Exact (state1.compose c) (scale ((Real.sqrt 2 : ℂ)^N) s)

private theorem controlledFor_congr {N : Nat} {s s' : ZX 0 N} {c c' : ZX 1 N}
    (hs : Exact s s') (hc : Exact c c') : ControlledFor s c ↔ ControlledFor s' c' := by
  unfold ControlledFor
  change s.denote = s'.denote at hs
  change c.denote = c'.denote at hc
  simp only [IsControlledState, Exact, denote_compose, denote_scale, hs, hc]

private theorem controlledFor_cast {N M : Nat} (s : ZX 0 N) (c : ZX 1 N) (h : N=M) :
    ControlledFor (s.cast rfl h) (c.cast rfl h) ↔ ControlledFor s c := by subst M; rfl

theorem isControlized_of_eq_procToState {n m n' m' : Nat}
    (d : ZX n m) (d' : ZX n' m') (h : n+m=n'+m')
    (c : ZX 1 (n+m)) (c' : ZX 1 (n'+m'))
    (hd : Exact d.procToState (d'.procToState.cast rfl h.symm))
    (hc : Exact c (c'.cast rfl h.symm)) (H : IsControlized d c) : IsControlized d' c' := by
  exact (controlledFor_cast d'.procToState c' h.symm).mp
    ((controlledFor_congr hd hc).mp H)

theorem isControlized_cast {n m n' m' : Nat} (d : ZX n m)
    (c : ZX 1 (n'+m')) (hn : n=n') (hm : m=m') :
    IsControlized (d.cast hn hm) c ↔
      IsControlized d (c.cast rfl (congrArg₂ (·+·) hn hm).symm) := by
  subst n'; subst m'; rfl

theorem controlledScalar_isControlized_scaled_empty {z : ℂ} {c : ZX 1 0}
    (h : IsControlledScalar z c) : IsControlized (scale z empty) c := by
  apply (isControlized_iff_entries _ _).mpr
  intro y b
  rw [(isControlledScalar_iff_entries z c).mp h]
  cases b <;> simp [denote_scale, Matrix.smul_apply, Matrix.one_apply,
    eq_iff_true_of_subsingleton]

end ZX
end VyZX
