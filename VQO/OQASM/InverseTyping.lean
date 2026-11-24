/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VQO.OQASM.Typing

/-! # Inverting typed OQASM source programs -/

@[expose] public section
namespace VQO.OQASM

variable {r : Nat} {sizes : Fin r → Nat}

@[simp] theorem Expr.positionPerm_inverse (e : Expr sizes) :
    e.inverse.positionPerm = e.positionPerm.symm := by
  induction e with
  | lshift x =>
    apply Equiv.ext
    rintro ⟨y,i⟩
    by_cases h : y = x
    · subst y; simp [inverse, positionPerm, Layout.leftPositions, Layout.rightPositions,
        Layout.onRegister]
    · simp [inverse, positionPerm, Layout.leftPositions, Layout.rightPositions,
        Layout.onRegister, h]
  | rshift x =>
    apply Equiv.ext
    rintro ⟨y,i⟩
    by_cases h : y = x
    · subst y; simp [inverse, positionPerm, Layout.leftPositions, Layout.rightPositions,
        Layout.onRegister]
    · simp [inverse, positionPerm, Layout.leftPositions, Layout.rightPositions,
        Layout.onRegister, h]
  | rev x =>
    apply Equiv.ext
    rintro ⟨y,i⟩
    by_cases h : y = x
    · subst y; simp [inverse, positionPerm, Layout.reversePositions, Layout.onRegister]
    · simp [inverse, positionPerm, Layout.reversePositions, Layout.onRegister, h]
  | seq a b iha ihb => simp [inverse, positionPerm, iha, ihb]
  | _ => rfl

@[simp] theorem Expr.neutral_inverse (e : Expr sizes) : e.inverse.Neutral ↔ e.Neutral := by
  simp only [Neutral, positionPerm_inverse]
  constructor
  · intro h; have hi := congrArg Equiv.symm h; simpa using hi
  · intro h; simp [h]

theorem Typed.inverse {env out : ModeEnv r} {e : Expr sizes}
    (typed : Typed sizes env e out) : Typed sizes out e.inverse env := by
  induction typed with
  | skip env => exact .skip env
  | x h => exact .x h
  | rz h => exact .rrz h
  | rrz h => exact .rz h
  | sr h b => exact .srr h b
  | srr h b => exact .sr h b
  | lshift h => exact .rshift h
  | rshift h => exact .lshift h
  | rev h => exact .rev h
  | @qft env x b mode bound =>
    have hrestore : Function.update (Function.update env x (.phi b)) x .nor = env := by
      funext y; by_cases h : y = x <;> simp [h, mode]
    have h : Typed sizes (Function.update env x (.phi b)) (.rqft x b)
        (Function.update (Function.update env x (.phi b)) x .nor) := .rqft (by simp) bound
    rw [hrestore] at h
    exact h
  | @rqft env x b mode bound =>
    have hrestore : Function.update (Function.update env x .nor) x (.phi b) = env := by
      funext y; by_cases h : y = x <;> simp [h, mode]
    have h : Typed sizes (Function.update env x .nor) (.qft x b)
        (Function.update (Function.update env x .nor) x (.phi b)) := .qft (by simp) bound
    rw [hrestore] at h
    exact h
  | cu mode fresh neutral _ ih =>
    exact .cu mode (by simpa using fresh) (Expr.neutral_inverse _ |>.mpr neutral) ih
  | seq _ _ iha ihb => exact .seq ihb iha

end VQO.OQASM
