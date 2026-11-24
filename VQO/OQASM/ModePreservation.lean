/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VQO.OQASM.Typing

/-! # Preservation of OQASM register modes -/

@[expose] public section
namespace VQO.OQASM
set_option backward.isDefEq.respectTransparency false

def Mode.isNor : Mode → Bool
  | .nor => true
  | .phi _ => false

namespace State

theorem rightMode_iff {k r : Nat} {sizes : Fin r → Nat} (env : ModeEnv r)
    (s : State k sizes) : RightMode env s ↔ ∀ p, (s p).isNor = (env p.1).isNor := by
  unfold RightMode
  constructor <;> intro h p <;> have hp := h p <;>
    cases hm : env p.1 <;> cases hv : s p <;> simp_all [Mode.isNor, Val.isNor]

theorem rightMode_nor {k r : Nat} {sizes : Fin r → Nat} {env : ModeEnv r}
    {s : State k sizes} (h : RightMode env s) (p : Pos sizes) (hm : env p.1 = .nor) :
    ∃ bit phase, s p = .nor bit phase := by
  have hp := h p
  rw [hm] at hp
  cases hv : s p <;> simp_all

theorem rightMode_phi {k r : Nat} {sizes : Fin r → Nat} {env : ModeEnv r}
    {s : State k sizes} (h : RightMode env s) (p : Pos sizes) {b : Nat}
    (hm : env p.1 = .phi b) : ∃ phase relative, s p = .phi phase relative := by
  have hp := h p
  rw [hm] at hp
  cases hv : s p <;> simp_all

theorem rightMode_permute {k r : Nat} {sizes : Fin r → Nat} {env : ModeEnv r}
    {s : State k sizes} (h : RightMode env s) (π : Equiv.Perm (Pos sizes))
    (hπ : ∀ p, (π p).1 = p.1) : RightMode env (permute π s) := by
  rw [rightMode_iff] at h ⊢
  intro p
  simpa only [permute, Function.comp_apply, hπ] using h (π p)

end State

namespace Typed

/-- Every well-typed symbolic execution has the declared output register modes. -/
theorem eval_rightMode {k r : Nat} {sizes : Fin r → Nat} {env out : ModeEnv r}
    {e : Expr sizes} (typed : Typed sizes env e out) (s : State k sizes)
    (hs : State.RightMode env s) : State.RightMode out (e.eval s) := by
  induction typed generalizing s with
  | skip => exact hs
  | @x env target hm =>
    rw [State.rightMode_iff] at hs ⊢
    intro p
    by_cases hp : p = target
    · subst p; simpa [Expr.eval] using hs target
    · simpa [Expr.eval, Function.update_of_ne hp] using hs p
  | @rz env q target hm =>
    rw [State.rightMode_iff] at hs ⊢
    intro p
    by_cases hp : p = target
    · subst p; simpa [Expr.eval] using hs target
    · simpa [Expr.eval, Function.update_of_ne hp] using hs p
  | @rrz env q target hm =>
    rw [State.rightMode_iff] at hs ⊢
    intro p
    by_cases hp : p = target
    · subst p; simpa [Expr.eval] using hs target
    · simpa [Expr.eval, Function.update_of_ne hp] using hs p
  | @sr env q reg b hm hb =>
    rw [State.rightMode_iff] at hs ⊢
    intro p
    by_cases hp : p.1 = reg ∧ p.2.val ≤ q <;> simpa [Expr.eval, hp] using hs p
  | @srr env q reg b hm hb =>
    rw [State.rightMode_iff] at hs ⊢
    intro p
    by_cases hp : p.1 = reg ∧ p.2.val ≤ q <;> simpa [Expr.eval, hp] using hs p
  | @lshift env reg hm =>
    apply State.rightMode_permute hs
    rintro ⟨y, i⟩
    by_cases h : y = reg
    · subst y; simp [Layout.leftPositions]
    · simp [Layout.leftPositions, h]
  | @rshift env reg hm =>
    apply State.rightMode_permute hs
    rintro ⟨y, i⟩
    by_cases h : y = reg
    · subst y; simp [Layout.rightPositions]
    · simp [Layout.rightPositions, h]
  | @rev env reg hm =>
    apply State.rightMode_permute hs
    rintro ⟨y, i⟩
    by_cases h : y = reg
    · subst y; simp [Layout.reversePositions]
    · simp [Layout.reversePositions, h]
  | @qft env reg b hm hb =>
    rw [State.rightMode_iff]
    rintro ⟨y, i⟩
    by_cases h : y = reg
    · subst y
      obtain ⟨bit, phase, hv⟩ := State.rightMode_nor hs ⟨reg, i⟩ hm
      simp only [Expr.eval, State.turnQft, State.updateRegister_same,
        Function.update_self, Mode.isNor]
      by_cases hi : i.val < b <;> simp [hi, hv, State.hadamard, Val.isNor]
    · simpa [Expr.eval, State.turnQft, h, Function.update_of_ne h] using
        (State.rightMode_iff env s).mp hs ⟨y, i⟩
  | @rqft env reg b hm hb =>
    rw [State.rightMode_iff]
    rintro ⟨y, i⟩
    by_cases h : y = reg
    · subst y
      obtain ⟨phase, relative, hv⟩ := State.rightMode_phi hs ⟨reg, i⟩ hm
      simp only [Expr.eval, State.turnRqft, State.updateRegister_same,
        Function.update_self, Mode.isNor]
      by_cases hi : i.val < b <;> simp [hi, hv, State.hadamard, Val.isNor]
    · simpa [Expr.eval, State.turnRqft, h, Function.update_of_ne h] using
        (State.rightMode_iff env s).mp hs ⟨y, i⟩
  | @cu env control body hm hf hn ht ih =>
    cases hb : (s control).bit <;> simp only [Expr.eval, hb, Bool.false_eq_true,
      ↓reduceIte]
    · exact hs
    · exact ih s hs
  | seq ha hb iha ihb => exact ihb _ (iha s hs)

end Typed
end VQO.OQASM
