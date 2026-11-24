/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VQO.OQASM.FourierArithmetic
public import VQO.OQASM.ModePreservation

/-! # Preservation of finite Fourier consistency

The global precision contract bounds existing Phi registers as well as the
rotations appearing in a program. SR and its inverse update an actual finite
Boolean word, rather than assuming closure of Fourier-state predicates.
-/

@[expose] public section
namespace VQO.OQASM
set_option backward.isDefEq.respectTransparency false

def ModeEnv.WellFormed {r : Nat} (env : ModeEnv r) (k : Nat)
    (sizes : Fin r → Nat) : Prop :=
  ∀ x b, env x = .phi b → b ≤ sizes x ∧ b < k

namespace State

theorem FourierConsistent.eval_of_nor_support {k r : Nat} {sizes : Fin r → Nat}
    {env : ModeEnv r} {s : State k sizes} (h : FourierConsistent env s)
    (e : Expr sizes) (he : ∀ p ∈ e.support, env p.1 = .nor) :
    FourierConsistent env (e.eval s) := by
  intro reg b hm
  obtain ⟨bits, hb⟩ := h reg b hm
  refine ⟨bits, fun i => ?_⟩
  have hf : (⟨reg, i⟩ : Pos sizes) ∉ e.support := by
    intro hp
    have hn := he ⟨reg, i⟩ hp
    rw [hm] at hn
    cases hn
  rw [e.eval_fresh s _ hf]
  exact hb i

end State

namespace Typed

theorem output_wellFormed {k r : Nat} {sizes : Fin r → Nat} {env out : ModeEnv r}
    {e : Expr sizes} (typed : Typed sizes env e out)
    (henv : env.WellFormed k sizes) (hprec : e.Precise k) :
    out.WellFormed k sizes := by
  induction typed with
  | skip | x | rz | rrz | sr | srr | lshift | rshift | rev | cu => exact henv
  | @qft env reg b hm hb =>
    intro y d hy
    by_cases h : y = reg
    · subst y
      simp only [Function.update_self, Mode.phi.injEq] at hy
      subst d
      exact ⟨hb, hprec⟩
    · rw [Function.update_of_ne h] at hy
      exact henv y d hy
  | @rqft env reg b hm hb =>
    intro y d hy
    by_cases h : y = reg
    · subst y; simp at hy
    · rw [Function.update_of_ne h] at hy
      exact henv y d hy
  | seq ha hb iha ihb => exact ihb (iha henv hprec.1) hprec.2

/-- Fourier suffix uniformity and finite tails survive every typed source operation. -/
theorem eval_fourierConsistent {k r : Nat} {sizes : Fin r → Nat} {env out : ModeEnv r}
    {e : Expr sizes} (typed : Typed sizes env e out) (s : State k sizes)
    (henv : env.WellFormed k sizes) (hprec : e.Precise k)
    (hmodes : State.RightMode env s) (hfourier : State.FourierConsistent env s) :
    State.FourierConsistent out (e.eval s) := by
  induction typed generalizing s with
  | skip => exact hfourier
  | @x env target hm =>
    apply hfourier.eval_of_nor_support
    intro p hp
    simp only [Expr.support, Finset.mem_singleton] at hp
    subst p
    exact hm
  | @rz env q target hm =>
    apply hfourier.eval_of_nor_support
    intro p hp
    simp only [Expr.support, Finset.mem_singleton] at hp
    subst p
    exact hm
  | @rrz env q target hm =>
    apply hfourier.eval_of_nor_support
    intro p hp
    simp only [Expr.support, Finset.mem_singleton] at hp
    subst p
    exact hm
  | @lshift env reg hm =>
    apply hfourier.eval_of_nor_support
    intro p hp
    have he : p.1 = reg := by simpa [Expr.support, Expr.register] using hp
    rw [he]; exact hm
  | @rshift env reg hm =>
    apply hfourier.eval_of_nor_support
    intro p hp
    have he : p.1 = reg := by simpa [Expr.support, Expr.register] using hp
    rw [he]; exact hm
  | @rev env reg hm =>
    apply hfourier.eval_of_nor_support
    intro p hp
    have he : p.1 = reg := by simpa [Expr.support, Expr.register] using hp
    rw [he]; exact hm
  | @sr env q reg b hm hq =>
    intro y d hy
    by_cases hyr : y = reg
    · subst y
      have hdb : d = b := Mode.phi.inj (hy.symm.trans hm)
      subst d
      obtain ⟨bits, hbits⟩ := hfourier reg b hm
      have hb := henv reg b hm
      refine ⟨replacePrefix bits
        (prefixWord bits hb.1 + BitVec.ofNat b (2 ^ (b - (q + 1)))), fun i => ?_⟩
      rw [qftPhase_add_step bits hb.1 hb.2.le hq]
      obtain ⟨phase, relative, hv⟩ := State.rightMode_phi hmodes ⟨reg, i⟩ hm
      have hr := hbits i
      simp only [hv, Val.relative] at hr
      by_cases hiq : i.val ≤ q <;> simp [Expr.eval, hiq, hv, Val.rotate, hr, Val.relative]
    · obtain ⟨bits, hbits⟩ := hfourier y d hy
      exact ⟨bits, fun i => by simpa [Expr.eval, hyr] using hbits i⟩
  | @srr env q reg b hm hq =>
    intro y d hy
    by_cases hyr : y = reg
    · subst y
      have hdb : d = b := Mode.phi.inj (hy.symm.trans hm)
      subst d
      obtain ⟨bits, hbits⟩ := hfourier reg b hm
      have hb := henv reg b hm
      refine ⟨replacePrefix bits
        (prefixWord bits hb.1 - BitVec.ofNat b (2 ^ (b - (q + 1)))), fun i => ?_⟩
      rw [qftPhase_sub_step bits hb.1 hb.2.le hq]
      obtain ⟨phase, relative, hv⟩ := State.rightMode_phi hmodes ⟨reg, i⟩ hm
      have hr := hbits i
      simp only [hv, Val.relative] at hr
      by_cases hiq : i.val ≤ q <;> simp [Expr.eval, hiq, hv, Val.unrotate, hr, Val.relative]
    · obtain ⟨bits, hbits⟩ := hfourier y d hy
      exact ⟨bits, fun i => by simpa [Expr.eval, hyr] using hbits i⟩
  | @qft env reg b hm hb =>
    intro y d hy
    by_cases hyr : y = reg
    · subst y
      simp only [Function.update_self, Mode.phi.injEq] at hy
      subst d
      refine ⟨fun i => (s ⟨reg, i⟩).bit, fun i => ?_⟩
      obtain ⟨bit, phase, hv⟩ := State.rightMode_nor hmodes ⟨reg, i⟩ hm
      by_cases hi : i.val < b
      · simp [Expr.eval, State.turnQft, hi, hv, Val.relative]
      · simp [Expr.eval, State.turnQft, hi, hv, State.hadamard, qftPhase,
          Val.relative, Val.bit]
    · rw [Function.update_of_ne hyr] at hy
      obtain ⟨bits, hbits⟩ := hfourier y d hy
      exact ⟨bits, fun i => by simpa [Expr.eval, State.turnQft, hyr] using hbits i⟩
  | @rqft env reg b hm hb =>
    intro y d hy
    have hyr : y ≠ reg := by intro h; subst y; simp at hy
    rw [Function.update_of_ne hyr] at hy
    obtain ⟨bits, hbits⟩ := hfourier y d hy
    exact ⟨bits, fun i => by simpa [Expr.eval, State.turnRqft, hyr] using hbits i⟩
  | @cu env control body hm hf hn ht ih =>
    cases hb : (s control).bit <;> simp only [Expr.eval, hb, Bool.false_eq_true, ↓reduceIte]
    · exact hfourier
    · exact ih s henv hprec hmodes hfourier
  | seq ha hb iha ihb =>
    exact ihb _ (ha.output_wellFormed henv hprec.1) hprec.2
      (ha.eval_rightMode s hmodes) (iha s henv hprec.1 hmodes hfourier)

/-- Full source state invariant preservation for the independent symbolic evaluator. -/
theorem eval_invariant {k r : Nat} {sizes : Fin r → Nat} {env out : ModeEnv r}
    {e : Expr sizes} (typed : Typed sizes env e out) (s : State k sizes)
    (henv : env.WellFormed k sizes) (hprec : e.Precise k) (hs : State.Invariant env s) :
    State.Invariant out (e.eval s) :=
  ⟨typed.eval_rightMode s hs.1,
    typed.eval_fourierConsistent s henv hprec hs.1 hs.2⟩

/-- The structural source inverse restores every symbolic value and scalar phase. -/
theorem eval_inverse {k r : Nat} {sizes : Fin r → Nat} {env out : ModeEnv r}
    {e : Expr sizes} (typed : Typed sizes env e out) (s : State k sizes)
    (henv : env.WellFormed k sizes) (hprec : e.Precise k) (hs : State.Invariant env s) :
    e.inverse.eval (e.eval s) = s := by
  induction typed generalizing s with
  | skip => rfl
  | x => exact Expr.eval_x_x _ s
  | rz => exact Expr.eval_rrz_rz _ _ s
  | rrz => exact Expr.eval_rz_rrz _ _ s
  | sr => exact Expr.eval_srr_sr _ _ s
  | srr => exact Expr.eval_sr_srr _ _ s
  | lshift => exact Expr.eval_rshift_lshift _ s
  | rshift => exact Expr.eval_lshift_rshift _ s
  | rev => exact Expr.eval_rev_rev _ s
  | @qft env reg b hm hb =>
    exact State.turnRqft_turnQft s reg hprec hb
      (fun i => State.rightMode_nor hs.1 ⟨reg, i⟩ hm)
  | @rqft env reg b hm hb =>
    obtain ⟨bits, hbits⟩ := hs.2 reg b hm
    exact State.turnQft_turnRqft s reg hprec hb
      (fun i => State.rightMode_phi hs.1 ⟨reg, i⟩ hm) bits hbits
  | @cu env control body hm hf hn ht ih =>
    have hcontrol : (body.eval s control).bit = (s control).bit :=
      congrArg Val.bit (body.eval_fresh s control hf)
    cases hb : (s control).bit
    · simp [Expr.inverse, Expr.eval, hb]
    · simpa [Expr.inverse, Expr.eval, hb, hcontrol] using ih s henv hprec hs
  | @seq env middle out a b ha hb iha ihb =>
    change a.inverse.eval (b.inverse.eval (b.eval (a.eval s))) = s
    rw [ihb (a.eval s) (ha.output_wellFormed henv hprec.1) hprec.2
      (ha.eval_invariant s henv hprec.1 hs)]
    exact iha s henv hprec.1 hs

end Typed
end VQO.OQASM
