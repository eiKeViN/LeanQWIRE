/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VQO.PQASM.Typing
public import VQO.OQASM.InvariantPreservation

/-! # Preservation of the extended source state invariant -/

@[expose] public section
namespace VQO.PQASM
open OQASM (Val Phase qftPhase)
set_option backward.isDefEq.respectTransparency false

namespace OQTyped

/-- Every embedded source operation preserves the declared local shapes. -/
theorem eval_rightMode {k r : Nat} {sizes : Fin r → Nat} {env out : ModeEnv r}
    {e : OQASM.Expr sizes} (typed : OQTyped sizes env e out) (s : State k sizes)
    (hs : State.RightMode env s) : State.RightMode out (e.eval s) := by
  induction typed generalizing s with
  | skip => exact hs
  | @x env target hm =>
    intro p
    by_cases hp : p = target
    · subst p; simpa [OQASM.Expr.eval] using hs target
    · simpa [OQASM.Expr.eval, Function.update_of_ne hp] using hs p
  | @rz env q target hm =>
    intro p
    by_cases hp : p = target
    · subst p; simpa [OQASM.Expr.eval] using hs target
    · simpa [OQASM.Expr.eval, Function.update_of_ne hp] using hs p
  | @rrz env q target hm =>
    intro p
    by_cases hp : p = target
    · subst p; simpa [OQASM.Expr.eval] using hs target
    · simpa [OQASM.Expr.eval, Function.update_of_ne hp] using hs p
  | @sr env q reg b hm hb =>
    intro p
    by_cases hp : p.1 = reg ∧ p.2.val ≤ q <;>
      simpa [OQASM.Expr.eval, hp] using hs p
  | @srr env q reg b hm hb =>
    intro p
    by_cases hp : p.1 = reg ∧ p.2.val ≤ q <;>
      simpa [OQASM.Expr.eval, hp] using hs p
  | @lshift env reg hm =>
    rintro ⟨y, i⟩
    by_cases h : y = reg
    · subst y
      simpa [OQASM.Expr.eval, OQASM.State.permute, OQASM.Layout.leftPositions,
        hm, Mode.isNorAt] using hs ⟨reg, (finRotate (sizes reg)).symm i⟩
    · simpa [OQASM.Expr.eval, OQASM.State.permute, OQASM.Layout.leftPositions,
        OQASM.Layout.onRegister_other, h] using hs ⟨y, i⟩
  | @rshift env reg hm =>
    rintro ⟨y, i⟩
    by_cases h : y = reg
    · subst y
      simpa [OQASM.Expr.eval, OQASM.State.permute, OQASM.Layout.rightPositions,
        hm, Mode.isNorAt] using hs ⟨reg, finRotate (sizes reg) i⟩
    · simpa [OQASM.Expr.eval, OQASM.State.permute, OQASM.Layout.rightPositions,
        OQASM.Layout.onRegister_other, h] using hs ⟨y, i⟩
  | @rev env reg hm =>
    rintro ⟨y, i⟩
    by_cases h : y = reg
    · subst y
      simpa [OQASM.Expr.eval, OQASM.State.permute, OQASM.Layout.reversePositions,
        hm, Mode.isNorAt] using hs ⟨reg, Fin.revPerm i⟩
    · simpa [OQASM.Expr.eval, OQASM.State.permute, OQASM.Layout.reversePositions,
        OQASM.Layout.onRegister_other, h] using hs ⟨y, i⟩
  | @qft env reg b hm hb =>
    rintro ⟨y, i⟩
    by_cases h : y = reg
    · subst y
      obtain ⟨bit, phase, hv⟩ := State.rightMode_nor hs ⟨reg, i⟩ (by simp [hm, Mode.isNorAt])
      simp only [OQASM.Expr.eval, OQASM.State.turnQft, OQASM.State.updateRegister_same,
        Function.update_self, Mode.isNorAt]
      by_cases hi : i.val < b <;> simp [hi, hv, OQASM.State.hadamard, Val.isNor]
    · simpa [OQASM.Expr.eval, OQASM.State.turnQft, h, Function.update_of_ne h] using hs ⟨y, i⟩
  | @rqft env reg b hm hb =>
    rintro ⟨y, i⟩
    by_cases h : y = reg
    · subst y
      obtain ⟨phase, relative, hv⟩ := State.rightMode_phi hs ⟨reg, i⟩ (by simp [hm, Mode.isNorAt])
      simp only [OQASM.Expr.eval, OQASM.State.turnRqft, OQASM.State.updateRegister_same,
        Function.update_self, Mode.isNorAt]
      by_cases hi : i.val < b <;> simp [hi, hv, OQASM.State.hadamard, Val.isNor]
    · simpa [OQASM.Expr.eval, OQASM.State.turnRqft, h, Function.update_of_ne h] using hs ⟨y, i⟩
  | @cu env control body hm hf hn ht ih =>
    cases hb : (s control).bit <;> simp only [OQASM.Expr.eval, hb, Bool.false_eq_true, ↓reduceIte]
    · exact hs
    · exact ih s hs
  | seq ha hb iha ihb => exact ihb _ (iha s hs)

theorem output_wellFormed {k r : Nat} {sizes : Fin r → Nat} {env out : ModeEnv r}
    {e : OQASM.Expr sizes} (typed : OQTyped sizes env e out)
    (henv : env.WellFormed k sizes) (hprec : e.Precise k) :
    out.WellFormed k sizes := by
  induction typed with
  | skip | x | rz | rrz | sr | srr | lshift | rshift | rev | cu => exact henv
  | @qft env reg b hm hb =>
    constructor
    · intro y d hy
      by_cases h : y = reg
      · subst y
        simp only [Function.update_self, Mode.phi.injEq] at hy
        subst d
        exact ⟨hb, hprec⟩
      · rw [Function.update_of_ne h] at hy
        exact henv.1 y d hy
    · intro y d hy
      by_cases h : y = reg
      · subst y; simp at hy
      · rw [Function.update_of_ne h] at hy
        exact henv.2 y d hy
  | @rqft env reg b hm hb =>
    constructor
    · intro y d hy
      by_cases h : y = reg
      · subst y; simp at hy
      · rw [Function.update_of_ne h] at hy
        exact henv.1 y d hy
    · intro y d hy
      by_cases h : y = reg
      · subst y; simp at hy
      · rw [Function.update_of_ne h] at hy
        exact henv.2 y d hy
  | seq ha hb iha ihb => exact ihb (iha henv hprec.1) hprec.2

end OQTyped

namespace State

theorem FourierConsistent.eval_of_nor_support {k r : Nat} {sizes : Fin r → Nat}
    {env : ModeEnv r} {s : State k sizes} (h : FourierConsistent env s)
    (e : OQASM.Expr sizes) (he : ∀ p ∈ e.support, env p.1 = .nor) :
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
namespace OQTyped

/-- Fourier suffix uniformity and finite tails survive every typed source operation. -/
theorem eval_fourierConsistent {k r : Nat} {sizes : Fin r → Nat} {env out : ModeEnv r}
    {e : OQASM.Expr sizes} (typed : OQTyped sizes env e out) (s : State k sizes)
    (henv : env.WellFormed k sizes) (hprec : e.Precise k)
    (hmodes : State.RightMode env s) (hfourier : State.FourierConsistent env s) :
    State.FourierConsistent out (e.eval s) := by
  induction typed generalizing s with
  | skip => exact hfourier
  | @x env target hm =>
    apply hfourier.eval_of_nor_support
    intro p hp
    simp only [OQASM.Expr.support, Finset.mem_singleton] at hp
    subst p
    exact hm
  | @rz env q target hm =>
    apply hfourier.eval_of_nor_support
    intro p hp
    simp only [OQASM.Expr.support, Finset.mem_singleton] at hp
    subst p
    exact hm
  | @rrz env q target hm =>
    apply hfourier.eval_of_nor_support
    intro p hp
    simp only [OQASM.Expr.support, Finset.mem_singleton] at hp
    subst p
    exact hm
  | @lshift env reg hm =>
    apply hfourier.eval_of_nor_support
    intro p hp
    have he : p.1 = reg := by simpa [OQASM.Expr.support, OQASM.Expr.register] using hp
    rw [he]; exact hm
  | @rshift env reg hm =>
    apply hfourier.eval_of_nor_support
    intro p hp
    have he : p.1 = reg := by simpa [OQASM.Expr.support, OQASM.Expr.register] using hp
    rw [he]; exact hm
  | @rev env reg hm =>
    apply hfourier.eval_of_nor_support
    intro p hp
    have he : p.1 = reg := by simpa [OQASM.Expr.support, OQASM.Expr.register] using hp
    rw [he]; exact hm
  | @sr env q reg b hm hq =>
    intro y d hy
    by_cases hyr : y = reg
    · subst y
      have hdb : d = b := Mode.phi.inj (hy.symm.trans hm)
      subst d
      obtain ⟨bits, hbits⟩ := hfourier reg b hm
      have hb := henv.1 reg b hm
      refine ⟨OQASM.replacePrefix bits
        (OQASM.prefixWord bits hb.1 + BitVec.ofNat b (2 ^ (b - (q + 1)))), fun i => ?_⟩
      rw [OQASM.qftPhase_add_step bits hb.1 hb.2.le hq]
      obtain ⟨phase, relative, hv⟩ := State.rightMode_phi hmodes ⟨reg, i⟩ (by simp [hm, Mode.isNorAt])
      have hr := hbits i
      simp only [hv, Val.relative] at hr
      by_cases hiq : i.val ≤ q <;> simp [OQASM.Expr.eval, hiq, hv, Val.rotate, hr, Val.relative]
    · obtain ⟨bits, hbits⟩ := hfourier y d hy
      exact ⟨bits, fun i => by simpa [OQASM.Expr.eval, hyr] using hbits i⟩
  | @srr env q reg b hm hq =>
    intro y d hy
    by_cases hyr : y = reg
    · subst y
      have hdb : d = b := Mode.phi.inj (hy.symm.trans hm)
      subst d
      obtain ⟨bits, hbits⟩ := hfourier reg b hm
      have hb := henv.1 reg b hm
      refine ⟨OQASM.replacePrefix bits
        (OQASM.prefixWord bits hb.1 - BitVec.ofNat b (2 ^ (b - (q + 1)))), fun i => ?_⟩
      rw [OQASM.qftPhase_sub_step bits hb.1 hb.2.le hq]
      obtain ⟨phase, relative, hv⟩ := State.rightMode_phi hmodes ⟨reg, i⟩ (by simp [hm, Mode.isNorAt])
      have hr := hbits i
      simp only [hv, Val.relative] at hr
      by_cases hiq : i.val ≤ q <;> simp [OQASM.Expr.eval, hiq, hv, Val.unrotate, hr, Val.relative]
    · obtain ⟨bits, hbits⟩ := hfourier y d hy
      exact ⟨bits, fun i => by simpa [OQASM.Expr.eval, hyr] using hbits i⟩
  | @qft env reg b hm hb =>
    intro y d hy
    by_cases hyr : y = reg
    · subst y
      simp only [Function.update_self, Mode.phi.injEq] at hy
      subst d
      refine ⟨fun i => (s ⟨reg, i⟩).bit, fun i => ?_⟩
      obtain ⟨bit, phase, hv⟩ := State.rightMode_nor hmodes ⟨reg, i⟩ (by simp [hm, Mode.isNorAt])
      by_cases hi : i.val < b
      · simp [OQASM.Expr.eval, OQASM.State.turnQft, hi, hv, Val.relative]
      · simp [OQASM.Expr.eval, OQASM.State.turnQft, hi, hv, OQASM.State.hadamard, qftPhase,
          Val.relative, Val.bit]
    · rw [Function.update_of_ne hyr] at hy
      obtain ⟨bits, hbits⟩ := hfourier y d hy
      exact ⟨bits, fun i => by simpa [OQASM.Expr.eval, OQASM.State.turnQft, hyr] using hbits i⟩
  | @rqft env reg b hm hb =>
    intro y d hy
    have hyr : y ≠ reg := by intro h; subst y; simp at hy
    rw [Function.update_of_ne hyr] at hy
    obtain ⟨bits, hbits⟩ := hfourier y d hy
    exact ⟨bits, fun i => by simpa [OQASM.Expr.eval, OQASM.State.turnRqft, hyr] using hbits i⟩
  | @cu env control body hm hf hn ht ih =>
    cases hb : (s control).bit <;> simp only [OQASM.Expr.eval, hb, Bool.false_eq_true, ↓reduceIte]
    · exact hfourier
    · exact ih s henv hprec hmodes hfourier
  | seq ha hb iha ihb =>
    exact ihb _ (ha.output_wellFormed henv hprec.1) hprec.2
      (ha.eval_rightMode s hmodes) (iha s henv hprec.1 hmodes hfourier)

/-- Full source state invariant preservation for the independent symbolic evaluator. -/
theorem eval_invariant {k r : Nat} {sizes : Fin r → Nat} {env out : ModeEnv r}
    {e : OQASM.Expr sizes} (typed : OQTyped sizes env e out) (s : State k sizes)
    (henv : env.WellFormed k sizes) (hprec : e.Precise k) (hs : State.Invariant env s) :
    State.Invariant out (e.eval s) :=
  ⟨typed.eval_rightMode s hs.1,
    typed.eval_fourierConsistent s henv hprec hs.1 hs.2⟩

end OQTyped

namespace State

theorem hadamard_rightMode {k r : Nat} {sizes : Fin r → Nat} {env out : ModeEnv r}
    {s : State k sizes} (hs : RightMode env s) (p : Pos sizes)
    (hp : (env p.1).isNorAt p.2.val = true)
    (hout : (out p.1).isNorAt p.2.val = false)
    (hothers : ∀ q : Pos sizes, q ≠ p →
      (out q.1).isNorAt q.2.val = (env q.1).isNorAt q.2.val) :
    RightMode out (Function.update s p (OQASM.State.hadamard (s p))) := by
  intro q
  by_cases hq : q = p
  · subst q
    obtain ⟨bit, phase, hv⟩ := rightMode_nor hs p hp
    simp [hv, hout, OQASM.State.hadamard, Val.isNor]
  · rw [Function.update_of_ne hq, hothers q hq]
    exact hs q

end State

namespace Typed

theorem eval_rightMode {k r : Nat} {sizes : Fin r → Nat} {env out : ModeEnv r}
    {e : Expr sizes} (typed : Typed sizes env e out) (s : State k sizes)
    (hs : State.RightMode env s) : State.RightMode out (e.eval s) := by
  induction typed generalizing s with
  | oqasm h => exact h.eval_rightMode s hs
  | @rz_had env b p exponent hm =>
    intro q
    by_cases hq : q = p
    · subst q; simpa [Expr.eval, OQASM.Expr.eval] using hs _
    · simpa [Expr.eval, OQASM.Expr.eval, Function.update_of_ne hq] using hs q
  | @rrz_had env b p exponent hm =>
    intro q
    by_cases hq : q = p
    · subst q; simpa [Expr.eval, OQASM.Expr.eval] using hs _
    · simpa [Expr.eval, OQASM.Expr.eval, Function.update_of_ne hq] using hs q
  | @h_nor env p hm hi =>
    apply State.hadamard_rightMode hs p
    · simp [hm, Mode.isNorAt]
    · simp [hi, Mode.isNorAt]
    · intro q hq
      by_cases hr : q.1 = p.1
      · have hidx : q.2.val ≠ 0 := by
          intro he
          apply hq
          exact Sigma.ext hr ((Fin.heq_ext_iff (congrArg sizes hr)).mpr (he.trans hi.symm))
        simp [hr, hm, Mode.isNorAt, Nat.pos_of_ne_zero hidx]
      · simp [Function.update_of_ne hr]
  | @h_had env p b hm hi =>
    apply State.hadamard_rightMode hs p
    · simp [hm, hi, Mode.isNorAt]
    · simp [hi, Mode.isNorAt]
    · intro q hq
      by_cases hr : q.1 = p.1
      · have hidx : q.2.val ≠ b + 1 := by
          intro he
          apply hq
          exact Sigma.ext hr ((Fin.heq_ext_iff (congrArg sizes hr)).mpr (he.trans hi.symm))
        have hiff : b + 1 < q.2.val ↔ b < q.2.val := by omega
        simp [hr, hm, Mode.isNorAt, hiff]
      · simp [Function.update_of_ne hr]
  | seq ha hb iha ihb => exact ihb _ (iha s hs)

theorem output_wellFormed {k r : Nat} {sizes : Fin r → Nat} {env out : ModeEnv r}
    {e : Expr sizes} (typed : Typed sizes env e out)
    (henv : env.WellFormed k sizes) (hprec : e.Precise k) :
    out.WellFormed k sizes := by
  induction typed with
  | oqasm h => exact h.output_wellFormed henv hprec
  | rz_had | rrz_had => exact henv
  | @h_nor env p hm hi =>
    constructor
    · intro y d hy
      by_cases h : y = p.1
      · subst y; simp at hy
      · rw [Function.update_of_ne h] at hy
        exact henv.1 y d hy
    · intro y d hy
      by_cases h : y = p.1
      · subst y
        simp only [Function.update_self, Mode.had.injEq] at hy
        subst d
        exact hi ▸ p.2.isLt
      · rw [Function.update_of_ne h] at hy
        exact henv.2 y d hy
  | @h_had env p b hm hi =>
    constructor
    · intro y d hy
      by_cases h : y = p.1
      · subst y; simp at hy
      · rw [Function.update_of_ne h] at hy
        exact henv.1 y d hy
    · intro y d hy
      by_cases h : y = p.1
      · subst y
        simp only [Function.update_self, Mode.had.injEq] at hy
        subst d
        exact hi ▸ p.2.isLt
      · rw [Function.update_of_ne h] at hy
        exact henv.2 y d hy
  | seq ha hb iha ihb => exact ihb (iha henv hprec.1) hprec.2

theorem eval_fourierConsistent {k r : Nat} {sizes : Fin r → Nat} {env out : ModeEnv r}
    {e : Expr sizes} (typed : Typed sizes env e out) (s : State k sizes)
    (henv : env.WellFormed k sizes) (hprec : e.Precise k)
    (hmodes : State.RightMode env s) (hfourier : State.FourierConsistent env s) :
    State.FourierConsistent out (e.eval s) := by
  induction typed generalizing s with
  | oqasm h => exact h.eval_fourierConsistent s henv hprec hmodes hfourier
  | @rz_had env b p q hm =>
    intro y d hy
    have hyr : y ≠ p.1 := by intro h; subst y; rw [hm] at hy; cases hy
    obtain ⟨bits, hb⟩ := hfourier y d hy
    refine ⟨bits, fun i => ?_⟩
    have hne : (⟨y, i⟩ : Pos sizes) ≠ p := fun h => hyr (congrArg Sigma.fst h)
    simpa [Expr.eval, OQASM.Expr.eval, Function.update_of_ne hne] using hb i
  | @rrz_had env b p q hm =>
    intro y d hy
    have hyr : y ≠ p.1 := by intro h; subst y; rw [hm] at hy; cases hy
    obtain ⟨bits, hb⟩ := hfourier y d hy
    refine ⟨bits, fun i => ?_⟩
    have hne : (⟨y, i⟩ : Pos sizes) ≠ p := fun h => hyr (congrArg Sigma.fst h)
    simpa [Expr.eval, OQASM.Expr.eval, Function.update_of_ne hne] using hb i
  | @h_nor env p hm hi =>
    intro y d hy
    have hyr : y ≠ p.1 := by intro h; subst y; simp at hy
    rw [Function.update_of_ne hyr] at hy
    obtain ⟨bits, hb⟩ := hfourier y d hy
    refine ⟨bits, fun i => ?_⟩
    have hne : (⟨y, i⟩ : Pos sizes) ≠ p := fun h => hyr (congrArg Sigma.fst h)
    simpa [Expr.eval, Function.update_of_ne hne] using hb i
  | @h_had env p b hm hi =>
    intro y d hy
    have hyr : y ≠ p.1 := by intro h; subst y; simp at hy
    rw [Function.update_of_ne hyr] at hy
    obtain ⟨bits, hb⟩ := hfourier y d hy
    refine ⟨bits, fun i => ?_⟩
    have hne : (⟨y, i⟩ : Pos sizes) ≠ p := fun h => hyr (congrArg Sigma.fst h)
    simpa [Expr.eval, Function.update_of_ne hne] using hb i
  | seq ha hb iha ihb =>
    exact ihb _ (ha.output_wellFormed henv hprec.1) hprec.2
      (ha.eval_rightMode s hmodes) (iha s henv hprec.1 hmodes hfourier)

/-- The full Phi/Had source invariant is preserved by literal source typing. -/
theorem eval_invariant {k r : Nat} {sizes : Fin r → Nat} {env out : ModeEnv r}
    {e : Expr sizes} (typed : Typed sizes env e out) (s : State k sizes)
    (henv : env.WellFormed k sizes) (hprec : e.Precise k) (hs : State.Invariant env s) :
    State.Invariant out (e.eval s) :=
  ⟨typed.eval_rightMode s hs.1,
    typed.eval_fourierConsistent s henv hprec hs.1 hs.2⟩

end Typed
end VQO.PQASM
