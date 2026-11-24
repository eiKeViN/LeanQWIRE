/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VQO.RZArith.Constant
public import VQO.OQASM.Correctness

/-! # Structural and native correctness of the source constant loops -/

@[expose] public section
namespace VQO.RZArith
open OQASM
set_option backward.isDefEq.respectTransparency false

variable {k r : Nat} {sizes : Fin r → Nat}

@[simp] theorem rz_adder'_neutral (x : Fin r) (n size : Nat) (M : Nat → Bool) :
    (rz_adder' (sizes := sizes) x n size M).Neutral := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold Expr.Neutral at *
    cases hM : M n <;> simpa [hM, rz_adder', Expr.positionPerm] using ih

@[simp] theorem rz_sub'_neutral (x : Fin r) (n size : Nat) (M : Nat → Bool) :
    (rz_sub' (sizes := sizes) x n size M).Neutral := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold Expr.Neutral at *
    cases hM : M n <;> simpa [hM, rz_sub', Expr.positionPerm] using ih

theorem rz_adder'_fresh (x : Fin r) (n size : Nat) (M : Nat → Bool)
    (p : Pos sizes) (hp : p.1 ≠ x) : p ∉ (rz_adder' (sizes := sizes) x n size M).support := by
  induction n with
  | zero => simp [rz_adder', Expr.support]
  | succ n ih =>
    cases hM : M n <;> simp [hM, rz_adder', Expr.support, Expr.register, ih, hp]

theorem rz_sub'_fresh (x : Fin r) (n size : Nat) (M : Nat → Bool)
    (p : Pos sizes) (hp : p.1 ≠ x) : p ∉ (rz_sub' (sizes := sizes) x n size M).support := by
  induction n with
  | zero => simp [rz_sub', Expr.support]
  | succ n ih =>
    cases hM : M n <;> simp [hM, rz_sub', Expr.support, Expr.register, ih, hp]

theorem rz_adder'_well_typed (env : ModeEnv r) (x : Fin r) (n size : Nat)
    (M : Nat → Bool) (hn : n ≤ size) (hx : env x = .phi size) :
    Typed sizes env (rz_adder' (sizes := sizes) x n size M) env := by
  induction n with
  | zero => exact .skip env
  | succ n ih =>
    apply Typed.seq (ih (by omega))
    cases M n
    · exact .skip env
    · exact .sr hx (by omega)

theorem rz_sub'_well_typed (env : ModeEnv r) (x : Fin r) (n size : Nat)
    (M : Nat → Bool) (hn : n ≤ size) (hx : env x = .phi size) :
    Typed sizes env (rz_sub' (sizes := sizes) x n size M) env := by
  induction n with
  | zero => exact .skip env
  | succ n ih =>
    apply Typed.seq (ih (by omega))
    cases M n
    · exact .skip env
    · exact .srr hx (by omega)

theorem rz_adder'_wellFormed (x : Fin r) (n size : Nat) (M : Nat → Bool)
    (hn : n ≤ size) (hsize : size ≤ sizes x) :
    (rz_adder' (sizes := sizes) x n size M).WellFormed := by
  induction n with
  | zero => trivial
  | succ n ih =>
    refine ⟨ih (by omega), ?_⟩
    cases M n
    · trivial
    · dsimp [Expr.WellFormed]; omega

theorem rz_sub'_wellFormed (x : Fin r) (n size : Nat) (M : Nat → Bool)
    (hn : n ≤ size) (hsize : size ≤ sizes x) :
    (rz_sub' (sizes := sizes) x n size M).WellFormed := by
  induction n with
  | zero => trivial
  | succ n ih =>
    refine ⟨ih (by omega), ?_⟩
    cases M n
    · trivial
    · dsimp [Expr.WellFormed]; omega

theorem rz_adder'_precise (x : Fin r) (n size : Nat) (M : Nat → Bool)
    (hn : n ≤ size) (hk : size < k) :
    (rz_adder' (sizes := sizes) x n size M).Precise k := by
  induction n with
  | zero => trivial
  | succ n ih =>
    refine ⟨ih (by omega), ?_⟩
    cases M n
    · trivial
    · dsimp [Expr.Precise]; omega

theorem rz_sub'_precise (x : Fin r) (n size : Nat) (M : Nat → Bool)
    (hn : n ≤ size) (hk : size < k) :
    (rz_sub' (sizes := sizes) x n size M).Precise k := by
  induction n with
  | zero => trivial
  | succ n ih =>
    refine ⟨ih (by omega), ?_⟩
    cases M n
    · trivial
    · dsimp [Expr.Precise]; omega

theorem rz_adder_well_typed (env : ModeEnv r) (x : Fin r) (n : Nat)
    (M : Nat → Bool) (hx : env x = .phi n) :
    Typed sizes env (rz_adder x n M) env :=
  rz_adder'_well_typed env x n n M (le_refl _) hx

theorem rz_sub_well_typed (env : ModeEnv r) (x : Fin r) (n : Nat)
    (M : Nat → Bool) (hx : env x = .phi n) :
    Typed sizes env (rz_sub x n M) env :=
  rz_sub'_well_typed env x n n M (le_refl _) hx

theorem rz_adder_form_well_typed (env : ModeEnv r) (x : Fin r) (n : Nat)
    (M : Nat → Bool) (hx : env x = .nor) (hn : n ≤ sizes x) :
    Typed sizes env (rz_adder_form (sizes := sizes) x n M) env := by
  have hre : Function.update (Function.update env x (.phi n)) x .nor = env := by
    funext y
    by_cases h : y = x
    · subst y; simp [hx]
    · simp [h]
  have hr : Typed sizes (Function.update env x (.phi n)) (.rqft x n)
      (Function.update (Function.update env x (.phi n)) x .nor) :=
    .rqft (by simp) hn
  rw [hre] at hr
  exact .seq (.seq (.rev hx) (.qft hx hn))
    (.seq (rz_adder_well_typed _ _ _ _ (by simp)) (.seq hr (.rev hx)))

theorem rz_sub_right_well_typed (env : ModeEnv r) (x : Fin r) (n : Nat)
    (M : Nat → Bool) (hx : env x = .nor) (hn : n ≤ sizes x) :
    Typed sizes env (rz_sub_right (sizes := sizes) x n M) env := by
  have hre : Function.update (Function.update env x (.phi n)) x .nor = env := by
    funext y
    by_cases h : y = x
    · subst y; simp [hx]
    · simp [h]
  have hr : Typed sizes (Function.update env x (.phi n)) (.rqft x n)
      (Function.update (Function.update env x (.phi n)) x .nor) :=
    .rqft (by simp) hn
  rw [hre] at hr
  exact .seq (.seq (.rev hx) (.qft hx hn))
    (.seq (rz_sub_well_typed _ _ _ _ (by simp)) (.seq hr (.rev hx)))

theorem rz_adder_form_wellFormed (x : Fin r) (n : Nat) (M : Nat → Bool)
    (hn : n ≤ sizes x) (hpos : 0 < sizes x) :
    (rz_adder_form (sizes := sizes) x n M).WellFormed := by
  exact ⟨⟨hpos, hn, hpos⟩,
    rz_adder'_wellFormed x n n M (le_refl _) hn, ⟨hn, hpos⟩, hpos⟩

theorem rz_sub_right_wellFormed (x : Fin r) (n : Nat) (M : Nat → Bool)
    (hn : n ≤ sizes x) (hpos : 0 < sizes x) :
    (rz_sub_right (sizes := sizes) x n M).WellFormed := by
  exact ⟨⟨hpos, hn, hpos⟩,
    rz_sub'_wellFormed x n n M (le_refl _) hn, ⟨hn, hpos⟩, hpos⟩

theorem rz_adder_form_precise (x : Fin r) (n : Nat) (M : Nat → Bool)
    (hk : n < k) : (rz_adder_form (sizes := sizes) x n M).Precise k := by
  exact ⟨⟨trivial, hk⟩, rz_adder'_precise x n n M (le_refl _) hk, hk, trivial⟩

theorem rz_sub_right_precise (x : Fin r) (n : Nat) (M : Nat → Bool)
    (hk : n < k) : (rz_sub_right (sizes := sizes) x n M).Precise k := by
  exact ⟨⟨trivial, hk⟩, rz_sub'_precise x n n M (le_refl _) hk, hk, trivial⟩

/-- The compiled source wrapper adds the constant to an arbitrary normal word. -/
theorem rz_adder_form_compile_sound (env : ModeEnv r) (x : Fin r)
    (M : Nat → Bool) (hx : env x = .nor) (hpos : 0 < sizes x) (hk : sizes x < k)
    (henv : env.WellFormed k sizes) (s : State k sizes) (hs : State.Invariant env s)
    (w : BitVec (sizes x)) (hw : NormalWordLE s x w) (L : Layout sizes) :
    let ht := rz_adder_form_well_typed env x (sizes x) M hx (le_refl _)
    let wf := rz_adder_form_wellFormed x (sizes x) M (le_refl _) hpos
    (ht.compile wf L).gates.realize.matrix.val.mulVec (State.denote L s) =
      State.denote (ht.compile wf L).layoutOut
        (putNormalLE s x (w + constantWord (sizes x) M)) := by
  dsimp only
  rw [Typed.compile_sound _ _ (rz_adder_form_precise x (sizes x) M hk) henv s hs L]
  congr 1
  rw [← putNormalLE_eq_self hw, rz_adder_form_sem _ _ _ _ hk]
  simp only [putNormalLE, putNormalBE_putNormalBE]

/-- The compiled source wrapper subtracts the constant, including wraparound. -/
theorem rz_sub_right_compile_sound (env : ModeEnv r) (x : Fin r)
    (M : Nat → Bool) (hx : env x = .nor) (hpos : 0 < sizes x) (hk : sizes x < k)
    (henv : env.WellFormed k sizes) (s : State k sizes) (hs : State.Invariant env s)
    (w : BitVec (sizes x)) (hw : NormalWordLE s x w) (L : Layout sizes) :
    let ht := rz_sub_right_well_typed env x (sizes x) M hx (le_refl _)
    let wf := rz_sub_right_wellFormed x (sizes x) M (le_refl _) hpos
    (ht.compile wf L).gates.realize.matrix.val.mulVec (State.denote L s) =
      State.denote (ht.compile wf L).layoutOut
        (putNormalLE s x (w - constantWord (sizes x) M)) := by
  dsimp only
  rw [Typed.compile_sound _ _ (rz_sub_right_precise x (sizes x) M hk) henv s hs L]
  congr 1
  rw [← putNormalLE_eq_self hw, rz_sub_right_sem _ _ _ _ hk]
  simp only [putNormalLE, putNormalBE_putNormalBE]

theorem one_cu_adder_well_typed (env : ModeEnv r) (x : Fin r) (n : Nat)
    (c : Pos sizes) (M : Nat → Bool) (hx : env x = .phi n)
    (hc : env c.1 = .nor) (hfresh : c.1 ≠ x) :
    Typed sizes env (one_cu_adder x n c M) env :=
  .cu hc (rz_adder'_fresh x n n M c hfresh)
    (rz_adder'_neutral x n n M) (rz_adder_well_typed env x n M hx)

theorem one_cu_sub_well_typed (env : ModeEnv r) (x : Fin r) (n : Nat)
    (c : Pos sizes) (M : Nat → Bool) (hx : env x = .phi n)
    (hc : env c.1 = .nor) (hfresh : c.1 ≠ x) :
    Typed sizes env (one_cu_sub x n c M) env :=
  .cu hc (rz_sub'_fresh x n n M c hfresh)
    (rz_sub'_neutral x n n M) (rz_sub_well_typed env x n M hx)

/-- Exact compiled action on a Fourier word, with arithmetic in the conclusion. -/
theorem rz_adder_compile_sound (env : ModeEnv r) (x : Fin r)
    (M : Nat → Bool) (hx : env x = .phi (sizes x)) (hk : sizes x < k)
    (henv : env.WellFormed k sizes) (s : State k sizes) (hs : State.Invariant env s)
    (w : BitVec (sizes x)) (hw : PhiWord s x w) (L : Layout sizes) :
    let ht := rz_adder_well_typed env x (sizes x) M hx
    let wf := rz_adder'_wellFormed x (sizes x) (sizes x) M (le_refl _) (le_refl _)
    (ht.compile wf L).gates.realize.matrix.val.mulVec (State.denote L s) =
      State.denote (ht.compile wf L).layoutOut
        (putPhi s x (w + constantWord (sizes x) M)) := by
  dsimp only
  rw [Typed.compile_sound _ _ (rz_adder'_precise x (sizes x) (sizes x) M (le_refl _) hk)
    henv s hs L]
  congr 1
  exact rz_adder_correct hw M (Nat.le_of_lt hk)

theorem rz_sub_compile_sound (env : ModeEnv r) (x : Fin r)
    (M : Nat → Bool) (hx : env x = .phi (sizes x)) (hk : sizes x < k)
    (henv : env.WellFormed k sizes) (s : State k sizes) (hs : State.Invariant env s)
    (w : BitVec (sizes x)) (hw : PhiWord s x w) (L : Layout sizes) :
    let ht := rz_sub_well_typed env x (sizes x) M hx
    let wf := rz_sub'_wellFormed x (sizes x) (sizes x) M (le_refl _) (le_refl _)
    (ht.compile wf L).gates.realize.matrix.val.mulVec (State.denote L s) =
      State.denote (ht.compile wf L).layoutOut
        (putPhi s x (w - constantWord (sizes x) M)) := by
  dsimp only
  rw [Typed.compile_sound _ _ (rz_sub'_precise x (sizes x) (sizes x) M (le_refl _) hk)
    henv s hs L]
  congr 1
  exact rz_sub_correct hw M (Nat.le_of_lt hk)

end VQO.RZArith
