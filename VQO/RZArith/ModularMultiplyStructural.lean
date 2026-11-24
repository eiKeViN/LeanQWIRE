/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VQO.RZArith.ModularMultiply
public import VQO.RZArith.ModularStructural

/-! # Structural and native contracts for Fourier modular multiplication

The target, input word and flag occupy separate registers. The source loop,
normal half and literal compute/uncompute full construction are typed in their
actual mode environments; no arithmetic property is a typing premise.
-/

@[expose] public section
namespace VQO.RZArith
open OQASM
set_option backward.isDefEq.respectTransparency false

variable {k r : Nat} {sizes : Fin r → Nat}

theorem rz_modmult'_well_typed (env : ModeEnv r) (y x : Fin r) (c : Pos sizes)
    (A M : Nat) (hy : 0 < sizes y) (hwidth : sizes y = sizes x)
    (n : Nat) (hn : n ≤ sizes y) (hymode : env y = .phi (sizes y))
    (hxmode : env x = .nor) (hflag : env c.1 = .nor)
    (hxy : x ≠ y) (hcy : c.1 ≠ y) (hcx : c.1 ≠ x) :
    Typed sizes env (rz_modmult' y x c A M hy hwidth n hn) env := by
  induction n with
  | zero => exact .skip env
  | succ n ih =>
    apply Typed.seq (ih (by omega))
    apply Typed.cu hxmode
    · apply mod_adder_fresh _ _ _ _ _ hy hxy
      intro h
      exact hcx (congrArg Sigma.fst h).symm
    · exact mod_adder_neutral _ _ _ _ hy
    · exact mod_adder_well_typed env y c _ _ hy hymode hflag hcy

theorem rz_modmult'_wellFormed (y x : Fin r) (c : Pos sizes) (A M : Nat)
    (hy : 0 < sizes y) (hwidth : sizes y = sizes x) (n : Nat) (hn : n ≤ sizes y) :
    (rz_modmult' y x c A M hy hwidth n hn).WellFormed := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨ih (by omega), mod_adder_wellFormed y c _ _ hy⟩

theorem rz_modmult'_precise (y x : Fin r) (c : Pos sizes) (A M : Nat)
    (hy : 0 < sizes y) (hwidth : sizes y = sizes x) (n : Nat) (hn : n ≤ sizes y)
    (hk : sizes y < k) : (rz_modmult' y x c A M hy hwidth n hn).Precise k := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨ih (by omega), mod_adder_precise y c _ _ hy hk⟩

@[simp] theorem rz_modmult'_neutral (y x : Fin r) (c : Pos sizes) (A M : Nat)
    (hy : 0 < sizes y) (hwidth : sizes y = sizes x) (n : Nat) (hn : n ≤ sizes y) :
    (rz_modmult' y x c A M hy hwidth n hn).Neutral := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simpa only [Expr.Neutral, rz_modmult', Expr.positionPerm, Equiv.refl_trans] using ih (by omega)

theorem rz_modmult'_fresh (y x : Fin r) (c p : Pos sizes) (A M : Nat)
    (hy : 0 < sizes y) (hwidth : sizes y = sizes x) (n : Nat) (hn : n ≤ sizes y)
    (hpy : p.1 ≠ y) (hpx : p.1 ≠ x) (hpc : p ≠ c) :
    p ∉ (rz_modmult' y x c A M hy hwidth n hn).support := by
  induction n with
  | zero => simp [rz_modmult', Expr.support]
  | succ n ih =>
    have hpctrl : p ≠ (⟨x, ⟨sizes y - (n + 1), by rw [← hwidth]; omega⟩⟩ : Pos sizes) :=
      fun h => hpx (congrArg Sigma.fst h)
    simpa only [rz_modmult', Expr.support, Finset.mem_union, Finset.mem_insert,
      not_or] using ⟨ih (by omega), hpctrl, mod_adder_fresh y c p _ _ hy hpy hpc⟩

theorem rz_modmult_half_well_typed (env : ModeEnv r) (y x : Fin r) (c : Pos sizes)
    (A M : Nat) (hy : 0 < sizes y) (hwidth : sizes y = sizes x)
    (hymode : env y = .nor) (hxmode : env x = .nor) (hflag : env c.1 = .nor)
    (hxy : x ≠ y) (hcy : c.1 ≠ y) (hcx : c.1 ≠ x) :
    Typed sizes env (rz_modmult_half y x c A M hy hwidth) env := by
  have hrestore : Function.update (Function.update env y (.phi (sizes y))) y .nor = env := by
    funext z
    by_cases hz : z = y <;> simp [hz, hymode]
  have hr : Typed sizes (Function.update env y (.phi (sizes y))) (.rqft y (sizes y))
      (Function.update (Function.update env y (.phi (sizes y))) y .nor) :=
    .rqft (by simp) (le_refl _)
  rw [hrestore] at hr
  exact .seq (.seq (.qft hymode (le_refl _))
    (rz_modmult'_well_typed _ y x c A M hy hwidth (sizes y) (le_refl _)
      (by simp) (by simpa [hxy] using hxmode) (by simpa [hcy] using hflag)
      hxy hcy hcx)) hr

theorem rz_modmult_half_wellFormed (y x : Fin r) (c : Pos sizes) (A M : Nat)
    (hy : 0 < sizes y) (hwidth : sizes y = sizes x) :
    (rz_modmult_half y x c A M hy hwidth).WellFormed :=
  ⟨⟨⟨le_refl _, hy⟩, rz_modmult'_wellFormed y x c A M hy hwidth (sizes y) (le_refl _)⟩,
    ⟨le_refl _, hy⟩⟩

theorem rz_modmult_half_precise (y x : Fin r) (c : Pos sizes) (A M : Nat)
    (hy : 0 < sizes y) (hwidth : sizes y = sizes x) (hk : sizes y < k) :
    (rz_modmult_half y x c A M hy hwidth).Precise k :=
  ⟨⟨hk, rz_modmult'_precise y x c A M hy hwidth (sizes y) (le_refl _) hk⟩, hk⟩

@[simp] theorem rz_modmult_half_neutral (y x : Fin r) (c : Pos sizes) (A M : Nat)
    (hy : 0 < sizes y) (hwidth : sizes y = sizes x) :
    (rz_modmult_half y x c A M hy hwidth).Neutral := by
  have hn := rz_modmult'_neutral y x c A M hy hwidth (sizes y) (le_refl _)
  simpa only [Expr.Neutral, rz_modmult_half, Expr.positionPerm, Equiv.refl_trans,
    Equiv.trans_refl] using hn

theorem rz_modmult_half_fresh (y x : Fin r) (c p : Pos sizes) (A M : Nat)
    (hy : 0 < sizes y) (hwidth : sizes y = sizes x)
    (hpy : p.1 ≠ y) (hpx : p.1 ≠ x) (hpc : p ≠ c) :
    p ∉ (rz_modmult_half y x c A M hy hwidth).support := by
  have hp := rz_modmult'_fresh y x c p A M hy hwidth (sizes y) (le_refl _) hpy hpx hpc
  simpa [rz_modmult_half, Expr.support, Expr.register, hpy] using hp

theorem rz_modmult_full_well_typed (env : ModeEnv r) (y x : Fin r) (c : Pos sizes)
    (A Ainv M : Nat) (hy : 0 < sizes y) (hwidth : sizes y = sizes x)
    (hymode : env y = .nor) (hxmode : env x = .nor) (hflag : env c.1 = .nor)
    (hxy : x ≠ y) (hcy : c.1 ≠ y) (hcx : c.1 ≠ x) :
    Typed sizes env (rz_modmult_full y x c A Ainv M hy hwidth) env :=
  .seq (rz_modmult_half_well_typed env y x c A M hy hwidth hymode hxmode hflag hxy hcy hcx)
    (rz_modmult_half_well_typed env x y c Ainv M (by omega) hwidth.symm
      hxmode hymode hflag (Ne.symm hxy) hcx hcy).inverse

theorem rz_modmult_full_wellFormed (y x : Fin r) (c : Pos sizes) (A Ainv M : Nat)
    (hy : 0 < sizes y) (hwidth : sizes y = sizes x) :
    (rz_modmult_full y x c A Ainv M hy hwidth).WellFormed :=
  ⟨rz_modmult_half_wellFormed y x c A M hy hwidth,
    (Expr.wellFormed_inverse _).mpr (rz_modmult_half_wellFormed x y c Ainv M (by omega) hwidth.symm)⟩

theorem rz_modmult_full_precise (y x : Fin r) (c : Pos sizes) (A Ainv M : Nat)
    (hy : 0 < sizes y) (hwidth : sizes y = sizes x) (hk : sizes y < k) :
    (rz_modmult_full y x c A Ainv M hy hwidth).Precise k :=
  ⟨rz_modmult_half_precise y x c A M hy hwidth hk,
    (Expr.precise_inverse _).mpr (rz_modmult_half_precise x y c Ainv M (by omega) hwidth.symm (by omega))⟩

@[simp] theorem rz_modmult_full_neutral (y x : Fin r) (c : Pos sizes) (A Ainv M : Nat)
    (hy : 0 < sizes y) (hwidth : sizes y = sizes x) :
    (rz_modmult_full y x c A Ainv M hy hwidth).Neutral := by
  have hf := rz_modmult_half_neutral y x c A M hy hwidth
  have hb := rz_modmult_half_neutral x y c Ainv M (by omega) hwidth.symm
  simp only [Expr.Neutral] at hf hb ⊢
  simp only [rz_modmult_full, Expr.positionPerm, Expr.positionPerm_inverse, hf, hb]
  rfl

theorem rz_modmult_full_fresh (y x : Fin r) (c p : Pos sizes) (A Ainv M : Nat)
    (hy : 0 < sizes y) (hwidth : sizes y = sizes x)
    (hpy : p.1 ≠ y) (hpx : p.1 ≠ x) (hpc : p ≠ c) :
    p ∉ (rz_modmult_full y x c A Ainv M hy hwidth).support := by
  have hf := rz_modmult_half_fresh y x c p A M hy hwidth hpy hpx hpc
  have hb := rz_modmult_half_fresh x y c p Ainv M (by omega) hwidth.symm hpx hpy hpc
  simpa only [rz_modmult_full, Expr.support, Expr.support_inverse, Finset.mem_union, not_or]
    using And.intro hf hb

/-- The full source theorem discharges typing and precision from register modes
and separation, retaining only the checked arithmetic inverse congruence. -/
theorem rz_modmult_full_correct (s : State k sizes) (env : ModeEnv r)
    (y x : Fin r) (c : Pos sizes) (A Ainv M X : Nat)
    (hy : 0 < sizes y) (hwidth : sizes y = sizes x) (hxy : x ≠ y)
    (hcy : c.1 ≠ y) (hcx : c.1 ≠ x) (hk : sizes y < k)
    (phase : Phase k) (hflag : s c = .nor false phase)
    (hM : M < 2 ^ (sizes y - 1)) (hX : X < M) (hinv : A * Ainv % M = 1)
    (hxin : NormalWordBE s x (BitVec.ofNat (sizes x) X))
    (hyin : NormalWordBE s y 0)
    (hxmode : env x = .nor) (hymode : env y = .nor) (hflagmode : env c.1 = .nor)
    (henv : env.WellFormed k sizes) (hs : State.Invariant env s) :
    (rz_modmult_full y x c A Ainv M hy hwidth).eval s =
      putNormalBE (putNormalBE s x 0) y (BitVec.ofNat (sizes y) ((A * X) % M)) :=
  rz_modmult_full_sem s env y x c A Ainv M X hy hwidth hxy hcy hcx hk phase hflag
    hM hX hinv hxin hyin hxmode hymode henv hs
    (rz_modmult_half_well_typed env x y c Ainv M (by omega) hwidth.symm
      hxmode hymode hflagmode (Ne.symm hxy) hcx hcy)
    (rz_modmult_half_precise x y c Ainv M (by omega) hwidth.symm (by omega))

/-- The emitted native gate list computes the checked modular product in the
initially zero target and clears the source word, with exact scalar phase. -/
theorem rz_modmult_full_compile_sound (s : State k sizes) (env : ModeEnv r)
    (y x : Fin r) (c : Pos sizes) (A Ainv M X : Nat)
    (hy : 0 < sizes y) (hwidth : sizes y = sizes x) (hxy : x ≠ y)
    (hcy : c.1 ≠ y) (hcx : c.1 ≠ x) (hk : sizes y < k)
    (phase : Phase k) (hflag : s c = .nor false phase)
    (hM : M < 2 ^ (sizes y - 1)) (hX : X < M) (hinv : A * Ainv % M = 1)
    (hxin : NormalWordBE s x (BitVec.ofNat (sizes x) X))
    (hyin : NormalWordBE s y 0)
    (hxmode : env x = .nor) (hymode : env y = .nor) (hflagmode : env c.1 = .nor)
    (henv : env.WellFormed k sizes) (hs : State.Invariant env s) (L : Layout sizes) :
    let ht := rz_modmult_full_well_typed env y x c A Ainv M hy hwidth
      hymode hxmode hflagmode hxy hcy hcx
    let wf := rz_modmult_full_wellFormed y x c A Ainv M hy hwidth
    (ht.compile wf L).gates.realize.matrix.val.mulVec (State.denote L s) =
      State.denote (ht.compile wf L).layoutOut
        (putNormalBE (putNormalBE s x 0) y (BitVec.ofNat (sizes y) ((A * X) % M))) := by
  dsimp only
  rw [Typed.compile_sound _ _ (rz_modmult_full_precise y x c A Ainv M hy hwidth hk)
    henv s hs L]
  congr 1
  exact rz_modmult_full_correct s env y x c A Ainv M X hy hwidth hxy hcy hcx hk
    phase hflag hM hX hinv hxin hyin hxmode hymode hflagmode henv hs

end VQO.RZArith
