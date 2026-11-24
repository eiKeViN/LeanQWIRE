/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VQO.RZArith.ConstantStructural
public import VQO.RZArith.Modular
public import VQO.OQASM.InverseTyping

/-! # Structural and actual-native contracts for literal modular addition -/

@[expose] public section
namespace VQO.RZArith
open OQASM
set_option backward.isDefEq.respectTransparency false

variable {k r : Nat} {sizes : Fin r → Nat}

theorem qft_cu_fresh (x : Fin r) (c p : Pos sizes) (hn : 0 < sizes x)
    (hpx : p.1 ≠ x) (hpc : p ≠ c) : p ∉ (qft_cu x c hn).support := by
  simp [qft_cu, Expr.support, Expr.register, hpx, hpc]

theorem qft_acu_fresh (x : Fin r) (c p : Pos sizes) (hn : 0 < sizes x)
    (hpx : p.1 ≠ x) (hpc : p ≠ c) : p ∉ (qft_acu x c hn).support := by
  simp [qft_acu, Expr.support, Expr.register, hpx, hpc]

private theorem normal_controls (env : ModeEnv r) (x : Fin r) (c : Pos sizes)
    (hn : 0 < sizes x) (hflag : env c.1 = .nor) (hc : c.1 ≠ x) :
    Typed sizes (Function.update env x .nor) (.cu ⟨x, ⟨0, hn⟩⟩ (.x c))
      (Function.update env x .nor) := by
  have hne : (⟨x, ⟨0, hn⟩⟩ : Pos sizes) ≠ c :=
    fun h => hc (congrArg Sigma.fst h).symm
  exact .cu (by simp) (by simpa [Expr.support] using hne) rfl
    (.x (by simpa [hc] using hflag))

theorem qft_cu_well_typed (env : ModeEnv r) (x : Fin r) (c : Pos sizes)
    (hn : 0 < sizes x) (hx : env x = .phi (sizes x)) (hflag : env c.1 = .nor)
    (hc : c.1 ≠ x) : Typed sizes env (qft_cu x c hn) env := by
  have hrestore : Function.update (Function.update env x .nor) x (.phi (sizes x)) = env := by
    funext z; by_cases hz : z = x <;> simp [hz, hx]
  have hq : Typed sizes (Function.update env x .nor) (.qft x (sizes x))
      (Function.update (Function.update env x .nor) x (.phi (sizes x))) :=
    .qft (by simp) (le_refl _)
  rw [hrestore] at hq
  exact .seq (.seq (.rqft hx (le_refl _)) (normal_controls env x c hn hflag hc)) hq

theorem qft_acu_well_typed (env : ModeEnv r) (x : Fin r) (c : Pos sizes)
    (hn : 0 < sizes x) (hx : env x = .phi (sizes x)) (hflag : env c.1 = .nor)
    (hc : c.1 ≠ x) : Typed sizes env (qft_acu x c hn) env := by
  have hrestore : Function.update (Function.update env x .nor) x (.phi (sizes x)) = env := by
    funext z; by_cases hz : z = x <;> simp [hz, hx]
  have hq : Typed sizes (Function.update env x .nor) (.qft x (sizes x))
      (Function.update (Function.update env x .nor) x (.phi (sizes x))) :=
    .qft (by simp) (le_refl _)
  rw [hrestore] at hq
  exact .seq (.seq (.rqft hx (le_refl _))
    (.seq (.seq (.x (by simp)) (normal_controls env x c hn hflag hc)) (.x (by simp)))) hq

theorem mod_adder_well_typed (env : ModeEnv r) (x : Fin r) (c : Pos sizes)
    (A M : Nat → Bool) (hn : 0 < sizes x) (hx : env x = .phi (sizes x))
    (hflag : env c.1 = .nor) (hc : c.1 ≠ x) :
    Typed sizes env (mod_adder x c A M hn) env := by
  have hs := rz_sub_well_typed (sizes := sizes) env x (sizes x) A hx
  exact .seq (.seq (.seq (.seq (rz_adder_well_typed env x (sizes x) A hx)
    (rz_sub_well_typed env x (sizes x) M hx)) (qft_cu_well_typed env x c hn hx hflag hc))
      (one_cu_adder_well_typed env x (sizes x) c M hx hflag hc))
    (.seq (.seq hs (qft_acu_well_typed env x c hn hx hflag hc)) hs.inverse)

theorem mod_adder_wellFormed (x : Fin r) (c : Pos sizes) (A M : Nat → Bool)
    (hn : 0 < sizes x) : (mod_adder x c A M hn).WellFormed := by
  have ha := rz_adder'_wellFormed x (sizes x) (sizes x) A (le_refl _) (le_refl _)
  have hsA := rz_sub'_wellFormed x (sizes x) (sizes x) A (le_refl _) (le_refl _)
  have hsM := rz_sub'_wellFormed x (sizes x) (sizes x) M (le_refl _) (le_refl _)
  have haM := rz_adder'_wellFormed x (sizes x) (sizes x) M (le_refl _) (le_refl _)
  exact ⟨⟨⟨⟨ha, hsM⟩, qft_cu_wellFormed x c hn⟩, haM⟩,
    ⟨⟨hsA, qft_acu_wellFormed x c hn⟩, (Expr.wellFormed_inverse _).mpr hsA⟩⟩

theorem mod_adder_precise (x : Fin r) (c : Pos sizes) (A M : Nat → Bool)
    (hn : 0 < sizes x) (hk : sizes x < k) : (mod_adder x c A M hn).Precise k := by
  have ha := rz_adder'_precise (sizes := sizes) x (sizes x) (sizes x) A (le_refl _) hk
  have hsA := rz_sub'_precise (sizes := sizes) x (sizes x) (sizes x) A (le_refl _) hk
  have hsM := rz_sub'_precise (sizes := sizes) x (sizes x) (sizes x) M (le_refl _) hk
  have haM := rz_adder'_precise (sizes := sizes) x (sizes x) (sizes x) M (le_refl _) hk
  exact ⟨⟨⟨⟨ha, hsM⟩, qft_cu_precise x c hn hk⟩, haM⟩,
    ⟨⟨hsA, qft_acu_precise x c hn hk⟩, (Expr.precise_inverse _).mpr hsA⟩⟩

@[simp] theorem mod_adder_neutral (x : Fin r) (c : Pos sizes) (A M : Nat → Bool)
    (hn : 0 < sizes x) : (mod_adder x c A M hn).Neutral := by
  have ha : (rz_adder (sizes := sizes) x (sizes x) A).positionPerm = Equiv.refl _ :=
    rz_adder'_neutral x (sizes x) (sizes x) A
  have hm : (rz_sub (sizes := sizes) x (sizes x) M).positionPerm = Equiv.refl _ :=
    rz_sub'_neutral x (sizes x) (sizes x) M
  have hsA : (rz_sub (sizes := sizes) x (sizes x) A).positionPerm = Equiv.refl _ :=
    rz_sub'_neutral x (sizes x) (sizes x) A
  simp [Expr.Neutral, mod_adder, mod_adder_half, clean_hbit, one_cu_adder,
    Expr.positionPerm, Expr.positionPerm_inverse, qft_cu, qft_acu, ha, hm, hsA]

theorem mod_adder_fresh (x : Fin r) (c p : Pos sizes) (A M : Nat → Bool)
    (hn : 0 < sizes x) (hpx : p.1 ≠ x) (hpc : p ≠ c) :
    p ∉ (mod_adder x c A M hn).support := by
  have ha := rz_adder'_fresh x (sizes x) (sizes x) A p hpx
  have hma := rz_adder'_fresh x (sizes x) (sizes x) M p hpx
  have hs := rz_sub'_fresh x (sizes x) (sizes x) A p hpx
  have hm := rz_sub'_fresh x (sizes x) (sizes x) M p hpx
  simp [mod_adder, mod_adder_half, clean_hbit, one_cu_adder, Expr.support,
    Expr.support_inverse, rz_adder, rz_sub, ha, hma, hs, hm,
    qft_cu_fresh x c p hn hpx hpc, qft_acu_fresh x c p hn hpx hpc, hpc]

/-- The actual native gate list implements the reduced modular sum with its
flag restored. Exact vector equality includes scalar phase and every spectator. -/
theorem mod_adder_compile_sound (env : ModeEnv r) (x : Fin r) (c : Pos sizes)
    (a b m : Nat) (hn : 0 < sizes x) (hx : env x = .phi (sizes x))
    (hflag : env c.1 = .nor) (hc : c.1 ≠ x) (hk : sizes x < k)
    (henv : env.WellFormed k sizes) (s : State k sizes) (hs : State.Invariant env s)
    (hw : PhiWord s x (BitVec.ofNat (sizes x) b))
    (phase : Phase k) (hclean : s c = .nor false phase)
    (hm : m < 2 ^ (sizes x - 1)) (ha : a < m) (hb : b < m) (L : Layout sizes) :
    let ht := mod_adder_well_typed env x c (fun i => a.testBit i) (fun i => m.testBit i) hn hx hflag hc
    let wf := mod_adder_wellFormed x c (fun i => a.testBit i) (fun i => m.testBit i) hn
    (ht.compile wf L).gates.realize.matrix.val.mulVec (State.denote L s) =
      State.denote (ht.compile wf L).layoutOut
        (putPhi s x (BitVec.ofNat (sizes x) ((a+b)%m))) := by
  dsimp only
  rw [Typed.compile_sound _ _ (mod_adder_precise x c _ _ hn hk) henv s hs L]
  congr 1
  conv_lhs => rw [← putPhi_eq_self hw]
  rw [mod_adder_sem s x c a b m hn hc hk phase hclean hm ha hb]

end VQO.RZArith
