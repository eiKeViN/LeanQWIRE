/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VQO.RZArith.Constant
public import VQO.OQASM.Correctness

/-! # Source variable Fourier addition and subtraction

The source visits the normal addend's little endian controls in descending
order. The target is a full big endian Fourier word; the normal wrappers
reverse only this target. The bounded construction omits an out-of-range
control, and every source correspondence theorem supplies the required bound.
Complete state equalities retain all control values and local scalar phases.
-/

@[expose] public section
namespace VQO.RZArith
open OQASM
set_option backward.isDefEq.respectTransparency false

variable {k r : Nat} {sizes : Fin r → Nat}

def rz_full_adder' (x : Fin r) : Nat → Nat → Fin r → Expr sizes
  | 0, _, _ => .skip
  | n + 1, size, y => .seq
      (if h : n < sizes y then .cu ⟨y, ⟨n, h⟩⟩ (.sr (size - (n + 1)) x) else .skip)
      (rz_full_adder' x n size y)

def rz_full_adder (x : Fin r) (n : Nat) (y : Fin r) : Expr sizes :=
  rz_full_adder' x n n y

def one_cu_full_adder (c : Pos sizes) (x : Fin r) (n : Nat) (y : Fin r) : Expr sizes :=
  .cu c (rz_full_adder x n y)

def rz_full_sub' (x : Fin r) : Nat → Nat → Fin r → Expr sizes
  | 0, _, _ => .skip
  | n + 1, size, y => .seq
      (if h : n < sizes y then .cu ⟨y, ⟨n, h⟩⟩ (.srr (size - (n + 1)) x) else .skip)
      (rz_full_sub' x n size y)

def rz_full_sub (x : Fin r) (n : Nat) (y : Fin r) : Expr sizes :=
  rz_full_sub' x n n y

def rz_full_adder_form (x : Fin r) (n : Nat) (y : Fin r) : Expr sizes :=
  .seq (.seq (.rev x) (.qft x n))
    (.seq (rz_full_adder x n y) (.seq (.rqft x n) (.rev x)))

def rz_full_sub_form (x : Fin r) (n : Nat) (y : Fin r) : Expr sizes :=
  .seq (.seq (.rev x) (.qft x n))
    (.seq (rz_full_sub x n y) (.seq (.rqft x n) (.rev x)))

@[simp] theorem normalWordLE_putPhi_ne (s : State k sizes) (x y : Fin r)
    (w : BitVec (sizes x)) (hy : y ≠ x) :
    normalWordLE (putPhi s x w) y = normalWordLE s y := by
  unfold normalWordLE normalWordBE
  congr 1
  congr 1
  funext i
  simp [hy]

@[simp] theorem normalWordLE_putNormalBE_ne (s : State k sizes) (x y : Fin r)
    (w : BitVec (sizes x)) (hy : y ≠ x) :
    normalWordLE (putNormalBE s x w) y = normalWordLE s y := by
  unfold normalWordLE normalWordBE
  congr 1
  congr 1
  funext i
  simp [hy]

@[simp] theorem normalWordLE_putNormalLE_ne (s : State k sizes) (x y : Fin r)
    (w : BitVec (sizes x)) (hy : y ≠ x) :
    normalWordLE (putNormalLE s x w) y = normalWordLE s y := by
  simp [putNormalLE, hy]

@[simp] theorem normalWordLE_eval_rev_ne (s : State k sizes) (x y : Fin r) (hy : y ≠ x) :
    normalWordLE ((Expr.rev x).eval s) y = normalWordLE s y := by
  unfold normalWordLE normalWordBE
  congr 1
  congr 1
  funext i
  simp [Expr.eval, State.permute, Layout.reversePositions, hy]

/-- The partial source loop adds exactly the low `n` normal-control bits. -/
theorem rz_full_adder'_sem (s : State k sizes) (x y : Fin r)
    (w : BitVec (sizes x)) (n : Nat) (hxy : x ≠ y) (hn : n ≤ sizes x)
    (hy : n ≤ sizes y) (hk : sizes x ≤ k) :
    (rz_full_adder' x n (sizes x) y).eval (putPhi s x w) =
      putPhi s x (w + BitVec.ofNat (sizes x)
        (constantValue n (fun i => (normalWordLE s y).getLsbD i))) := by
  induction n generalizing w with
  | zero => simp [rz_full_adder']
  | succ n ih =>
    have hny : n < sizes y := by omega
    have hbit : (putPhi s x w ⟨y, ⟨n, hny⟩⟩).bit =
        (normalWordLE s y).getLsbD n := by
      rw [putPhi_ne _ _ _ _ _ hxy.symm, normalWordLE_get s y ⟨n, hny⟩]
    rw [rz_full_adder', dite_eq_left hny, Expr.eval_seq]
    change (rz_full_adder' x n (sizes x) y).eval
      (if (putPhi s x w ⟨y, ⟨n, hny⟩⟩).bit then
        (Expr.sr (sizes x - (n + 1)) x).eval (putPhi s x w) else putPhi s x w) = _
    rw [hbit]
    cases hb : (normalWordLE s y).getLsbD n
    · simpa [hb, constantValue_succ] using ih w (by omega) (by omega)
    · simp only [ite_true]
      rw [eval_sr_putPhi _ _ _ _ (by omega) hk, ih _ (by omega) (by omega)]
      have he : sizes x - (sizes x - (n + 1) + 1) = n := by omega
      simp only [he, constantValue_succ, hb, ite_true, BitVec.ofNat_add]
      congr 1
      abel

/-- The partial source loop subtracts the same low control bits, modulo the target width. -/
theorem rz_full_sub'_sem (s : State k sizes) (x y : Fin r)
    (w : BitVec (sizes x)) (n : Nat) (hxy : x ≠ y) (hn : n ≤ sizes x)
    (hy : n ≤ sizes y) (hk : sizes x ≤ k) :
    (rz_full_sub' x n (sizes x) y).eval (putPhi s x w) =
      putPhi s x (w - BitVec.ofNat (sizes x)
        (constantValue n (fun i => (normalWordLE s y).getLsbD i))) := by
  induction n generalizing w with
  | zero => simp [rz_full_sub']
  | succ n ih =>
    have hny : n < sizes y := by omega
    have hbit : (putPhi s x w ⟨y, ⟨n, hny⟩⟩).bit =
        (normalWordLE s y).getLsbD n := by
      rw [putPhi_ne _ _ _ _ _ hxy.symm, normalWordLE_get s y ⟨n, hny⟩]
    rw [rz_full_sub', dite_eq_left hny, Expr.eval_seq]
    change (rz_full_sub' x n (sizes x) y).eval
      (if (putPhi s x w ⟨y, ⟨n, hny⟩⟩).bit then
        (Expr.srr (sizes x - (n + 1)) x).eval (putPhi s x w) else putPhi s x w) = _
    rw [hbit]
    cases hb : (normalWordLE s y).getLsbD n
    · simpa [hb, constantValue_succ] using ih w (by omega) (by omega)
    · simp only [ite_true]
      rw [eval_srr_putPhi _ _ _ _ (by omega) hk, ih _ (by omega) (by omega)]
      have he : sizes x - (sizes x - (n + 1) + 1) = n := by omega
      simp only [he, constantValue_succ, hb, ite_true, BitVec.ofNat_add]
      congr 1
      abel

theorem rz_full_adder_sem (s : State k sizes) (x y : Fin r)
    (w : BitVec (sizes x)) (hxy : x ≠ y) (hy : sizes x ≤ sizes y) (hk : sizes x ≤ k) :
    (rz_full_adder x (sizes x) y).eval (putPhi s x w) =
      putPhi s x (w + BitVec.ofNat (sizes x) (normalWordLE s y).toNat) := by
  have h := rz_full_adder'_sem s x y w (sizes x) hxy (le_refl _) hy hk
  change _ = putPhi s x (w + constantWord (sizes x)
    (fun i => (normalWordLE s y).getLsbD i)) at h
  simpa only [rz_full_adder, BitVec.getLsbD, constantWord_testBit] using h

theorem rz_full_sub_sem (s : State k sizes) (x y : Fin r)
    (w : BitVec (sizes x)) (hxy : x ≠ y) (hy : sizes x ≤ sizes y) (hk : sizes x ≤ k) :
    (rz_full_sub x (sizes x) y).eval (putPhi s x w) =
      putPhi s x (w - BitVec.ofNat (sizes x) (normalWordLE s y).toNat) := by
  have h := rz_full_sub'_sem s x y w (sizes x) hxy (le_refl _) hy hk
  change _ = putPhi s x (w - constantWord (sizes x)
    (fun i => (normalWordLE s y).getLsbD i)) at h
  simpa only [rz_full_sub, BitVec.getLsbD, constantWord_testBit] using h

/-- The source wrapper adds the normal addend without reversing its controls. -/
theorem rz_full_adder_form_sem (s : State k sizes) (x y : Fin r)
    (w : BitVec (sizes x)) (hxy : x ≠ y) (hy : sizes x ≤ sizes y) (hk : sizes x < k) :
    (rz_full_adder_form x (sizes x) y).eval (putNormalLE s x w) =
      putNormalLE s x (w + BitVec.ofNat (sizes x) (normalWordLE s y).toNat) := by
  change (Expr.rev x).eval (State.turnRqft
    ((rz_full_adder x (sizes x) y).eval (State.turnQft
      ((Expr.rev x).eval (putNormalLE s x w)) x (sizes x))) x (sizes x)) = _
  rw [eval_rev_putNormalLE, turnQft_putNormalBE,
    rz_full_adder_sem _ _ _ _ hxy hy (Nat.le_of_lt hk), turnRqft_putPhi _ _ _ hk,
    eval_rev_putNormalBE, Expr.eval_rev_rev, normalWordLE_eval_rev_ne s x y hxy.symm]
  rfl

theorem rz_full_sub_form_sem (s : State k sizes) (x y : Fin r)
    (w : BitVec (sizes x)) (hxy : x ≠ y) (hy : sizes x ≤ sizes y) (hk : sizes x < k) :
    (rz_full_sub_form x (sizes x) y).eval (putNormalLE s x w) =
      putNormalLE s x (w - BitVec.ofNat (sizes x) (normalWordLE s y).toNat) := by
  change (Expr.rev x).eval (State.turnRqft
    ((rz_full_sub x (sizes x) y).eval (State.turnQft
      ((Expr.rev x).eval (putNormalLE s x w)) x (sizes x))) x (sizes x)) = _
  rw [eval_rev_putNormalLE, turnQft_putNormalBE,
    rz_full_sub_sem _ _ _ _ hxy hy (Nat.le_of_lt hk), turnRqft_putPhi _ _ _ hk,
    eval_rev_putNormalBE, Expr.eval_rev_rev, normalWordLE_eval_rev_ne s x y hxy.symm]
  rfl

@[simp] theorem rz_full_adder'_neutral (x y : Fin r) (n size : Nat) :
    (rz_full_adder' (sizes := sizes) x n size y).Neutral := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold Expr.Neutral at *
    by_cases h : n < sizes y <;>
      simpa [rz_full_adder', h, Expr.positionPerm] using ih

@[simp] theorem rz_full_sub'_neutral (x y : Fin r) (n size : Nat) :
    (rz_full_sub' (sizes := sizes) x n size y).Neutral := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold Expr.Neutral at *
    by_cases h : n < sizes y <;>
      simpa [rz_full_sub', h, Expr.positionPerm] using ih

theorem rz_full_adder'_fresh (x y : Fin r) (n size : Nat) (p : Pos sizes)
    (hx : p.1 ≠ x) (hy : p.1 ≠ y) :
    p ∉ (rz_full_adder' (sizes := sizes) x n size y).support := by
  induction n with
  | zero => simp [rz_full_adder', Expr.support]
  | succ n ih =>
    by_cases h : n < sizes y
    · have hp : p ≠ ⟨y, ⟨n, h⟩⟩ := fun he => hy (congrArg Sigma.fst he)
      simp [rz_full_adder', h, Expr.support, Expr.register, hp, hx, ih]
    · simp [rz_full_adder', h, Expr.support, ih]

theorem rz_full_sub'_fresh (x y : Fin r) (n size : Nat) (p : Pos sizes)
    (hx : p.1 ≠ x) (hy : p.1 ≠ y) :
    p ∉ (rz_full_sub' (sizes := sizes) x n size y).support := by
  induction n with
  | zero => simp [rz_full_sub', Expr.support]
  | succ n ih =>
    by_cases h : n < sizes y
    · have hp : p ≠ ⟨y, ⟨n, h⟩⟩ := fun he => hy (congrArg Sigma.fst he)
      simp [rz_full_sub', h, Expr.support, Expr.register, hp, hx, ih]
    · simp [rz_full_sub', h, Expr.support, ih]

theorem rz_full_adder'_well_typed (env : ModeEnv r) (x y : Fin r) (n size : Nat)
    (hxy : x ≠ y) (hn : n ≤ size) (hx : env x = .phi size) (hy : env y = .nor) :
    Typed sizes env (rz_full_adder' (sizes := sizes) x n size y) env := by
  induction n with
  | zero => exact .skip env
  | succ n ih =>
    apply Typed.seq ?_ (ih (by omega))
    split
    · exact .cu hy (by simp [Expr.support, Expr.register, hxy.symm]) rfl
        (.sr hx (by omega))
    · exact .skip env

theorem rz_full_sub'_well_typed (env : ModeEnv r) (x y : Fin r) (n size : Nat)
    (hxy : x ≠ y) (hn : n ≤ size) (hx : env x = .phi size) (hy : env y = .nor) :
    Typed sizes env (rz_full_sub' (sizes := sizes) x n size y) env := by
  induction n with
  | zero => exact .skip env
  | succ n ih =>
    apply Typed.seq ?_ (ih (by omega))
    split
    · exact .cu hy (by simp [Expr.support, Expr.register, hxy.symm]) rfl
        (.srr hx (by omega))
    · exact .skip env

theorem rz_full_adder'_wellFormed (x y : Fin r) (n size : Nat)
    (hn : n ≤ size) (hs : size ≤ sizes x) :
    (rz_full_adder' (sizes := sizes) x n size y).WellFormed := by
  induction n with
  | zero => trivial
  | succ n ih =>
    refine ⟨?_, ih (by omega)⟩
    split
    · dsimp [Expr.WellFormed]; omega
    · trivial

theorem rz_full_sub'_wellFormed (x y : Fin r) (n size : Nat)
    (hn : n ≤ size) (hs : size ≤ sizes x) :
    (rz_full_sub' (sizes := sizes) x n size y).WellFormed := by
  induction n with
  | zero => trivial
  | succ n ih =>
    refine ⟨?_, ih (by omega)⟩
    split
    · dsimp [Expr.WellFormed]; omega
    · trivial

theorem rz_full_adder'_precise (x y : Fin r) (n size : Nat)
    (hn : n ≤ size) (hk : size < k) :
    (rz_full_adder' (sizes := sizes) x n size y).Precise k := by
  induction n with
  | zero => trivial
  | succ n ih =>
    refine ⟨?_, ih (by omega)⟩
    split
    · dsimp [Expr.Precise]; omega
    · trivial

theorem rz_full_sub'_precise (x y : Fin r) (n size : Nat)
    (hn : n ≤ size) (hk : size < k) :
    (rz_full_sub' (sizes := sizes) x n size y).Precise k := by
  induction n with
  | zero => trivial
  | succ n ih =>
    refine ⟨?_, ih (by omega)⟩
    split
    · dsimp [Expr.Precise]; omega
    · trivial

theorem rz_full_adder_well_typed (env : ModeEnv r) (x y : Fin r) (n : Nat)
    (hxy : x ≠ y) (hx : env x = .phi n) (hy : env y = .nor) :
    Typed sizes env (rz_full_adder (sizes := sizes) x n y) env :=
  rz_full_adder'_well_typed env x y n n hxy (le_refl _) hx hy

theorem rz_full_sub_well_typed (env : ModeEnv r) (x y : Fin r) (n : Nat)
    (hxy : x ≠ y) (hx : env x = .phi n) (hy : env y = .nor) :
    Typed sizes env (rz_full_sub (sizes := sizes) x n y) env :=
  rz_full_sub'_well_typed env x y n n hxy (le_refl _) hx hy

theorem rz_full_adder_form_well_typed (env : ModeEnv r) (x y : Fin r) (n : Nat)
    (hxy : x ≠ y) (hx : env x = .nor) (hy : env y = .nor) (hn : n ≤ sizes x) :
    Typed sizes env (rz_full_adder_form (sizes := sizes) x n y) env := by
  have hre : Function.update (Function.update env x (.phi n)) x .nor = env := by
    funext z
    by_cases h : z = x
    · subst z; simp [hx]
    · simp [h]
  have hr : Typed sizes (Function.update env x (.phi n)) (.rqft x n)
      (Function.update (Function.update env x (.phi n)) x .nor) :=
    .rqft (by simp) hn
  rw [hre] at hr
  exact .seq (.seq (.rev hx) (.qft hx hn))
    (.seq (rz_full_adder_well_typed _ _ _ _ hxy (by simp) (by simp [hxy.symm, hy]))
      (.seq hr (.rev hx)))

theorem rz_full_sub_form_well_typed (env : ModeEnv r) (x y : Fin r) (n : Nat)
    (hxy : x ≠ y) (hx : env x = .nor) (hy : env y = .nor) (hn : n ≤ sizes x) :
    Typed sizes env (rz_full_sub_form (sizes := sizes) x n y) env := by
  have hre : Function.update (Function.update env x (.phi n)) x .nor = env := by
    funext z
    by_cases h : z = x
    · subst z; simp [hx]
    · simp [h]
  have hr : Typed sizes (Function.update env x (.phi n)) (.rqft x n)
      (Function.update (Function.update env x (.phi n)) x .nor) :=
    .rqft (by simp) hn
  rw [hre] at hr
  exact .seq (.seq (.rev hx) (.qft hx hn))
    (.seq (rz_full_sub_well_typed _ _ _ _ hxy (by simp) (by simp [hxy.symm, hy]))
      (.seq hr (.rev hx)))

theorem rz_full_adder_form_wellFormed (x y : Fin r) (n : Nat)
    (hn : n ≤ sizes x) (hpos : 0 < sizes x) :
    (rz_full_adder_form (sizes := sizes) x n y).WellFormed := by
  exact ⟨⟨hpos, hn, hpos⟩, rz_full_adder'_wellFormed x y n n (le_refl _) hn,
    ⟨hn, hpos⟩, hpos⟩

theorem rz_full_sub_form_wellFormed (x y : Fin r) (n : Nat)
    (hn : n ≤ sizes x) (hpos : 0 < sizes x) :
    (rz_full_sub_form (sizes := sizes) x n y).WellFormed := by
  exact ⟨⟨hpos, hn, hpos⟩, rz_full_sub'_wellFormed x y n n (le_refl _) hn,
    ⟨hn, hpos⟩, hpos⟩

theorem rz_full_adder_form_precise (x y : Fin r) (n : Nat) (hk : n < k) :
    (rz_full_adder_form (sizes := sizes) x n y).Precise k := by
  exact ⟨⟨trivial, hk⟩, rz_full_adder'_precise x y n n (le_refl _) hk, hk, trivial⟩

theorem rz_full_sub_form_precise (x y : Fin r) (n : Nat) (hk : n < k) :
    (rz_full_sub_form (sizes := sizes) x n y).Precise k := by
  exact ⟨⟨trivial, hk⟩, rz_full_sub'_precise x y n n (le_refl _) hk, hk, trivial⟩

theorem one_cu_full_adder_well_typed (env : ModeEnv r) (c : Pos sizes)
    (x y : Fin r) (n : Nat) (hxy : x ≠ y) (hx : env x = .phi n)
    (hy : env y = .nor) (hc : env c.1 = .nor) (hcx : c.1 ≠ x) (hcy : c.1 ≠ y) :
    Typed sizes env (one_cu_full_adder c x n y) env :=
  .cu hc (rz_full_adder'_fresh x y n n c hcx hcy)
    (rz_full_adder'_neutral x y n n) (rz_full_adder_well_typed env x y n hxy hx hy)

theorem one_cu_full_adder_sem (s : State k sizes) (c : Pos sizes) (x y : Fin r)
    (w : BitVec (sizes x)) (hxy : x ≠ y) (hy : sizes x ≤ sizes y)
    (hc : c.1 ≠ x) (hk : sizes x ≤ k) :
    (one_cu_full_adder c x (sizes x) y).eval (putPhi s x w) =
      if (s c).bit then putPhi s x (w + BitVec.ofNat (sizes x) (normalWordLE s y).toNat)
      else putPhi s x w := by
  have he : putPhi s x w c = s c := by
    rcases c with ⟨z, i⟩
    exact putPhi_ne s x z w i hc
  change (if (putPhi s x w c).bit then
    (rz_full_adder x (sizes x) y).eval (putPhi s x w) else putPhi s x w) = _
  rw [he]
  split
  · exact rz_full_adder_sem s x y w hxy hy hk
  · rfl

/-- Every non-target coordinate, including the complete normal addend, is retained. -/
theorem rz_full_adder_frame (s : State k sizes) (x y : Fin r)
    (w : BitVec (sizes x)) (hxy : x ≠ y) (hy : sizes x ≤ sizes y) (hk : sizes x ≤ k)
    (p : Pos sizes) (hp : p.1 ≠ x) :
    (rz_full_adder x (sizes x) y).eval (putPhi s x w) p = s p := by
  rw [rz_full_adder_sem s x y w hxy hy hk]
  exact putPhi_ne s x p.1 _ p.2 hp

theorem rz_full_sub_frame (s : State k sizes) (x y : Fin r)
    (w : BitVec (sizes x)) (hxy : x ≠ y) (hy : sizes x ≤ sizes y) (hk : sizes x ≤ k)
    (p : Pos sizes) (hp : p.1 ≠ x) :
    (rz_full_sub x (sizes x) y).eval (putPhi s x w) p = s p := by
  rw [rz_full_sub_sem s x y w hxy hy hk]
  exact putPhi_ne s x p.1 _ p.2 hp

/-- Actual native compilation adds the normal control word and preserves all phases. -/
theorem rz_full_adder_form_compile_sound (env : ModeEnv r) (x y : Fin r)
    (hxy : x ≠ y) (hx : env x = .nor) (hy : env y = .nor)
    (hsize : sizes x ≤ sizes y) (hpos : 0 < sizes x) (hk : sizes x < k)
    (henv : env.WellFormed k sizes) (s : State k sizes) (hs : State.Invariant env s)
    (w : BitVec (sizes x)) (hw : NormalWordLE s x w) (L : Layout sizes) :
    let ht := rz_full_adder_form_well_typed env x y (sizes x) hxy hx hy (le_refl _)
    let wf := rz_full_adder_form_wellFormed x y (sizes x) (le_refl _) hpos
    (ht.compile wf L).gates.realize.matrix.val.mulVec (State.denote L s) =
      State.denote (ht.compile wf L).layoutOut
        (putNormalLE s x (w + BitVec.ofNat (sizes x) (normalWordLE s y).toNat)) := by
  dsimp only
  rw [Typed.compile_sound _ _ (rz_full_adder_form_precise x y (sizes x) hk) henv s hs L]
  congr 1
  conv_lhs => rw [← putNormalLE_eq_self hw]
  rw [rz_full_adder_form_sem _ _ _ _ hxy hsize hk]

theorem rz_full_sub_form_compile_sound (env : ModeEnv r) (x y : Fin r)
    (hxy : x ≠ y) (hx : env x = .nor) (hy : env y = .nor)
    (hsize : sizes x ≤ sizes y) (hpos : 0 < sizes x) (hk : sizes x < k)
    (henv : env.WellFormed k sizes) (s : State k sizes) (hs : State.Invariant env s)
    (w : BitVec (sizes x)) (hw : NormalWordLE s x w) (L : Layout sizes) :
    let ht := rz_full_sub_form_well_typed env x y (sizes x) hxy hx hy (le_refl _)
    let wf := rz_full_sub_form_wellFormed x y (sizes x) (le_refl _) hpos
    (ht.compile wf L).gates.realize.matrix.val.mulVec (State.denote L s) =
      State.denote (ht.compile wf L).layoutOut
        (putNormalLE s x (w - BitVec.ofNat (sizes x) (normalWordLE s y).toNat)) := by
  dsimp only
  rw [Typed.compile_sound _ _ (rz_full_sub_form_precise x y (sizes x) hk) henv s hs L]
  congr 1
  conv_lhs => rw [← putNormalLE_eq_self hw]
  rw [rz_full_sub_form_sem _ _ _ _ hxy hsize hk]

end VQO.RZArith
