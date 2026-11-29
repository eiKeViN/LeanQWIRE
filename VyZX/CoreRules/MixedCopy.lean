/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VyZX.CoreRules.SpiderStatesBasic
public import VyZX.CoreRules.SpiderStateRepeats
public import VyZX.CoreRules.Wires
public import VyZX.CoreRules.SpiderRules

/-! # Mixed-color copying and π commutation at arbitrary arity -/
@[expose] public section
namespace VyZX
open SQIR
open scoped Matrix BigOperators
set_option backward.isDefEq.respectTransparency false

private theorem split_tail (n : Nat) (y : Register (n+1)) :
    (Register.splitAdd 1 n (registerCast (Nat.add_comm 1 n) y)).2 =
      (fun q => y q.succ) := by
  funext q
  simp only [splitAdd_snd_apply, registerCast_apply]
  congr 1
  apply Fin.ext
  simp

/-- Tensor products of one-wire maps have independent entries, including the vacuum. -/
theorem tensorPower_apply (A : Operator 1 1) (n : Nat) (y x : Register n) :
    tensorPower A n y x =
      ∏ i : Fin n, A (constant 1 (y i)) (constant 1 (x i)) := by
  induction n with
  | zero => simp [tensorPower, Matrix.one_apply, eq_iff_true_of_subsingleton]
  | succ n ih =>
      simp only [tensorPower, Matrix.submatrix_apply, tensor_apply, ih, Fin.prod_univ_succ,
        split_tail]
      congr 1
      congr 1 <;> funext q <;> fin_cases q <;> simp [constant]
      all_goals congr 1

def complement {n : Nat} (x : Register n) : Register n := fun q => !(x q)

@[simp] theorem complement_complement {n : Nat} (x : Register n) :
    complement (complement x) = x := by funext q; simp [complement]

@[simp] theorem complement_constant (n : Nat) (b : Bool) :
    complement (constant n b) = constant n (!b) := rfl

theorem complement_eq_constant {n : Nat} (x : Register n) (b : Bool) :
    complement x = constant n b ↔ x = constant n (!b) := by
  constructor
  · intro h
    simpa using congrArg complement h
  · intro h
    rw [h, complement_constant, Bool.not_not]

namespace ZX

theorem colorSwap_nStack1 (d : ZX 1 1) (n : Nat) :
    (d.nStack1 n).colorSwap = d.colorSwap.nStack1 n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [nStack1_succ, colorSwap_cast, colorSwap, ih]

theorem denote_notGate_nStack1 (n : Nat) (y x : Register n) :
    (notGate.nStack1 n).denote y x = if y = complement x then 1 else 0 := by
  rw [denote_nStack1, tensorPower_apply]
  simp only [denote_notGate, constant]
  by_cases h : y = complement x
  · subst y
    simp [complement]
  · rw [ite_eq_right h]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simpa [complement] using hi)

theorem notGate_nStack1_mul {n m : Nat} (A : Operator n m) (k : Register m)
    (x : Register n) :
    ((notGate.nStack1 m).denote * A) k x = A (complement k) x := by
  classical
  rw [Matrix.mul_apply]
  have h (z : Register m) : k = complement z ↔ z = complement k := by
    constructor <;> intro he <;> simpa using (congrArg complement he).symm
  simp only [denote_notGate_nStack1, h, ite_mul, one_mul, zero_mul]
  simp

/-- A π red spider crosses an arbitrary green spider, negating its phase. -/
theorem x_pi_copy_gen (n : Nat) (α : ℝ) :
    ProportionalBy (phase α)
      (notGate.compose (zSpider 1 n α))
      ((zSpider 1 n (-α)).compose (notGate.nStack1 n)) := by
  refine ⟨?_, phase_ne_zero α⟩
  have hp : phase α * (starRingEnd ℂ) (phase α) = 1 := by
    change phase α * star (phase α) = 1
    rw [← phase_neg, ← phase_add]
    simp
  ext y x
  simp only [denote_compose, notGate_nStack1_mul, Matrix.smul_apply, smul_eq_mul]
  rw [Matrix.mul_apply, sum_register_one]
  simp only [denote_notGate, denote_zSpider, zSpiderMatrix,
    complement_eq_constant, register_one_eq_constant_iff, constant, phase_neg]
  cases hx : x 0 <;>
    by_cases hyf : y = VyZX.constant n false <;>
    by_cases hyt : y = VyZX.constant n true <;>
    simp [hyf, hyt, hp]

theorem z_pi_copy_gen (n : Nat) (α : ℝ) :
    ProportionalBy (phase α)
      ((zSpider 1 1 Real.pi).compose (xSpider 1 n α))
      ((xSpider 1 n (-α)).compose ((zSpider 1 1 Real.pi).nStack1 n)) := by
  have h := (x_pi_copy_gen n α).colorSwap
  simpa only [notGate, colorSwap, colorSwap_nStack1] using h

/-- Repeated state graphs preserve exact matrix equality. -/
theorem repeatState_congr {d e : ZX 0 1} (h : Exact d e) (n : Nat) :
    Exact (repeatState d n) (repeatState e n) := by
  change d.denote = e.denote at h
  simp only [Exact, repeatState, denote_cast, denote_nStack, h]

theorem repeatState_scale (d : ZX 0 1) (c : ℂ) (n : Nat) :
    (repeatState (scale c d) n).denote = c ^ n • (repeatState d n).denote := by
  ext y x
  simp only [denote_repeatState, denote_scale, Matrix.smul_apply, smul_eq_mul,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The exact source coefficient, retaining the arbitrary target real phase. -/
noncomputable def stateCopyFactor (r n : Nat) (α : ℝ) : ℂ :=
  (Real.sqrt 2 : ℂ)⁻¹ ^ (n+1) *
    ((1 + phase ((r : ℝ) * Real.pi)) * (1 - phase α) + 2 * phase α)

private theorem phase_nat_mul (r : Nat) (α : ℝ) :
    phase ((r : ℝ) * α) = phase α ^ r := by
  induction r with
  | zero => simp
  | succ r ih => rw [Nat.cast_add_one, add_mul, one_mul, phase_add, ih, pow_succ]

private theorem phase_nat_pi_sign (r : Nat) :
    phase ((r : ℝ) * Real.pi) = 1 ∨ phase ((r : ℝ) * Real.pi) = -1 := by
  apply sq_eq_one_iff.mp
  rw [phase_nat_mul, phase_pi, ← pow_mul, Nat.mul_comm, pow_mul]
  norm_num

private theorem sqrtTwo_inv_pow_cancel (n : Nat) :
    ((Real.sqrt 2 : ℂ)⁻¹ ^ (n+1)) * (Real.sqrt 2 : ℂ)^n * 2 = (Real.sqrt 2 : ℂ) := by
  rw [pow_succ]
  have hp : ((Real.sqrt 2 : ℂ)⁻¹)^n * (Real.sqrt 2 : ℂ)^n = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ sqrtTwo_ne_zero, one_pow]
  calc
    _ = (((Real.sqrt 2 : ℂ)⁻¹)^n * (Real.sqrt 2 : ℂ)^n) *
      ((Real.sqrt 2 : ℂ)⁻¹ * 2) := by ring
    _ = (Real.sqrt 2 : ℂ) := by rw [hp, one_mul, invSqrtTwo_as_div]; ring

private theorem state_copy_of_sign (r n : Nat) (α : ℝ) (b : Bool)
    (h : phase ((r : ℝ) * Real.pi) = if b then -1 else 1) :
    ProportionalBy (stateCopyFactor r n α)
      ((xSpider 0 1 ((r : ℝ)*Real.pi)).compose (zSpider 1 n α))
      (repeatState (xSpider 0 1 ((r : ℝ)*Real.pi)) n) := by
  have h₁ := xSpider_phase_state ((r : ℝ)*Real.pi) b h
  have hr : (repeatState (xSpider 0 1 ((r : ℝ)*Real.pi)) n).denote =
      (Real.sqrt 2 : ℂ)^n • (basisState (constant n b)).denote := by
    rw [(repeatState_congr h₁ n), repeatState_scale, stateBit_nStack]
  have hc : stateCopyFactor r n α * (Real.sqrt 2 : ℂ)^n =
      (Real.sqrt 2 : ℂ) * (if b then phase α else 1) := by
    cases b <;> simp only [Bool.false_eq_true, ite_true, ite_false] at h ⊢
    all_goals simp only [stateCopyFactor, h]
    · have he := sqrtTwo_inv_pow_cancel n
      linear_combination he
    · have he := sqrtTwo_inv_pow_cancel n
      linear_combination phase α * he
  have h₁eq : (xSpider 0 1 ((r : ℝ)*Real.pi)).denote =
      (scale (Real.sqrt 2 : ℂ) (stateBit b)).denote := h₁
  refine ⟨?_, ?_⟩
  · simp only [denote_compose, h₁eq, denote_scale, Matrix.mul_smul, hr, smul_smul]
    rw [← denote_compose, zSpider_stateBit, denote_scale, smul_smul, hc]
  · intro hz
    rw [hz, zero_mul] at hc
    have hn : (Real.sqrt 2 : ℂ) * (if b then phase α else 1) ≠ 0 := by
      apply mul_ne_zero sqrtTwo_ne_zero
      cases b <;> simp
    exact hn hc.symm

/-- Source arbitrary-natural-π copying, with its exact real-phase coefficient. -/
theorem x_state_copy (r n : Nat) (α : ℝ) :
    ProportionalBy (stateCopyFactor r n α)
      ((xSpider 0 1 ((r : ℝ)*Real.pi)).compose (zSpider 1 n α))
      (repeatState (xSpider 0 1 ((r : ℝ)*Real.pi)) n) := by
  rcases phase_nat_pi_sign r with h | h
  · exact state_copy_of_sign r n α false h
  · exact state_copy_of_sign r n α true h

/-- Zero target phase gives the source √2·(1/√2)^n normalization, including n=0. -/
theorem x_state_copy_phase_zero (r n : Nat) :
    ProportionalBy ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)⁻¹^n)
      ((xSpider 0 1 ((r : ℝ)*Real.pi)).compose (zSpider 1 n 0))
      (repeatState (xSpider 0 1 ((r : ℝ)*Real.pi)) n) := by
  have hc : stateCopyFactor r n 0 =
      (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)⁻¹^n := by
    simp only [stateCopyFactor, phase_zero, sub_self, mul_zero, zero_add, mul_one, pow_succ]
    rw [invSqrtTwo_as_div]
    ring
  simpa only [hc] using x_state_copy r n 0


theorem colorSwap_nStack {a b : Nat} (d : ZX a b) (n : Nat) :
    (d.nStack n).colorSwap = d.colorSwap.nStack n := by
  induction n with
  | zero => simp only [nStack_zero, colorSwap_cast, colorSwap]
  | succ n ih => simp only [nStack_succ, colorSwap_cast, colorSwap, ih]

theorem colorSwap_repeatState (d : ZX 0 1) (n : Nat) :
    (repeatState d n).colorSwap = repeatState d.colorSwap n := by
  simp only [repeatState, colorSwap_cast, colorSwap_nStack]

/-- The complete green/red dual retains the same nonzero complex coefficient. -/
theorem z_state_copy (r n : Nat) (α : ℝ) :
    ProportionalBy (stateCopyFactor r n α)
      ((zSpider 0 1 ((r : ℝ)*Real.pi)).compose (xSpider 1 n α))
      (repeatState (zSpider 0 1 ((r : ℝ)*Real.pi)) n) := by
  simpa only [colorSwap, colorSwap_repeatState] using (x_state_copy r n α).colorSwap

theorem z_state_copy_phase_zero (r n : Nat) :
    ProportionalBy ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)⁻¹^n)
      ((zSpider 0 1 ((r : ℝ)*Real.pi)).compose (xSpider 1 n 0))
      (repeatState (zSpider 0 1 ((r : ℝ)*Real.pi)) n) := by
  simpa only [colorSwap, colorSwap_repeatState] using (x_state_copy_phase_zero r n).colorSwap

theorem x_state_zero_copy (n : Nat) :
    ProportionalBy ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)⁻¹^n)
      ((xSpider 0 1 0).compose (zSpider 1 n 0)) (repeatState (xSpider 0 1 0) n) := by
  simpa only [Nat.cast_zero, zero_mul] using x_state_copy_phase_zero 0 n

theorem x_state_pi_copy (n : Nat) :
    ProportionalBy ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)⁻¹^n)
      ((xSpider 0 1 Real.pi).compose (zSpider 1 n 0)) (repeatState (xSpider 0 1 Real.pi) n) := by
  simpa only [Nat.cast_one, one_mul] using x_state_copy_phase_zero 1 n

theorem z_state_zero_copy (n : Nat) :
    ProportionalBy ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)⁻¹^n)
      ((zSpider 0 1 0).compose (xSpider 1 n 0)) (repeatState (zSpider 0 1 0) n) := by
  simpa only [Nat.cast_zero, zero_mul] using z_state_copy_phase_zero 0 n

theorem z_state_pi_copy (n : Nat) :
    ProportionalBy ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)⁻¹^n)
      ((zSpider 0 1 Real.pi).compose (xSpider 1 n 0)) (repeatState (zSpider 0 1 Real.pi) n) := by
  simpa only [Nat.cast_one, one_mul] using z_state_copy_phase_zero 1 n

/-- Copying a natural multiple of π is exact as a morphism, at arbitrary output width. -/
theorem x_copy (n r : Nat) :
    Exact ((xSpider 1 1 ((r : ℝ)*Real.pi)).compose (zSpider 1 n 0))
      ((zSpider 1 n 0).compose ((xSpider 1 1 ((r : ℝ)*Real.pi)).nStack1 n)) := by
  rcases phase_nat_pi_sign r with h | h
  · have he : (xSpider 1 1 ((r : ℝ)*Real.pi)).denote = wire.denote := by
      calc
        _ = (xSpider 1 1 0).denote := xSpider_phase_congr 1 1 (h.trans phase_zero.symm)
        _ = _ := x_zero_wire
    have hp : tensorPower (1 : Operator 1 1) n = 1 := by
      simpa only [denote_nStack1, denote_wire] using denote_nStack1_wire n
    simp only [Exact, denote_compose, denote_nStack1, he, denote_wire,
      hp, Matrix.mul_one, Matrix.one_mul]
  · have he : (xSpider 1 1 ((r : ℝ)*Real.pi)).denote = notGate.denote :=
      xSpider_phase_congr 1 1 (h.trans phase_pi.symm)
    simpa only [Exact, denote_compose, denote_nStack1, he, phase_zero,
      neg_zero, one_smul] using (x_pi_copy_gen n 0).1

theorem z_copy (n r : Nat) :
    Exact ((zSpider 1 1 ((r : ℝ)*Real.pi)).compose (xSpider 1 n 0))
      ((xSpider 1 n 0).compose ((zSpider 1 1 ((r : ℝ)*Real.pi)).nStack1 n)) := by
  simpa only [colorSwap, colorSwap_nStack1] using (x_copy n r).colorSwap

theorem x_zero_copy (n : Nat) :
    Exact ((xSpider 1 1 0).compose (zSpider 1 n 0))
      ((zSpider 1 n 0).compose ((xSpider 1 1 0).nStack1 n)) := by
  simpa only [Nat.cast_zero, zero_mul] using x_copy n 0

theorem x_pi_copy (n : Nat) :
    Exact ((xSpider 1 1 Real.pi).compose (zSpider 1 n 0))
      ((zSpider 1 n 0).compose ((xSpider 1 1 Real.pi).nStack1 n)) := by
  simpa only [Nat.cast_one, one_mul] using x_copy n 1

theorem z_zero_copy (n : Nat) :
    Exact ((zSpider 1 1 0).compose (xSpider 1 n 0))
      ((xSpider 1 n 0).compose ((zSpider 1 1 0).nStack1 n)) := by
  simpa only [Nat.cast_zero, zero_mul] using z_copy n 0

theorem z_pi_copy (n : Nat) :
    Exact ((zSpider 1 1 Real.pi).compose (xSpider 1 n 0))
      ((xSpider 1 n 0).compose ((zSpider 1 1 Real.pi).nStack1 n)) := by
  simpa only [Nat.cast_one, one_mul] using z_copy n 1


/-- The one-fold repetition is the original map, with its source width transport. -/
theorem denote_nStack1_one (d : ZX 1 1) : (d.nStack1 1).denote = d.denote := by
  change ((d.stack empty).cast (Nat.add_comm 1 0) (Nat.add_comm 1 0)).denote = _
  exact stack_empty_right d

theorem x_pi_copy_one_one_gen (α : ℝ) :
    ProportionalBy (phase α)
      (notGate.compose (zSpider 1 1 α))
      ((zSpider 1 1 (-α)).compose notGate) := by
  refine ⟨?_, phase_ne_zero α⟩
  simpa only [denote_compose, denote_nStack1_one] using (x_pi_copy_gen 1 α).1

theorem z_pi_copy_one_one_gen (α : ℝ) :
    ProportionalBy (phase α)
      ((zSpider 1 1 Real.pi).compose (xSpider 1 1 α))
      ((xSpider 1 1 (-α)).compose (zSpider 1 1 Real.pi)) := by
  simpa only [notGate, colorSwap] using (x_pi_copy_one_one_gen α).colorSwap


end ZX
end VyZX
