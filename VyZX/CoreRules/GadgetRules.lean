/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VyZX.CoreData.Gadgets
public import VyZX.CoreData.StackSemantics

/-! # Exact scalar algebra and zero diagrams

All scalar syntax is derived from ordinary ZX graphs. Nonzero conditions are
retained precisely where a scalar is cancelled or used as a proportional witness.
-/

@[expose] public section
namespace VyZX.ZX
open scoped Matrix

theorem constValue_eq_iff (a : ZX 0 0) (c : ℂ) :
    a.constValue = c ↔ a.denote = c • (1 : Operator 0 0) := by
  constructor
  · intro h
    rw [denote_scalar, h]
  · intro h
    have he := congrArg (fun A : Operator 0 0 => A (constant 0 false) (constant 0 false)) h
    simpa [constValue] using he

theorem Exact.constValue {a b : ZX 0 0} (h : Exact a b) : a.constValue = b.constValue :=
  congrArg (fun A : Operator 0 0 => A (constant 0 false) (constant 0 false)) h

theorem exact_iff_constValue (a b : ZX 0 0) : Exact a b ↔ a.constValue = b.constValue := by
  constructor
  · exact Exact.constValue
  · intro h
    change a.denote = b.denote
    rw [denote_scalar, denote_scalar, h]

theorem ofConst_exact_scaled_empty (c : ℂ) : Exact (ofConst c) (scale c empty) := by
  simp [Exact, denote_ofConst]

theorem gadget_is_scaled_empty (a : ZX 0 0) : Exact a (scale a.constValue empty) := by
  change a.denote = (scale a.constValue empty).denote
  rw [denote_scale, denote_empty]
  exact denote_scalar a

@[simp] theorem constValue_scale (c : ℂ) (a : ZX 0 0) :
    (scale c a).constValue = c * a.constValue := by
  simp only [constValue, denote_scale, Matrix.smul_apply, smul_eq_mul]

theorem scale_assoc {n m : Nat} (c d : ℂ) (a : ZX n m) :
    Exact (scale c (scale d a)) (scale (c * d) a) := by
  simp only [Exact, denote_scale, smul_smul]

theorem scale_one {n m : Nat} (a : ZX n m) : Exact (scale 1 a) a := by
  simp only [Exact, denote_scale, one_smul]

theorem scale_compose_left {n m k : Nat} (c : ℂ) (a : ZX n m) (b : ZX m k) :
    Exact ((scale c a).compose b) (scale c (a.compose b)) := by
  simp only [Exact, denote_compose, denote_scale, Matrix.mul_smul]

theorem scale_compose_right {n m k : Nat} (c : ℂ) (a : ZX n m) (b : ZX m k) :
    Exact (a.compose (scale c b)) (scale c (a.compose b)) := by
  simp only [Exact, denote_compose, denote_scale, Matrix.smul_mul]

theorem scale_stack_left {n m k l : Nat} (c : ℂ) (a : ZX n m) (b : ZX k l) :
    Exact ((scale c a).stack b) (scale c (a.stack b)) := by
  simp only [Exact, denote_stack, denote_scale, tensor_smul_left]

theorem scale_stack_right {n m k l : Nat} (c : ℂ) (a : ZX n m) (b : ZX k l) :
    Exact (a.stack (scale c b)) (scale c (a.stack b)) := by
  simp only [Exact, denote_stack, denote_scale, tensor_smul_right]

theorem scale_transpose {n m : Nat} (c : ℂ) (a : ZX n m) :
    Exact (scale c a).transpose (scale c a.transpose) := by
  simp only [Exact, denote_transpose, denote_scale, Matrix.transpose_smul]

theorem scale_adjoint {n m : Nat} (c : ℂ) (a : ZX n m) :
    Exact (scale c a).adjoint (scale (star c) a.adjoint) := by
  simp only [Exact, denote_adjoint, denote_scale, Matrix.conjTranspose_smul]

theorem scale_conjugate {n m : Nat} (c : ℂ) (a : ZX n m) :
    Exact (scale c a).conjugate (scale (star c) a.conjugate) := by
  simp only [Exact, denote_conjugate, denote_scale]
  ext y x
  simp

theorem scale_colorSwap {n m : Nat} (c : ℂ) (a : ZX n m) :
    Exact (scale c a).colorSwap (scale c a.colorSwap) := by
  simp only [Exact, denote_colorSwap, denote_scale, Matrix.mul_smul, Matrix.smul_mul]

theorem scale_nStack {n m : Nat} (c : ℂ) (a : ZX n m) (k : Nat) :
    Exact ((scale c a).nStack k) (scale (c ^ k) (a.nStack k)) := by
  simp only [Exact, denote_nStack, denote_scale, tensorPowerRect_smul]

theorem scale_nStack1 (c : ℂ) (a : ZX 1 1) (k : Nat) :
    Exact ((scale c a).nStack1 k) (scale (c ^ k) (a.nStack1 k)) := by
  simp only [Exact, denote_nStack1, denote_scale, tensorPower_smul]

theorem scale_cast {n m n' m' : Nat} (c : ℂ) (a : ZX n m)
    (hn : n = n') (hm : m = m') : (scale c a).cast hn hm = scale c (a.cast hn hm) := by
  subst n'
  subst m'
  rfl

theorem Exact.scale {n m : Nat} {a b : ZX n m} (h : Exact a b) (c : ℂ) :
    Exact (scale c a) (scale c b) := by
  simp only [Exact, denote_scale]
  rw [h]

theorem scale_congr {n m : Nat} {c d : ℂ} {a b : ZX n m}
    (hc : c = d) (h : Exact a b) : Exact (scale c a) (scale d b) := by
  subst d
  exact h.scale c

theorem proportionalBy_iff_scale {n m : Nat} (c : ℂ) (a b : ZX n m) :
    ProportionalBy c a b ↔ Exact a (scale c b) ∧ c ≠ 0 := by
  simp only [ProportionalBy, Exact, denote_scale]

theorem proportional_iff_scale {n m : Nat} (a b : ZX n m) :
    Proportional a b ↔ ∃ c : ℂ, Exact a (scale c b) ∧ c ≠ 0 := by
  simp only [Proportional, proportionalBy_iff_scale]

theorem ProportionalBy.to_scale {n m : Nat} {c : ℂ} {a b : ZX n m}
    (h : ProportionalBy c a b) : Exact a (scale c b) :=
  (proportionalBy_iff_scale c a b).mp h |>.1

theorem proportional_sound {n m : Nat} {a b : ZX n m} (h : Proportional a b) :
    ∃ s : ZX 0 0, a.denote =
      ((s.stack b).cast (Nat.zero_add n) (Nat.zero_add m)).denote := by
  obtain ⟨c, hc⟩ := h
  exact ⟨ofConst c, hc.to_scale⟩

theorem scale_eq_left {n m : Nat} (c : ℂ) (hc : c ≠ 0) (a b : ZX n m) :
    Exact (scale c a) b ↔ Exact a (scale c⁻¹ b) := by
  constructor
  · intro h
    have he := congrArg (fun A : Operator n m => c⁻¹ • A) h
    simpa only [Exact, denote_scale, smul_smul, inv_mul_cancel₀ hc, one_smul] using he
  · intro h
    have he := congrArg (fun A : Operator n m => c • A) h
    simpa only [Exact, denote_scale, smul_smul, mul_inv_cancel₀ hc, one_smul] using he

theorem scale_eq_right {n m : Nat} (c : ℂ) (hc : c ≠ 0) (a b : ZX n m) :
    Exact a (scale c b) ↔ Exact (scale c⁻¹ a) b := by
  simpa only [Exact, eq_comm] using scale_eq_left c hc b a

theorem scale_cancel {n m : Nat} (c : ℂ) (hc : c ≠ 0) (a b : ZX n m) :
    Exact (scale c a) (scale c b) ↔ Exact a b := by
  rw [scale_eq_left c hc]
  simp only [Exact, denote_scale, smul_smul, inv_mul_cancel₀ hc, one_smul]

theorem ProportionalBy.scale {n m : Nat} {c : ℂ} {a b : ZX n m}
    (h : ProportionalBy c a b) (d : ℂ) : ProportionalBy c (scale d a) (scale d b) := by
  refine ⟨?_, h.2⟩
  simp only [denote_scale, h.1, smul_smul, mul_comm]

theorem Proportional.scale {n m : Nat} {a b : ZX n m} (h : Proportional a b) (d : ℂ) :
    Proportional (scale d a) (scale d b) := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, hc.scale d⟩

theorem scale_proportionalBy_left {n m : Nat} (c d : ℂ) (hc : c ≠ 0) (a b : ZX n m) :
    ProportionalBy d (scale c a) b ↔ ProportionalBy (d / c) a b := by
  rw [proportionalBy_iff_scale, proportionalBy_iff_scale, scale_eq_left c hc]
  simp only [Exact, denote_scale, smul_smul, div_eq_mul_inv, mul_comm]
  exact and_congr_right (fun _ => by simp [hc])

theorem scale_proportionalBy_right {n m : Nat} (c d : ℂ) (hc : c ≠ 0) (a b : ZX n m) :
    ProportionalBy d a (scale c b) ↔ ProportionalBy (d * c) a b := by
  simp only [ProportionalBy, denote_scale, smul_smul]
  exact and_congr_right (fun _ => by simp [hc])

theorem scale_proportional_left {n m : Nat} (c : ℂ) (hc : c ≠ 0) (a b : ZX n m) :
    Proportional (scale c a) b ↔ Proportional a b := by
  constructor
  · rintro ⟨d, hd⟩
    exact ⟨d / c, (scale_proportionalBy_left c d hc a b).mp hd⟩
  · rintro ⟨d, hd⟩
    refine ⟨d * c, (scale_proportionalBy_left c (d * c) hc a b).mpr ?_⟩
    simpa [hc] using hd

theorem scale_proportional_right {n m : Nat} (c : ℂ) (hc : c ≠ 0) (a b : ZX n m) :
    Proportional a (scale c b) ↔ Proportional a b := by
  constructor
  · intro h
    exact ((scale_proportional_left c hc b a).mp h.symm).symm
  · intro h
    exact ((scale_proportional_left c hc b a).mpr h.symm).symm

theorem scale_zero {n m : Nat} (a : ZX n m) : Exact (scale 0 a) (zero n m) := by
  simp [Exact]

theorem scale_zero_graph {n m : Nat} (c : ℂ) : Exact (scale c (zero n m)) (zero n m) := by
  simp [Exact]

theorem compose_zero {n m k : Nat} (a : ZX n m) :
    Exact (a.compose (zero m k)) (zero n k) := by simp [Exact]

theorem zero_compose {n m k : Nat} (a : ZX m k) :
    Exact ((zero n m).compose a) (zero n k) := by simp [Exact]

theorem stack_zero {n m k l : Nat} (a : ZX n m) :
    Exact (a.stack (zero k l)) (zero (n + k) (m + l)) := by simp [Exact]

theorem zero_stack {n m k l : Nat} (a : ZX k l) :
    Exact ((zero n m).stack a) (zero (n + k) (m + l)) := by simp [Exact]

theorem transpose_zero (n m : Nat) : Exact (zero n m).transpose (zero m n) := by
  simp [Exact, denote_transpose]

theorem adjoint_zero (n m : Nat) : Exact (zero n m).adjoint (zero m n) := by
  simp [Exact, denote_adjoint]

theorem conjugate_zero (n m : Nat) : Exact (zero n m).conjugate (zero n m) := by
  simp [Exact, denote_conjugate]

theorem colorSwap_zero (n m : Nat) : Exact (zero n m).colorSwap (zero n m) := by
  simp [Exact, denote_colorSwap]

theorem cast_zero {n m n' m' : Nat} (hn : n = n') (hm : m = m') :
    Exact ((zero n m).cast hn hm) (zero n' m') := by
  subst n'; subst m'
  simp [Exact]

theorem nStack_zero_graph (n m k : Nat) (hk : 0 < k) :
    Exact ((zero n m).nStack k) (zero (k * n) (k * m)) := by
  simp only [Exact, denote_nStack, denote_zero]
  cases k with
  | zero => omega
  | succ k => simp [tensorPowerRect]

theorem nStack1_zero_graph (k : Nat) (hk : 0 < k) :
    Exact ((zero 1 1).nStack1 k) (zero k k) := by
  simp only [Exact, denote_nStack1, denote_zero]
  cases k with
  | zero => omega
  | succ k => simp [tensorPower]

/-- Source one-wire red-state/green-effect scalar, with both real angles unrestricted. -/
theorem constValue_xState_zEffect (α β : ℝ) :
    ((ZX.xSpider 0 1 α).compose (ZX.zSpider 1 0 β)).constValue =
      (1 + phase α + phase β - phase (α + β)) / (Real.sqrt 2 : ℂ) := by
  simp only [constValue, denote_compose, denote_zSpider, denote_xSpider]
  rw [zSpiderMatrix_mul, xSpiderMatrix_eq_dirac]
  simp [xSpiderDirac, xBasisAmplitude, hadamard_entry, phase_add,
    constant_false_eq_true_iff, constant]
  ring

theorem constValue_xState_zEffect_zero :
    ((ZX.xSpider 0 1 0).compose (ZX.zSpider 1 0 0)).constValue = (Real.sqrt 2 : ℂ) := by
  rw [constValue_xState_zEffect]
  simp only [phase_zero, zero_add]
  field_simp
  linear_combination -sqrtTwo_sq

theorem xSpider_nullary_eq_zSpider (α : ℝ) :
    Exact (ZX.xSpider 0 0 α) (ZX.zSpider 0 0 α) := by
  apply (exact_iff_constValue _ _).mpr
  rw [constValue_xSpider, constValue_zSpider]

/-- The source's two-output mixed scalar, preserving every phase factor. -/
theorem constValue_xPair_zEffects (α β γ : ℝ) :
    ((ZX.xSpider 0 2 α).compose ((ZX.zSpider 1 0 β).stack (ZX.zSpider 1 0 γ))).constValue =
      (phase (α + β + γ) - phase (α + β) - phase (α + γ) +
        phase (β + γ) + phase α + phase β + phase γ + 1) / 2 := by
  simp only [constValue, denote_compose, denote_stack, denote_zSpider, denote_xSpider]
  rw [Matrix.mul_apply, ← (finTwoArrowEquiv Bool).symm.sum_comp, Fintype.sum_prod_type]
  simp [xSpiderMatrix_eq_dirac, xSpiderDirac, xBasisAmplitude, Fin.prod_univ_two,
    hadamard_entry, tensor_apply, SQIR.Register.splitAdd, zSpiderMatrix,
    constant, funext_iff, Fin.forall_fin_succ, phase_add, finSumFinEquiv,
    Equiv.arrowCongr, Equiv.sumArrowEquivProdArrow, Equiv.coe_fn_mk]
  field_simp
  linear_combination
    -(phase α * phase β * phase γ - phase α * phase β - phase α * phase γ +
      phase β * phase γ + phase α + phase β + phase γ + 1) * sqrtTwo_sq

theorem constValue_nStack (a : ZX 0 0) (k : Nat) :
    (a.nStack k).constValue = a.constValue ^ k := by
  induction k with
  | zero => simp [nStack_zero, cast, constValue]
  | succ k ih =>
      rw [nStack_succ]
      have h0 : repeatWidth k 0 = rfl := Subsingleton.elim _ _
      rw [h0, cast_rfl, constValue_stack, ih]
      ring

end VyZX.ZX
