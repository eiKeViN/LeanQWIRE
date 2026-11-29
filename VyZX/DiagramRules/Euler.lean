/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VyZX.CoreData.EulerDecomposition
public import VyZX.CoreRules.SpiderStatesBasic

/-! # Universal exact single-qubit Euler graphs

The synthesized graph is a scaled ZXZ word in the original ZX syntax. Its phase
and all three real angles are explicit; diagonal and antidiagonal unitary matrices
use the same total-argument construction as general unitary matrices.
-/
@[expose] public section
namespace VyZX
open SQIR
open scoped Matrix BigOperators
set_option backward.isDefEq.respectTransparency false

def qubitIndexEquiv : Fin 2 ≃ Register 1 := finTwoEquiv.trans registerOneEquiv.symm

def qubitMatrix (A : Operator 1 1) : QubitMatrix :=
  A.submatrix qubitIndexEquiv qubitIndexEquiv

def qubitOperator (A : QubitMatrix) : Operator 1 1 :=
  A.submatrix qubitIndexEquiv.symm qubitIndexEquiv.symm

@[simp] theorem qubitMatrix_qubitOperator (A : QubitMatrix) :
    qubitMatrix (qubitOperator A) = A := by ext i j; simp [qubitMatrix, qubitOperator]

@[simp] theorem qubitOperator_qubitMatrix (A : Operator 1 1) :
    qubitOperator (qubitMatrix A) = A := by ext i j; simp [qubitMatrix, qubitOperator]

theorem qubitMatrix_injective : Function.Injective qubitMatrix :=
  Function.LeftInverse.injective qubitOperator_qubitMatrix

@[simp] theorem qubitMatrix_mul (A B : Operator 1 1) :
    qubitMatrix (A * B) = qubitMatrix A * qubitMatrix B :=
  (Matrix.submatrix_mul_equiv _ _ _ _ _).symm

@[simp] theorem qubitMatrix_smul (c : ℂ) (A : Operator 1 1) :
    qubitMatrix (c • A) = c • qubitMatrix A := rfl

@[simp] theorem qubitMatrix_conjTranspose (A : Operator 1 1) :
    qubitMatrix Aᴴ = (qubitMatrix A)ᴴ := rfl

@[simp] theorem qubitMatrix_one : qubitMatrix (1 : Operator 1 1) = 1 :=
  Matrix.submatrix_one_equiv _

theorem phase_cos_sin (t : ℝ) :
    phase t = (Real.cos t : ℂ) + (Real.sin t : ℂ) * Complex.I :=
  Complex.exp_ofReal_mul_I t

theorem phase_half_sum (t : ℝ) :
    phase t * ((1 + phase (-2 * t)) / 2) = (Real.cos t : ℂ) := by
  rw [← mul_div_assoc, mul_add, mul_one, ← phase_add]
  have he : t + -2 * t = -t := by ring
  rw [he]
  rw [phase_cos_sin t, phase_cos_sin (-t)]
  simp only [Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
  ring

theorem phase_half_diff (t : ℝ) :
    phase t * ((1 - phase (-2 * t)) / 2) = Complex.I * (Real.sin t : ℂ) := by
  rw [← mul_div_assoc, mul_sub, mul_one, ← phase_add]
  have he : t + -2 * t = -t := by ring
  rw [he]
  rw [phase_cos_sin t, phase_cos_sin (-t)]
  simp only [Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
  ring

namespace ZX

/-- Chronological Zα, Xβ, Zγ, retaining the source's left-to-right composition. -/
noncomputable def zxz (α β γ : ℝ) : ZX 1 1 :=
  ((zSpider 1 1 α).compose (xSpider 1 1 β)).compose (zSpider 1 1 γ)

noncomputable def xzx (α β γ : ℝ) : ZX 1 1 :=
  ((xSpider 1 1 α).compose (zSpider 1 1 β)).compose (xSpider 1 1 γ)

theorem qubitMatrix_zSpider (α : ℝ) :
    qubitMatrix (zSpider 1 1 α).denote = !![1, 0; 0, phase α] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [qubitMatrix, qubitIndexEquiv, registerOneEquiv, finTwoEquiv,
      denote_zSpider, zSpiderMatrix, constant, funext_iff]

theorem qubitMatrix_xSpider (α : ℝ) :
    qubitMatrix (xSpider 1 1 α).denote =
      !![(1 + phase α) / 2, (1 - phase α) / 2;
         (1 - phase α) / 2, (1 + phase α) / 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [qubitMatrix, qubitIndexEquiv, registerOneEquiv, finTwoEquiv,
      denote_xSpider, xSpiderMatrix_eq_dirac, xSpiderDirac, xBasisAmplitude,
      hadamard_entry, constant]
  all_goals
    field_simp; ring_nf; norm_num [sqrtTwo_sq]; ring

/-- Full unrestricted real-angle matrix formula, not merely a fixed Hadamard instance. -/
theorem qubitMatrix_zxz (α β γ : ℝ) :
    qubitMatrix (zxz α β γ).denote =
      !![(1 + phase β) / 2, phase α * (1 - phase β) / 2;
         phase γ * (1 - phase β) / 2, phase γ * phase α * (1 + phase β) / 2] := by
  simp only [zxz, denote_compose, qubitMatrix_mul, qubitMatrix_zSpider, qubitMatrix_xSpider]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

noncomputable def balancedZ (α : ℝ) : ZX 1 1 := scale (phase α) (zSpider 1 1 (-2 * α))
noncomputable def balancedX (α : ℝ) : ZX 1 1 := scale (phase α) (xSpider 1 1 (-2 * α))

noncomputable def balancedZXZ (α β γ : ℝ) : ZX 1 1 :=
  ((balancedZ γ).compose (balancedX β)).compose (balancedZ α)

theorem qubitMatrix_balancedZ (α : ℝ) :
    qubitMatrix (balancedZ α).denote = !![phase α, 0; 0, phase (-α)] := by
  rw [balancedZ, denote_scale, qubitMatrix_smul, qubitMatrix_zSpider]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.smul_apply, -phase_neg, -phase_add]
  rw [← phase_add]
  congr 1
  ring

theorem qubitMatrix_balancedX (α : ℝ) :
    qubitMatrix (balancedX α).denote =
      !![(Real.cos α : ℂ), Complex.I * Real.sin α;
         Complex.I * Real.sin α, (Real.cos α : ℂ)] := by
  rw [balancedX, denote_scale, qubitMatrix_smul, qubitMatrix_xSpider]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simpa only [Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one] using
      (by first | exact phase_half_sum α | exact phase_half_diff α)

theorem qubitMatrix_balancedZXZ (α β γ : ℝ) :
    qubitMatrix (balancedZXZ α β γ).denote = balancedEulerMatrix α β γ := by
  simp only [balancedZXZ, denote_compose, qubitMatrix_mul,
    qubitMatrix_balancedZ, qubitMatrix_balancedX]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [balancedEulerMatrix, Matrix.mul_apply, Fin.sum_univ_two,
      phase_add, sub_eq_add_neg] <;> ring

theorem balancedZXZ_as_zxz (α β γ : ℝ) :
    Exact (balancedZXZ α β γ)
      (scale (phase (α + β + γ)) (zxz (-2 * γ) (-2 * β) (-2 * α))) := by
  simp only [Exact, balancedZXZ, balancedZ, balancedX, zxz, denote_compose,
    denote_scale, Matrix.smul_mul, Matrix.mul_smul, smul_smul, phase_add]
  congr 1
  ring

/-- The source's exact Euler word; the outer scalar is represented by a genuine ZX gadget. -/
noncomputable def eulerGraph (p : EulerAngles) : ZX 1 1 :=
  scale (phase p.delta) (zxz p.gamma p.beta p.alpha)

/-- The canonical Euler graph represents every unitary matrix, with its exact global phase. -/
theorem euler_decomposition_ZXZ (A : QubitMatrix) (hA : Aᴴ * A = 1) :
    qubitMatrix (eulerGraph (eulerAngles A)).denote = A := by
  let B := specialNormalize A
  let α := specialEulerAlpha B
  let β := specialEulerBeta B
  let γ := specialEulerGamma B
  have ha : (eulerAngles A).alpha = -2 * α := eulerAngles_alpha A
  have hb : (eulerAngles A).beta = -2 * β := eulerAngles_beta A
  have hg : (eulerAngles A).gamma = -2 * γ := eulerAngles_gamma A
  have hd : (eulerAngles A).delta = determinantHalfPhase A + α + β + γ := eulerAngles_delta A
  have he := congrArg qubitMatrix (balancedZXZ_as_zxz α β γ)
  change qubitMatrix (balancedZXZ α β γ).denote =
    qubitMatrix (scale (phase (α + β + γ)) (zxz (-2 * γ) (-2 * β) (-2 * α))).denote at he
  rw [qubitMatrix_balancedZXZ, denote_scale, qubitMatrix_smul] at he
  calc
    qubitMatrix (eulerGraph (eulerAngles A)).denote =
        phase (determinantHalfPhase A) • balancedEulerMatrix α β γ := by
      rw [eulerGraph, denote_scale, qubitMatrix_smul, ha, hb, hg, hd, he,
        smul_smul]
      congr 1
      simp only [phase_add]
      ring
    _ = A := (unitary_euler_balanced hA).symm

/-- Matrix-entry version, exposing the finite-register convention explicitly. -/
theorem euler_decomposition_ZXZ_apply (A : QubitMatrix) (hA : Aᴴ * A = 1)
    (i j : Fin 2) :
    (eulerGraph (eulerAngles A)).denote (qubitIndexEquiv i) (qubitIndexEquiv j) = A i j :=
  congrArg (fun M : QubitMatrix => M i j) (euler_decomposition_ZXZ A hA)

noncomputable def ofUnitaryOne (A : Operator 1 1) : ZX 1 1 :=
  eulerGraph (eulerAngles (qubitMatrix A))

theorem denote_ofUnitaryOne (A : Operator 1 1) (hA : Aᴴ * A = 1) :
    (ofUnitaryOne A).denote = A := by
  apply qubitMatrix_injective
  apply euler_decomposition_ZXZ
  simpa only [qubitMatrix_mul, qubitMatrix_conjTranspose, qubitMatrix_one] using
    congrArg qubitMatrix hA

theorem euler_global_factor_ne_zero (A : QubitMatrix) :
    phase (eulerAngles A).delta ≠ 0 := phase_ne_zero _

theorem zSpider_unitary (α : ℝ) :
    (zSpider 1 1 α).denoteᴴ * (zSpider 1 1 α).denote = 1 := by
  apply qubitMatrix_injective
  rw [qubitMatrix_mul, qubitMatrix_conjTranspose, qubitMatrix_zSpider, qubitMatrix_one]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  have h := phase_add (-α) α
  rw [neg_add_cancel, phase_zero, phase_neg] at h
  exact h.symm

theorem xSpider_unitary (α : ℝ) :
    (xSpider 1 1 α).denoteᴴ * (xSpider 1 1 α).denote = 1 := by
  have hz := zSpider_unitary α
  simp only [denote_xSpider, xSpiderMatrix, Matrix.conjTranspose_mul,
    hadamards_conjTranspose]
  calc
    _ = hadamards 1 * ((zSpider 1 1 α).denoteᴴ * (zSpider 1 1 α).denote) * hadamards 1 := by
      simp only [denote_zSpider]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (hadamards 1) (hadamards 1), hadamards_sq, Matrix.one_mul]
    _ = 1 := by rw [hz, Matrix.mul_one, hadamards_sq]

theorem compose_unitary {d e : ZX 1 1} (hd : d.denoteᴴ * d.denote = 1)
    (he : e.denoteᴴ * e.denote = 1) :
    (d.compose e).denoteᴴ * (d.compose e).denote = 1 := by
  rw [denote_compose, Matrix.conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc e.denoteᴴ e.denote, he, Matrix.one_mul, hd]

theorem zxz_unitary (α β γ : ℝ) : (zxz α β γ).denoteᴴ * (zxz α β γ).denote = 1 :=
  compose_unitary (compose_unitary (zSpider_unitary α) (xSpider_unitary β)) (zSpider_unitary γ)

theorem xzx_unitary (α β γ : ℝ) : (xzx α β γ).denoteᴴ * (xzx α β γ).denote = 1 :=
  compose_unitary (compose_unitary (xSpider_unitary α) (zSpider_unitary β)) (xSpider_unitary γ)

/-- A general XZX word transitions to canonical ZXZ parameters at every real angle. -/
theorem xzx_to_zxz (α β γ : ℝ) :
    Exact (xzx α β γ) (ofUnitaryOne (xzx α β γ).denote) :=
  (denote_ofUnitaryOne _ (xzx_unitary α β γ)).symm

/-- The color-dual transition retains the same nonzero scalar and covers every real angle. -/
theorem zxz_to_xzx (α β γ : ℝ) :
    Exact (zxz α β γ) (ofUnitaryOne (xzx α β γ).denote).colorSwap := by
  simpa only [xzx, zxz, colorSwap] using (xzx_to_zxz α β γ).colorSwap

/-- Color-dual Euler word with the global phase made explicit in its graph. -/
noncomputable def eulerGraphX (p : EulerAngles) : ZX 1 1 :=
  scale (phase p.delta) (xzx p.gamma p.beta p.alpha)

theorem eulerGraph_colorSwap (p : EulerAngles) :
    Exact (eulerGraph p).colorSwap (eulerGraphX p) := by
  simpa only [eulerGraph, eulerGraphX, zxz, xzx, colorSwap] using
    scale_colorSwap (phase p.delta) (zxz p.gamma p.beta p.alpha)

/-- Canonical parameter conversion, with no exceptional real-angle branches. -/
noncomputable def eulerTransitionAngles (α β γ : ℝ) : EulerAngles :=
  eulerAngles (qubitMatrix (xzx α β γ).denote)

theorem xzx_to_zxz_angles (α β γ : ℝ) :
    Exact (xzx α β γ) (eulerGraph (eulerTransitionAngles α β γ)) :=
  xzx_to_zxz α β γ

theorem zxz_to_xzx_angles (α β γ : ℝ) :
    Exact (zxz α β γ) (eulerGraphX (eulerTransitionAngles α β γ)) :=
  (zxz_to_xzx α β γ).trans (eulerGraph_colorSwap _)

/-- Every unitary one-wire diagram has the displayed nonzero Euler proportionality witness. -/
theorem unitaryDiagram_euler (d : ZX 1 1) (hd : d.denoteᴴ * d.denote = 1) :
    let p := eulerAngles (qubitMatrix d.denote)
    ProportionalBy (phase p.delta) d (zxz p.gamma p.beta p.alpha) := by
  dsimp only
  refine ⟨?_, phase_ne_zero _⟩
  have h := (denote_ofUnitaryOne d.denote hd).symm
  simpa only [ofUnitaryOne, eulerGraph, denote_scale] using h

end ZX
end VyZX
