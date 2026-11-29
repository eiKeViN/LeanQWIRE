/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VyZX.CoreRules.SpiderStatesBasic
public import VyZX.CoreRules.SpiderStateRepeats
public import VyZX.CoreRules.SpiderRules

/-! # Hadamard-basis states and exact two-color state interactions

The copied states are actual repeated diagrams, including the empty output.
Every phase parameter is real and unrestricted except the explicit phase-equality
premise used to recognize a computational-basis state.
-/
@[expose] public section
namespace VyZX
open SQIR
open scoped Matrix BigOperators
set_option backward.isDefEq.respectTransparency false

namespace ZX

/-- The normalized Hadamard-basis ket, with false selecting plus and true minus. -/
noncomputable def hadamardState (b : Bool) : ZX 0 1 :=
  if b then stateMinus else statePlus

theorem denote_hadamardState (b : Bool) (y : Register 1) (x : Register 0) :
    (hadamardState b).denote y x = hadamard (y 0) b := by
  cases b <;> cases hy : y 0 <;>
    simp [hadamardState, hadamard_entry, hy, neg_div, one_div]

theorem stateBit_colorSwap (b : Bool) : Exact (stateBit b).colorSwap (hadamardState b) := by
  cases b
  · exact state0_colorSwap
  · exact state1_colorSwap

theorem hadamardState_colorSwap (b : Bool) :
    Exact (hadamardState b).colorSwap (stateBit b) := by
  simpa only [colorSwap_colorSwap] using (stateBit_colorSwap b).colorSwap.symm

/-- Both directions of the normalized Hadamard basis change. -/
theorem box_stateBit (b : Bool) : Exact ((stateBit b).compose box) (hadamardState b) := by
  ext y x
  rw [compose_stateBit, denote_box, hadamards_one, denote_hadamardState]
  rfl

theorem box_hadamardState (b : Bool) :
    Exact ((hadamardState b).compose box) (stateBit b) := by
  have h := (box_stateBit b).symm.compose (Exact.refl box)
  exact h.trans (by
    rw [Exact, denote_compose, denote_compose, denote_box, ← Matrix.mul_assoc,
      hadamards_sq, Matrix.one_mul])

/-- Both colors are related by actual normalized Hadamard boxes at every boundary. -/
theorem xSpider_to_zSpider (n m : Nat) (α : ℝ) :
    Exact (xSpider n m α)
      (((box.nStack1 n).compose (zSpider n m α)).compose (box.nStack1 m)) := by
  simp only [Exact, denote_compose, denote_nStack1_box, denote_xSpider, denote_zSpider,
    xSpiderMatrix, Matrix.mul_assoc]

theorem zSpider_to_xSpider (n m : Nat) (α : ℝ) :
    Exact (zSpider n m α)
      (((box.nStack1 n).compose (xSpider n m α)).compose (box.nStack1 m)) := by
  simp only [Exact, denote_compose, denote_nStack1_box, denote_xSpider, denote_zSpider,
    xSpiderMatrix]
  simp only [← Matrix.mul_assoc]
  rw [hadamards_sq, Matrix.one_mul,
    Matrix.mul_assoc, hadamards_sq, Matrix.mul_one]

theorem repeatState_one (d : ZX 0 1) : Exact (repeatState d 1) d := by
  ext y x
  rw [denote_repeatState]
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one]
  congr 1
  · exact registerOneEquiv.left_inv y
  · exact Subsingleton.elim _ _

theorem denote_repeat_hadamardState (b : Bool) (n : Nat)
    (y : Register n) (x : Register 0) :
    (repeatState (hadamardState b) n).denote y x = xBasisAmplitude n b y := by
  simp [denote_repeatState, denote_hadamardState, xBasisAmplitude, constant]

/-- Red spiders copy normalized Hadamard-basis kets with the source's exact factor. -/
theorem xSpider_hadamardState (n : Nat) (α : ℝ) (b : Bool) :
    Exact ((hadamardState b).compose (xSpider 1 n α))
      (scale (if b then phase α else 1) (repeatState (hadamardState b) n)) := by
  ext y x
  rw [denote_compose, Matrix.mul_apply, sum_register_one, denote_scale]
  simp only [denote_xSpider, xSpiderMatrix_eq_dirac, xSpiderDirac,
    denote_hadamardState, denote_repeat_hadamardState, Matrix.smul_apply, smul_eq_mul]
  simp only [xBasisAmplitude_constant, pow_one]
  cases b <;> simp [hadamard_entry, constant] <;>
    field_simp <;> ring_nf <;> norm_num [sqrtTwo_sq]

/-- Green spiders applied to either normalized Hadamard-basis state. -/
theorem zSpider_hadamardState (n : Nat) (α : ℝ) (b : Bool) :
    Exact ((hadamardState b).compose (zSpider 1 n α))
      (scale (Real.sqrt 2 : ℂ)⁻¹ (zSpider 0 n (if b then Real.pi + α else α))) := by
  ext y x
  rw [denote_compose, denote_zSpider, zSpiderMatrix_mul, denote_scale]
  cases b <;>
    simp [denote_hadamardState, denote_zSpider, zSpiderMatrix, hadamard_entry,
      constant, phase_add, Matrix.smul_apply, eq_iff_true_of_subsingleton] <;>
      split_ifs <;> simp_all <;> ring

theorem xSpider_hadamard_eigen (α : ℝ) (b : Bool) :
    Exact ((hadamardState b).compose (xSpider 1 1 α))
      (scale (if b then phase α else 1) (hadamardState b)) :=
  (xSpider_hadamardState 1 α b).trans ((repeatState_one _).scale _)

theorem notGate_hadamardState (b : Bool) :
    Exact ((hadamardState b).compose notGate)
      (scale (if b then -1 else 1) (hadamardState b)) := by
  simpa only [notGate, phase_pi] using xSpider_hadamard_eigen Real.pi b

theorem zPi_hadamardState (b : Bool) :
    Exact ((hadamardState b).compose (zSpider 1 1 Real.pi)) (hadamardState (!b)) := by
  ext y x
  rw [denote_compose, denote_zSpider, zSpiderMatrix_mul]
  cases b <;> cases hy : y 0 <;>
    simp [denote_hadamardState, hadamard_entry, constant, hy,
      register_one_eq_constant_iff, neg_div, one_div]

theorem notGate_box :
    Exact (notGate.compose box) (box.compose (zSpider 1 1 Real.pi)) := by
  apply exact_of_stateBits
  intro b
  have hl := (notGate_stateBit b).compose (Exact.refl box)
  have hr := (box_stateBit b).compose (Exact.refl (zSpider 1 1 Real.pi))
  simpa only [Exact, denote_compose, Matrix.mul_assoc] using
    hl.trans ((box_stateBit (!b)).trans ((zPi_hadamardState b).symm.trans hr.symm))

theorem cup_notGate :
    Exact (xSpider 0 2 Real.pi) (cup.compose (wire.stack notGate)) := by
  ext y x
  let e := Register.splitAdd 1 1
  have h₀ (a b : Bool) : e.symm (constant 1 a, constant 1 b) 0 = a := by
    change ((e (e.symm (constant 1 a, constant 1 b))).1) 0 = a
    rw [e.apply_symm_apply]
    rfl
  have h₁ (a b : Bool) : e.symm (constant 1 a, constant 1 b) 1 = b := by
    change ((e (e.symm (constant 1 a, constant 1 b))).2) 0 = b
    rw [e.apply_symm_apply]
    rfl
  rw [denote_xSpider, xSpider_zero_two_pi, denote_compose, Matrix.mul_apply]
  rw [← e.symm.sum_comp]
  simp only [Fintype.sum_prod_type, sum_register_one]
  simp only [denote_stack, tensor_apply, denote_wire, denote_notGate, denote_cup,
    cupMatrix, show Register.splitAdd 1 1 = e from rfl, Equiv.apply_symm_apply,
    h₀, h₁, Matrix.one_apply, register_one_eq_constant_iff]
  have hy₀ : (e y).1 0 = y 0 := rfl
  have hy₁ : (e y).2 0 = y 1 := rfl
  cases h0 : y 0 <;> cases h1 : y 1 <;>
    simp [hy₀, hy₁, constant, h0, h1]

theorem conditional_notGate_stateBit (b c : Bool) :
    Exact ((stateBit c).compose (if b then notGate else wire)) (stateBit (xor c b)) := by
  cases b
  · simp [Exact, denote_compose]
  · simpa using notGate_stateBit c

theorem notGate_zSpider_stateBit (n : Nat) (α : ℝ) (b : Bool) :
    Exact (((stateBit b).compose notGate).compose (zSpider 1 n α))
      (scale (if b then 1 else phase α) (repeatState (stateBit (!b)) n)) := by
  have h := (notGate_stateBit b).compose (Exact.refl (zSpider 1 n α))
  have hc := (zSpider_stateBit n α (!b)).trans ((stateBit_nStack (!b) n).symm.scale _)
  exact h.trans (by cases b <;> simpa using hc)

theorem xSpider_nullary_scale (α : ℝ) :
    Exact (xSpider 0 0 α) (scale (1 + phase α) empty) := by
  simp [Exact, xSpider_nullary]

theorem zSpider_nullary_scale (α : ℝ) :
    Exact (zSpider 0 0 α) (scale (1 + phase α) empty) := by
  simp [Exact, zSpider_nullary]

/-- Two prepared bits select the corresponding entry of every rectangular diagram. -/
theorem compose_stateBits {n : Nat} (d : ZX 2 n) (b c : Bool)
    (y : Register n) (x : Register 0) :
    (((stateBit b).stack (stateBit c)).compose d).denote y x =
      d.denote y ((Register.splitAdd 1 1).symm (constant 1 b, constant 1 c)) := by
  rw [denote_compose, Matrix.mul_apply, ← (Register.splitAdd 1 1).symm.sum_comp]
  cases b <;> cases c <;>
    simp [Fintype.sum_prod_type, sum_register_one, denote_stack, tensor_apply,
      denote_stateBit, constant]

/-- The green merge preserves equal bits, including its exact zero on unequal bits. -/
theorem zSpider_stateBits (b c : Bool) (α : ℝ) :
    Exact (((stateBit b).stack (stateBit c)).compose (zSpider 2 1 α))
      (scale (if b && c then phase α else if b || c then 0 else 1) (stateBit b)) := by
  ext y x
  rw [compose_stateBits, denote_zSpider, denote_scale]
  have hs (a : Bool) :
      (Register.splitAdd 1 1).symm (constant 1 b, constant 1 c) = constant 2 a ↔
        b = a ∧ c = a := by
    rw [← (Register.splitAdd 1 1).injective.eq_iff, Equiv.apply_symm_apply]
    change (constant 1 b, constant 1 c) = (constant 1 a, constant 1 a) ↔ _
    simp [Prod.ext_iff, funext_iff, constant]
  cases b <;> cases c <;> cases hy : y 0 <;>
    simp [zSpiderMatrix, hs, denote_stateBit, register_one_eq_constant_iff,
      Matrix.smul_apply, hy]

/-- Red merging of two computational bits retains its essential factor one half. -/
theorem xSpider_stateBits (b c : Bool) (α : ℝ) :
    Exact (((stateBit b).stack (stateBit c)).compose (xSpider 2 1 α))
      (scale (1 / 2 : ℂ) (xSpider 0 1 (if xor b c then α + Real.pi else α))) := by
  ext y x
  rw [compose_stateBits, denote_xSpider, denote_scale, denote_xSpider]
  simp only [xSpiderMatrix_eq_dirac, xSpiderDirac, Matrix.smul_apply, smul_eq_mul]
  have h₀ : ((Register.splitAdd 1 1).symm (constant 1 b, constant 1 c)) 0 = b := by rfl
  have h₁ : ((Register.splitAdd 1 1).symm (constant 1 b, constant 1 c)) 1 = c := by rfl
  have hs₄ : (Real.sqrt 2 : ℂ) ^ 4 = 4 := by
    calc
      _ = ((Real.sqrt 2 : ℂ) ^ 2) ^ 2 := by ring
      _ = 4 := by rw [sqrtTwo_sq]; norm_num
  cases b <;> cases c <;> cases hy : y 0 <;>
    simp [xBasisAmplitude, Fin.prod_univ_succ, hadamard_entry, h₀, h₁,
      phase_add, hy] <;>
    simp only [invSqrtTwo_as_div] <;> field_simp <;>
    ring_nf <;> norm_num [sqrtTwo_sq, hs₄] <;> ring

/-- A phase equality, rather than an angle equality, suffices to recognize either bit. -/
theorem xSpider_phase_basis (α : ℝ) (b : Bool)
    (h : phase α = phase (if b then Real.pi else 0)) :
    Exact (xSpider 0 1 α) (scale (Real.sqrt 2 : ℂ) (stateBit b)) := by
  apply xSpider_phase_state
  cases b <;> simpa using h

theorem xSpider_phase_basis_normalized (α : ℝ) (b : Bool)
    (h : phase α = phase (if b then Real.pi else 0)) :
    Exact (scale (Real.sqrt 2 : ℂ)⁻¹ (xSpider 0 1 α)) (stateBit b) := by
  exact ((xSpider_phase_basis α b h).scale _).trans (by
    simp only [Exact, denote_scale, smul_smul, inv_mul_cancel₀ sqrtTwo_ne_zero, one_smul])

noncomputable def hadamardXZX : ZX 1 1 :=
  ((xSpider 1 1 (Real.pi / 2)).compose (zSpider 1 1 (Real.pi / 2))).compose
    (xSpider 1 1 (Real.pi / 2))

theorem box_decomposition_XZX :
    Exact box (scale ((1 - Complex.I) / (Real.sqrt 2 : ℂ)) hadamardXZX) := by
  have h := box_decomposition_ZXZ.colorSwap
  exact h.trans (by
    simpa only [hadamardZXZ, hadamardXZX, colorSwap] using
      scale_colorSwap ((1 - Complex.I) / (Real.sqrt 2 : ℂ)) hadamardZXZ)

end ZX
end VyZX
