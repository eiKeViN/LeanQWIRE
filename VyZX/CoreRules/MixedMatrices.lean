/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VyZX.CoreRules.StateRules
public import VyZX.CoreData.Transformations

/-! # General mixed-color contractions

Rank-two product-state semantics expose the exact factor lost when two internal
wires join opposite-colored spiders. All external and internal arities include zero.
-/
@[expose] public section
namespace VyZX
open scoped Matrix BigOperators
set_option backward.isDefEq.respectTransparency false

theorem xBasisAmplitude_constant (n : Nat) (b c : Bool) :
    xBasisAmplitude n b (constant n c) = hadamard c b ^ n := by
  simp [xBasisAmplitude, constant]

theorem xBasisAmplitude_split (a c : Nat) (b : Bool) (x : SQIR.Register (a+c)) :
    xBasisAmplitude (a+c) b x =
      xBasisAmplitude a b (SQIR.Register.splitAdd a c x).1 *
      xBasisAmplitude c b (SQIR.Register.splitAdd a c x).2 := by
  unfold xBasisAmplitude
  rw [Fin.prod_univ_add]
  rfl

theorem hadamard_entry_sq (a b : Bool) : hadamard a b ^ 2 = (1 / 2 : ℂ) := by
  cases a <;> cases b <;> simp [hadamard_entry]
  all_goals field_simp
  all_goals first | linear_combination sqrtTwo_sq | linear_combination -sqrtTwo_sq

theorem hadamard_entry_pow_add_two (n : Nat) (a b : Bool) :
    hadamard a b ^ (n + 2) = (1 / 2 : ℂ) * hadamard a b ^ n := by
  rw [pow_add, hadamard_entry_sq]
  ring

/-- Removing two connecting mixed-color wires contributes exactly one half. -/
theorem mixed_hopf_step (n m o : Nat) (α β : ℝ) :
    xSpiderMatrix (m + 2) o β * zSpiderMatrix n (m + 2) α =
      (1 / 2 : ℂ) • (xSpiderMatrix m o β * zSpiderMatrix n m α) := by
  ext y x
  simp only [mul_zSpiderMatrix, xSpiderMatrix_eq_dirac, xSpiderDirac,
    xBasisAmplitude_constant, hadamard_entry_pow_add_two, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> ring

/-- Every number of mixed-color connecting wires reduces to its parity, at all arities. -/
theorem mixed_hopf_mod (n m o : Nat) (α β : ℝ) :
    xSpiderMatrix m o β * zSpiderMatrix n m α =
      (1 / 2 : ℂ) ^ (m / 2) •
        (xSpiderMatrix (m % 2) o β * zSpiderMatrix n (m % 2) α) := by
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more m ih₀ ih₁ =>
      have hd : (m + 2) / 2 = m / 2 + 1 := by omega
      have hm : (m + 2) % 2 = m % 2 := by omega
      have he := congrArg (fun k => xSpiderMatrix k o β * zSpiderMatrix n k α) hm
      change xSpiderMatrix (m + 2) o β * zSpiderMatrix n (m + 2) α = _
      rw [mixed_hopf_step, ih₀]
      rw [he]
      simp only [hd, pow_succ, smul_smul, mul_comm]

namespace ZX

theorem hopf_mod_zx (n m o : Nat) (α β : ℝ) :
    ProportionalBy ((1 / 2 : ℂ) ^ (m / 2))
      ((zSpider n m α).compose (xSpider m o β))
      ((zSpider n (m % 2) α).compose (xSpider (m % 2) o β)) := by
  refine ⟨mixed_hopf_mod n m o α β, pow_ne_zero _ (by norm_num)⟩

theorem hopf_mod_xz (n m o : Nat) (α β : ℝ) :
    ProportionalBy ((1 / 2 : ℂ) ^ (m / 2))
      ((xSpider n m α).compose (zSpider m o β))
      ((xSpider n (m % 2) α).compose (zSpider (m % 2) o β)) := by
  simpa only [colorSwap] using (hopf_mod_zx n m o α β).colorSwap

end ZX
end VyZX
