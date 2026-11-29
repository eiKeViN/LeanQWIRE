/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VyZX.CoreData.XSpiderSemantics
public import VyZX.CoreRules.Wires

/-! # Same-color spider fusion and phase equations

Fusion requires a positive number of connected wires. Empty boundaries are still
allowed on either external side; zero connecting wires have different semantics.
-/
@[expose] public section
namespace VyZX
open scoped Matrix BigOperators
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000

/-- Green-spider fusion across any positive number of connecting wires. -/
theorem zSpider_fusion (n k m : Nat) (hk : 0 < k) (α β : ℝ) :
    zSpiderMatrix k m β * zSpiderMatrix n k α = zSpiderMatrix n m (α + β) := by
  classical
  ext y x
  rw [mul_zSpiderMatrix]
  have h01 : constant k false ≠ constant k true := by
    simp [constant_false_eq_true_iff, Nat.ne_of_gt hk]
  have h10 := Ne.symm h01
  simp only [zSpiderMatrix, h01, h10, and_false, ite_false,
    and_true, phase_add]
  split_ifs <;> simp_all <;> ring

/-- Hadamard conjugation transfers positive-connection fusion to the red spiders. -/
theorem xSpider_fusion (n k m : Nat) (hk : 0 < k) (α β : ℝ) :
    xSpiderMatrix k m β * xSpiderMatrix n k α = xSpiderMatrix n m (α + β) := by
  simp only [xSpiderMatrix, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (hadamards k), hadamards_sq]
  simp only [Matrix.one_mul]
  rw [← Matrix.mul_assoc (zSpiderMatrix k m β), zSpider_fusion n k m hk α β]

/-- Constant registers respect every contiguous boundary split. -/
@[simp] theorem splitAdd_constant (n m : Nat) (b : Bool) :
    SQIR.Register.splitAdd n m (constant (n + m) b) = (constant n b, constant m b) := by
  apply Prod.ext <;> funext q <;> rfl

/-- A split register is uniformly `b` precisely when both components are. -/
theorem constant_split_iff (n m : Nat) (x : SQIR.Register (n + m)) (b : Bool) :
    x = constant (n + m) b ↔
      (SQIR.Register.splitAdd n m x).1 = constant n b ∧
      (SQIR.Register.splitAdd n m x).2 = constant m b := by
  rw [← (SQIR.Register.splitAdd n m).injective.eq_iff, splitAdd_constant, Prod.mk.injEq]

/-- Entry of an identity at a constant row, oriented for sparse contractions. -/
theorem one_constant_apply (n : Nat) (b : Bool) (x : SQIR.Register n) :
    (1 : Operator n n) (constant n b) x = if x = constant n b then 1 else 0 := by
  classical
  simp only [Matrix.one_apply, eq_comm]

theorem tensor_constant_right {n k : Nat} (A : Operator n k) (q : Nat)
    (b : Bool) (x : SQIR.Register (n + q)) :
    tensor A (1 : Operator q q) (constant (k + q) b) x =
      A (constant k b) (SQIR.Register.splitAdd n q x).1 *
        (if (SQIR.Register.splitAdd n q x).2 = constant q b then 1 else 0) := by
  classical
  change A (constant k b) _ * (1 : Operator q q) (constant q b) _ = _
  rw [one_constant_apply]

theorem tensor_constant_left {n k : Nat} (A : Operator n k) (q : Nat)
    (b : Bool) (x : SQIR.Register (q + n)) :
    tensor (1 : Operator q q) A (constant (q + k) b) x =
      (if (SQIR.Register.splitAdd q n x).1 = constant q b then 1 else 0) *
        A (constant k b) (SQIR.Register.splitAdd q n x).2 := by
  classical
  change (1 : Operator q q) (constant q b) _ * A (constant k b) _ = _
  rw [one_constant_apply]

/-- Right spectators can be absorbed when at least one wire connects the spiders. -/
theorem zSpider_dominated_right (n k q m : Nat) (hk : 0 < k) (α β : ℝ) :
    zSpiderMatrix (k + q) m β * tensor (zSpiderMatrix n k α) (1 : Operator q q) =
      zSpiderMatrix (n + q) m (α + β) := by
  classical
  ext y x
  rw [zSpiderMatrix_mul]
  have h01 : constant k false ≠ constant k true := by
    simp [constant_false_eq_true_iff, Nat.ne_of_gt hk]
  have h10 := Ne.symm h01
  simp only [tensor_constant_right, zSpiderMatrix, h01, h10,
    false_and, true_and, ite_false, phase_add]
  simp only [constant_split_iff]
  simp only [ite_and, mul_ite, mul_zero, mul_one, zero_add, add_zero]
  split_ifs <;> ring

/-- Left spectators have the same absorption law. -/
theorem zSpider_dominated_left (q n k m : Nat) (hk : 0 < k) (α β : ℝ) :
    zSpiderMatrix (q + k) m β * tensor (1 : Operator q q) (zSpiderMatrix n k α) =
      zSpiderMatrix (q + n) m (α + β) := by
  classical
  ext y x
  rw [zSpiderMatrix_mul]
  have h01 : constant k false ≠ constant k true := by
    simp [constant_false_eq_true_iff, Nat.ne_of_gt hk]
  have h10 := Ne.symm h01
  simp only [tensor_constant_left, zSpiderMatrix, h01, h10,
    false_and, true_and, ite_false, phase_add]
  simp only [constant_split_iff]
  simp only [ite_and, mul_ite, ite_mul, mul_zero, zero_mul, one_mul, mul_one, zero_add, add_zero]
  split_ifs <;> ring

/-- Split both outgoing legs and distribute three arbitrary phases. -/
theorem zSpider_add_right (n m o : Nat) (α β γ : ℝ) :
    tensor (zSpiderMatrix 1 m α) (zSpiderMatrix 1 o γ) * zSpiderMatrix n 2 β =
      zSpiderMatrix n (m + o) (α + β + γ) := by
  classical
  ext y x
  rw [mul_zSpiderMatrix]
  have hf : (SQIR.Register.splitAdd 1 1 (constant 2 false)) =
      (constant 1 false, constant 1 false) := splitAdd_constant 1 1 false
  have ht : (SQIR.Register.splitAdd 1 1 (constant 2 true)) =
      (constant 1 true, constant 1 true) := splitAdd_constant 1 1 true
  have h01 : constant 1 false ≠ constant 1 true := by decide
  have h10 := Ne.symm h01
  simp only [tensor_apply, hf, ht, zSpiderMatrix, h01, h10,
    and_false, and_true, ite_false, phase_add]
  simp only [constant_split_iff]
  split_ifs <;> simp_all <;> ring

/-- Transposition gives the corresponding two-input splitting rule. -/
theorem zSpider_add_left (n m o : Nat) (α β γ : ℝ) :
    zSpiderMatrix 2 o β * tensor (zSpiderMatrix n 1 α) (zSpiderMatrix m 1 γ) =
      zSpiderMatrix (n + m) o (α + β + γ) := by
  have h := congrArg Matrix.transpose (zSpider_add_right o n m α β γ)
  simpa only [Matrix.transpose_mul, tensor_transpose, zSpiderMatrix_transpose] using h

namespace ZX

theorem z_absolute_fusion (n k m : Nat) (hk : 0 < k) (α β : ℝ) :
    Exact ((ZX.zSpider n k α).compose (ZX.zSpider k m β))
      (ZX.zSpider n m (α + β)) := zSpider_fusion n k m hk α β

theorem x_absolute_fusion (n k m : Nat) (hk : 0 < k) (α β : ℝ) :
    Exact ((ZX.xSpider n k α).compose (ZX.xSpider k m β))
      (ZX.xSpider n m (α + β)) := xSpider_fusion n k m hk α β

/-- No unconditional zero-connector fusion law exists, even for two nullary green spiders. -/
theorem z_zero_connection_not_fusion :
    ¬ Exact ((ZX.zSpider 0 0 0).compose (ZX.zSpider 0 0 0)) (ZX.zSpider 0 0 0) := by
  intro h
  have h' := congrArg (fun A : Operator 0 0 => A (constant 0 false) (constant 0 false)) h
  norm_num [denote, Matrix.mul_apply, zSpiderMatrix_zero_zero] at h'

/-- Splitting a spider through one new leg remains valid when either external arity is zero. -/
theorem z_split_left (n m : Nat) (α : ℝ) :
    Exact ((ZX.zSpider n 1 α).compose (ZX.zSpider 1 m 0)) (ZX.zSpider n m α) := by
  simpa using z_absolute_fusion n 1 m (by omega) α 0

theorem z_split_right (n m : Nat) (α : ℝ) :
    Exact ((ZX.zSpider n 1 0).compose (ZX.zSpider 1 m α)) (ZX.zSpider n m α) := by
  simpa using z_absolute_fusion n 1 m (by omega) 0 α

theorem x_split_left (n m : Nat) (α : ℝ) :
    Exact ((ZX.xSpider n 1 α).compose (ZX.xSpider 1 m 0)) (ZX.xSpider n m α) := by
  simpa using x_absolute_fusion n 1 m (by omega) α 0

theorem x_split_right (n m : Nat) (α : ℝ) :
    Exact ((ZX.xSpider n 1 0).compose (ZX.xSpider 1 m α)) (ZX.xSpider n m α) := by
  simpa using x_absolute_fusion n 1 m (by omega) 0 α

end ZX

/-- Equality of phase values is the only phase-dependent premise in green semantics. -/
theorem zSpider_phase_congr (n m : Nat) {α β : ℝ} (h : phase α = phase β) :
    zSpiderMatrix n m α = zSpiderMatrix n m β := by
  ext y x
  simp only [zSpiderMatrix, h]

theorem xSpider_phase_congr (n m : Nat) {α β : ℝ} (h : phase α = phase β) :
    xSpiderMatrix n m α = xSpiderMatrix n m β := by
  simp only [xSpiderMatrix, zSpider_phase_congr n m h]

/-- Angles differing by any integer multiple of 2π have exactly the same phase. -/
theorem phase_int_two_pi (α : ℝ) (k : ℤ) :
    phase (α + (k : ℝ) * (2 * Real.pi)) = phase α := by
  rw [phase_add]
  have h : phase ((k : ℝ) * (2 * Real.pi)) = 1 := by
    simpa only [phase, Complex.ofReal_mul, Complex.ofReal_intCast,
      Complex.ofReal_ofNat, mul_assoc] using Complex.exp_int_mul_two_pi_mul_I k
  rw [h, mul_one]

theorem zSpider_phase_periodic (n m : Nat) (α : ℝ) (k : ℤ) :
    zSpiderMatrix n m (α + (k : ℝ) * (2 * Real.pi)) = zSpiderMatrix n m α :=
  zSpider_phase_congr n m (phase_int_two_pi α k)

theorem xSpider_phase_periodic (n m : Nat) (α : ℝ) (k : ℤ) :
    xSpiderMatrix n m (α + (k : ℝ) * (2 * Real.pi)) = xSpiderMatrix n m α :=
  xSpider_phase_congr n m (phase_int_two_pi α k)

namespace ZX

theorem z_phase_congr (n m : Nat) {α β : ℝ} (h : phase α = phase β) :
    Exact (zSpider n m α) (zSpider n m β) := zSpider_phase_congr n m h

theorem x_phase_congr (n m : Nat) {α β : ℝ} (h : phase α = phase β) :
    Exact (xSpider n m α) (xSpider n m β) := xSpider_phase_congr n m h

theorem z_phase_periodic (n m : Nat) (α : ℝ) (k : ℤ) :
    Exact (zSpider n m (α + (k : ℝ) * (2 * Real.pi))) (zSpider n m α) :=
  zSpider_phase_periodic n m α k

theorem x_phase_periodic (n m : Nat) (α : ℝ) (k : ℤ) :
    Exact (xSpider n m (α + (k : ℝ) * (2 * Real.pi))) (xSpider n m α) :=
  xSpider_phase_periodic n m α k

end ZX

end VyZX
