/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.Examples.BernsteinVazirani
public import SQIR.Examples.Wiesner.Basic
public import SQIR.Syntax.ProgramGates
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! # Grover search: physical reflection and exact amplitude amplification

Source: SQIR `examples/examples/Grover.v` at
`134fb942265091baa3e3972f78f72da41827351f`.
The source reflection is I−2|uniform⟩⟨uniform|; exact amplitudes therefore retain
an iteration-dependent scalar (-1)^i.
-/

@[expose] public section
namespace SQIR.Examples.Grover
open scoped BigOperators
set_option backward.isDefEq.respectTransparency false

/-- A physical multi-controlled Z, with the last wire as its target. -/
noncomputable def phaseAll : (n : Nat) → UnitaryProgram (n+1)
  | 0 => Circuit.toProgram [.z 0]
  | n+1 => (phaseAll n).controlled

private theorem register_eq_succ {n : Nat} (x y : Register (n+1)) :
    x = y ↔ x 0 = y 0 ∧ (fun q : Fin n => x q.succ) = (fun q => y q.succ) := by
  constructor
  · intro h; subst y; simp
  · rintro ⟨h0,ht⟩
    funext q
    refine Fin.cases h0 (fun j => congrFun ht j) q

private theorem register_all_succ {n : Nat} (x : Register (n+1)) :
    (∀ q, x q = true) ↔ x 0 = true ∧ ∀ q : Fin n, x q.succ = true := by
  constructor
  · intro h; exact ⟨h 0, fun q => h q.succ⟩
  · rintro ⟨h0,ht⟩ q
    exact Fin.cases h0 ht q

/-- The native control tree supplies the intended full-register phase, not an assumed oracle. -/
theorem phaseAll_matrix (n : Nat) (x y : Register (n+1)) :
    (phaseAll n).matrix.val x y =
      if x = y then (if ∀ q, x q = true then (-1 : ℂ) else 1) else 0 := by
  induction n with
  | zero =>
    have hx : x = fun _ => x 0 := by funext q; congr 1; apply Fin.ext; omega
    have hy : y = fun _ => y 0 := by funext q; congr 1; apply Fin.ext; omega
    rw [hx,hy]
    cases hxb : x 0 <;> cases hyb : y 0 <;>
      simp [phaseAll, Circuit.toProgram_matrix, Circuit.matrix_cons, Gate.matrix,
        Matrix.unitaryAt_apply, qubitUnitary, Qubit.Z, finTwoEquiv, funext_iff]
  | succ n ih =>
    simp only [phaseAll, UnitaryProgram.matrix, Matrix.unitaryTransport_apply,
      Register.splitSucc, Equiv.coe_fn_mk]
    simp only [register_eq_succ (n := n+1), register_all_succ (n := n+1)]
    cases hx : x 0 <;> cases hy : y 0 <;>
      simp [ih,Matrix.one_apply]

/-- Actual X on every coordinate, generated as independent one-qubit programs. -/
noncomputable def allX (n : Nat) : UnitaryProgram n :=
  Wiesner.circuit n (fun _ => true) (fun _ => false) (fun _ => false)

/-- Complement every labeled bit. -/
def complement {n : Nat} : Equiv.Perm (Register n) where
  toFun x q := !(x q)
  invFun x q := !(x q)
  left_inv x := by funext q; simp
  right_inv x := by funext q; simp

/-- The actual X layer transports every basis assignment to its bitwise complement. -/
theorem allX_matrix (n : Nat) : (allX n).matrix = Matrix.unitaryPerm complement := by
  apply Subtype.ext
  ext x y
  rw [allX, Wiesner.matrix_entry]
  simp only [Wiesner.localUnitary, Bool.false_eq_true, ↓reduceIte,
    one_mul, qubitUnitary]
  simp only [Matrix.unitaryPerm_apply]
  have hl (a b : Bool) : Qubit.X.val (finTwoEquiv.symm a) (finTwoEquiv.symm b) =
      if a = !b then (1 : ℂ) else 0 := by
    cases a <;> cases b <;> simp [Qubit.X,finTwoEquiv]
  simp only [Matrix.submatrix_apply, hl]
  by_cases h : x = complement y
  · have hq (q : Fin n) : x q = !(y q) := congrFun h q
    have he : complement.symm x = y := by
      change (fun q => !(x q)) = y
      simpa only [complement, Equiv.coe_fn_mk, Bool.not_not] using congrArg complement h
    simp only [hq, ite_true, Finset.prod_const_one, he]
  · obtain ⟨q,hq⟩ := Function.ne_iff.mp h
    have he : complement.symm x ≠ y := by
      intro he
      apply h
      simpa using congrArg complement he
    have hq' : x q ≠ !(y q) := hq
    rw [Finset.prod_eq_zero (Finset.mem_univ q) (by simp [hq'])]
    simp [he]

/-- Reflect the all-zero basis state using actual X layers and a controlled Z tree. -/
noncomputable def phaseZero (n : Nat) : UnitaryProgram (n+1) :=
  .seq (allX (n+1)) (.seq (phaseAll n) (allX (n+1)))

/-- Physical Hadamard/reflection/Hadamard diffusion circuit. -/
noncomputable def diffusion (n : Nat) : UnitaryProgram (n+1) :=
  .seq (BernsteinVazirani.hadamards (n+1))
    (.seq (phaseZero n) (BernsteinVazirani.hadamards (n+1)))

/-- The actual controlled phase network negates precisely the all-zero basis vector. -/
theorem phaseZero_matrix (n : Nat) :
    (phaseZero n).matrix.val = Matrix.diagonal (fun x : Register (n+1) =>
      if x = (fun _ => false) then (-1 : ℂ) else 1) := by
  have hd : (phaseAll n).matrix.val = Matrix.diagonal (fun x =>
      if ∀ q, x q = true then (-1 : ℂ) else 1) := by
    ext x y
    rw [phaseAll_matrix]
    by_cases h : x = y
    · subst y; simp
    · simp [h]
  ext x y
  simp only [phaseZero, UnitaryProgram.matrix, allX_matrix, Matrix.UnitaryGroup.mul_val,
    hd]
  rw [Matrix.mul_assoc, Matrix.unitaryPerm_mul_apply, Matrix.diagonal_mul]
  have hzero : (∀ q, (complement.symm x) q = true) ↔ x = fun _ => false := by
    simp [complement, funext_iff]
  simp only [hzero, Matrix.unitaryPerm_apply]
  change (if x = (fun _ => false) then (-1 : ℂ) else 1) *
    (1 : Matrix (Register (n+1)) _ ℂ) (complement.symm (complement.symm x)) y = _
  have hc : complement.symm (complement.symm x) = x := by
    funext q
    exact Bool.not_not _
  rw [hc]
  by_cases h : x = y
  · subst y; simp
  · simp [h]

private theorem hadamards_sq (n : Nat) :
    (BernsteinVazirani.hadamards n).matrix * (BernsteinVazirani.hadamards n).matrix = 1 := by
  rw [BernsteinVazirani.hadamards_matrix]
  induction n with
  | zero => simp [Register.tensorRepeat]
  | succ n ih =>
    simp only [Register.tensorRepeat, ← Matrix.unitaryTransport_mul, ← Matrix.unitaryTensor_mul,
      ih, ← qubitUnitary_mul, Qubit.H_sq, qubitUnitary_one,
      Matrix.unitaryTensor_one, Matrix.unitaryTransport_one]

/-- Uniform-state amplitudes generated by the physical full Hadamard layer. -/
noncomputable def uniform (n : Nat) : Register n → ℂ :=
  fun x => (BernsteinVazirani.hadamards n).matrix.val x (fun _ => false)

private theorem hadamard_row_zero (n : Nat) (x : Register n) :
    (BernsteinVazirani.hadamards n).matrix.val (fun _ => false) x = uniform n x := by
  simp only [uniform, BernsteinVazirani.hadamards_entry]
  apply Finset.prod_congr rfl
  intro q _
  cases x q <;> simp [qubitUnitary,Qubit.H,finTwoEquiv]

/-- The actual diffusion circuit is the rank-one reflection used in the pinned source. -/
theorem diffusion_matrix (n : Nat) (x y : Register (n+1)) :
    (diffusion n).matrix.val x y =
      (if x = y then 1 else 0) - 2 * uniform (n+1) x * uniform (n+1) y := by
  have hd : (phaseZero n).matrix.val =
      1 - (2 : ℂ) • Matrix.single (fun _ => false) (fun _ => false) 1 := by
    rw [phaseZero_matrix]
    ext a b
    by_cases h : a = b
    · subst b
      by_cases hz : a = fun _ => false
      · subst a; norm_num [Matrix.single]
      · simp [Matrix.single, hz, Ne.symm hz]
    · by_cases ha : a = fun _ => false
      · subst a; simp [Matrix.single, h]
      · simp [Matrix.single, h, Ne.symm ha]
  have hs := congrArg (fun U : Matrix.unitaryGroup (Register (n+1)) ℂ => U.val)
    (hadamards_sq (n+1))
  simp only [Matrix.UnitaryGroup.mul_val, Matrix.UnitaryGroup.one_val] at hs
  simp only [diffusion, UnitaryProgram.matrix, Matrix.UnitaryGroup.mul_val, hd]
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hs]
  rw [Matrix.mul_smul, Matrix.smul_mul]
  simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]
  simp only [Matrix.mul_apply, Matrix.single, Matrix.of_apply, ite_and, mul_ite, mul_zero, mul_one, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [hadamard_row_zero]
  simp only [uniform, mul_assoc]

private theorem sqrt_two_pow (n : Nat) : Real.sqrt ((2 : ℝ)^n) = Real.sqrt 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, Real.sqrt_mul (by positivity), ih, pow_succ]

/-- Physical preparation gives the standard normalized uniform amplitudes. -/
theorem uniform_const (n : Nat) (x : Register n) :
    uniform n x = ((Real.sqrt ((2 : ℝ)^n))⁻¹ : ℝ) := by
  simp only [uniform, BernsteinVazirani.hadamards_entry]
  have hl (q : Fin n) : (qubitUnitary Qubit.H).val (x q) false = (Real.sqrt 2 : ℂ)⁻¹ := by
    cases x q <;> simp [qubitUnitary,Qubit.H,finTwoEquiv]
  simp only [hl, Finset.prod_const, Finset.card_univ, Fintype.card_fin, sqrt_two_pow,
    Complex.ofReal_inv, Complex.ofReal_pow, inv_pow]

/-- Action of the actual diffusion circuit on any input amplitudes. -/
theorem diffusion_action (n : Nat) (v : Register (n+1) → ℂ) (x : Register (n+1)) :
    (diffusion n).matrix.val.mulVec v x =
      v x - (2 / ((2 : ℂ)^(n+1))) * ∑ y, v y := by
  simp only [Matrix.mulVec, dotProduct, diffusion_matrix, sub_mul, Finset.sum_sub_distrib,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  simp_rw [uniform_const]
  have hs : (Real.sqrt ((2 : ℝ)^(n+1)) : ℂ)^2 = (2 : ℂ)^(n+1) := by
    exact_mod_cast Real.sq_sqrt (show 0 ≤ (2 : ℝ)^(n+1) by positivity)
  have hcoef : (2 : ℂ) * (((Real.sqrt ((2 : ℝ)^(n+1)))⁻¹ : ℝ) : ℂ) *
      (((Real.sqrt ((2 : ℝ)^(n+1)))⁻¹ : ℝ) : ℂ) = 2 / (2 : ℂ)^(n+1) := by
    simp only [Complex.ofReal_inv]
    rw [mul_assoc, ← pow_two, inv_pow, hs]
    rfl
  simp_rw [hcoef]
  rw [← Finset.mul_sum]

end SQIR.Examples.Grover
