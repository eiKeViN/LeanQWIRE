/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.Examples.BernsteinVazirani

/-! # Simon's quantum sampling circuit

Counterpart of `examples/examples/Simon.v` at SQIR revision
`134fb942265091baa3e3972f78f72da41827351f`. The classical recovery of the secret
from repeated samples is outside the source and this module. Register coordinates are explicit.
-/

@[expose] public section
namespace SQIR.Examples.Simon
open scoped BigOperators
set_option backward.isDefEq.respectTransparency false

abbrev zero (n : Nat) : Register n := fun _ => false

def xor {n : Nat} (x s : Register n) : Register n := fun q => x q ^^ s q

/-- Real binary Fourier character, equal to minus one to the binary inner product. -/
def character {n : Nat} (y x : Register n) : ℝ :=
  ∏ q, if y q && x q then -1 else 1

noncomputable def scale (n : Nat) : ℝ := (2 ^ n : ℝ)⁻¹

def join {n : Nat} (x z : Register n) : Register (n + n) :=
  (Register.splitAdd n n).symm (x,z)

/-- Only the clean-target action of the oracle is assumed; all other inputs are unconstrained. -/
def IntegerOracle {n : Nat} (U : UnitaryProgram (n+n)) (f : Register n → Register n) : Prop :=
  ∀ x, U.matrix.val.mulVec (Pi.single (join x (zero n)) 1) = Pi.single (join x (f x)) 1

/-- Apply physical Hadamards to the first n wires and identity to the target. -/
noncomputable def layer (n : Nat) : UnitaryProgram (n+n) :=
  .par (BernsteinVazirani.hadamards n) (.skip n)

/-- One oracle call between the two interference layers. -/
noncomputable def circuit {n : Nat} (U : UnitaryProgram (n+n)) : UnitaryProgram (n+n) :=
  .seq (layer n) (.seq U (layer n))

/-- Exact real joint amplitude after the oracle query and interference. -/
noncomputable def amplitude {n : Nat} (f : Register n → Register n) (y z : Register n) : ℝ :=
  scale n * ∑ x, if f x = z then character y x else 0

/-- Probability of observing y in the input register, discarding the target register. -/
noncomputable def probability {n : Nat} (U : UnitaryProgram (n+n)) (y : Register n) : ℝ :=
  ∑ z, Complex.normSq ((circuit U).matrix.val (join y z) (join (zero n) (zero n)))

theorem character_sq {n : Nat} (y x : Register n) : character y x * character y x = 1 := by
  rw [character, ← Finset.prod_mul_distrib]
  have : ∀ q : Fin n,
      (if y q && x q then (-1 : ℝ) else 1) * (if y q && x q then -1 else 1) = 1 := by
    intro q; split_ifs <;> norm_num
  simp_rw [this]
  simp

theorem character_xor {n : Nat} (y x s : Register n) :
    character y (xor x s) = character y x * character y s := by
  rw [character, character, character, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro q _
  have h (a b c : Bool) :
      (if a && (b ^^ c) then (-1 : ℝ) else 1) =
      (if a && b then -1 else 1) * (if a && c then -1 else 1) := by
    cases a <;> cases b <;> cases c <;> norm_num
  exact h (y q) (x q) (s q)

theorem character_symm {n : Nat} (x y : Register n) : character x y = character y x := by
  simp only [character, Bool.and_comm]

@[simp] theorem character_zero {n : Nat} (y : Register n) : character y (zero n) = 1 := by
  simp [character, zero]

private theorem hadamard_entry {n : Nat} (y x : Register n) :
    (BernsteinVazirani.hadamards n).matrix.val y x =
      (Real.sqrt (1/2) : ℂ)^n * (character y x : ℂ) := by
  rw [BernsteinVazirani.hadamards_entry]
  have hlocal (a b : Bool) : (qubitUnitary Qubit.H).val a b =
      (Real.sqrt (1/2) : ℂ) * (if a && b then (-1 : ℂ) else 1) := by
    cases a <;> cases b <;> simp [qubitUnitary, Qubit.H, finTwoEquiv]
  simp_rw [hlocal]
  rw [Finset.prod_mul_distrib]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  simp only [character, Complex.ofReal_prod]
  apply Finset.prod_congr rfl
  intro q _
  split_ifs <;> simp

private theorem root_scale (n : Nat) :
    (Real.sqrt (1/2) : ℂ)^n * (Real.sqrt (1/2) : ℂ)^n = (scale n : ℂ) := by
  have hs : (Real.sqrt (1/2) : ℂ) * (Real.sqrt (1/2) : ℂ) = (1/2 : ℂ) := by
    calc
      _ = ((Real.sqrt (1/2) * Real.sqrt (1/2) : ℝ) : ℂ) := (Complex.ofReal_mul _ _).symm
      _ = ((1/2:ℝ):ℂ) := congrArg Complex.ofReal (Real.mul_self_sqrt (show (0:ℝ) ≤ 1/2 by norm_num))
      _ = _ := by norm_num
  rw [← mul_pow, hs]
  simp [scale, inv_pow]

private theorem layer_entry {n : Nat} (y z x t : Register n) :
    (layer n).matrix.val (join y z) (join x t) =
      if z = t then (BernsteinVazirani.hadamards n).matrix.val y x else 0 := by
  rw [layer, join, join, UnitaryProgram.par_apply]
  simp [UnitaryProgram.matrix, Matrix.one_apply]

private theorem oracle_entry {n : Nat} {U : UnitaryProgram (n+n)} {f : Register n → Register n}
    (hU : IntegerOracle U f) (x : Register n) (a : Register (n+n)) :
    U.matrix.val a (join x (zero n)) = if a = join x (f x) then 1 else 0 := by
  have h := congrFun (hU x) a
  simpa [Matrix.mulVec_single_one, Pi.single_apply] using h

/-- Source `simon_simplify`: exact joint amplitudes of the actual circuit. -/
theorem correct_amplitude {n : Nat} {U : UnitaryProgram (n+n)} {f : Register n → Register n}
    (hU : IntegerOracle U f) (y z : Register n) :
    (circuit U).matrix.val (join y z) (join (zero n) (zero n)) = (amplitude f y z : ℂ) := by
  simp only [circuit, UnitaryProgram.matrix, Matrix.UnitaryGroup.mul_val]
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  rw [← (Register.splitAdd n n).symm.sum_comp]
  simp only [Fintype.sum_prod_type]
  simp_rw [Matrix.mul_apply]
  simp_rw [← (Register.splitAdd n n).symm.sum_comp]
  simp only [Fintype.sum_prod_type]
  change (∑ a, ∑ b, (layer n).matrix.val (join y z) (join a b) *
    ∑ x, ∑ t, U.matrix.val (join a b) (join x t) *
      (layer n).matrix.val (join x t) (join (zero n) (zero n))) = _
  simp_rw [layer_entry]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp_rw [oracle_entry hU]
  simp only [ite_mul, zero_mul]
  have hj (a b x : Register n) : join a b = join x (f x) ↔ a=x ∧ b=f x := by
    simp [join]
  simp_rw [hj]
  simp only [ite_and]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  simp_rw [hadamard_entry]
  simp only [character_zero, Complex.ofReal_one, mul_one]
  calc
    _ = ∑ x, if f x = z then (scale n : ℂ) * (character y x : ℂ) else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases h : f x = z
      · simp only [h, ↓reduceIte, one_mul]
        rw [mul_right_comm, root_scale]
      · simp [h, Ne.symm h]
    _ = _ := by
      simp only [amplitude, Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      split_ifs <;> simp

private theorem square_fiber {n : Nat} (f : Register n → Register n) (y z : Register n) :
    (∑ x, if f x = z then character y x else 0)^2 =
      ∑ x, ∑ t, if f x = z ∧ f t = z then character y x * character y t else 0 := by
  rw [pow_two, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  split_ifs <;> simp_all

/-- The measured marginal depends only on collisions of the oracle function. -/
theorem probability_collision {n : Nat} {U : UnitaryProgram (n+n)}
    {f : Register n → Register n} (hU : IntegerOracle U f) (y : Register n) :
    probability U y = scale n ^ 2 *
      ∑ x, ∑ t, if f x = f t then character y x * character y t else 0 := by
  simp only [probability, correct_amplitude hU, Complex.normSq_ofReal, amplitude]
  simp only [← pow_two, mul_pow]
  rw [← Finset.mul_sum]
  congr 1
  simp_rw [square_fiber]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  simp [ite_and, Finset.sum_ite_eq', eq_comm]

private theorem card_register (n : Nat) : Fintype.card (Register n) = 2^n := by
  simp [Register]

private theorem scale_card (n : Nat) : scale n ^ 2 * (2^n : ℝ) = scale n := by
  unfold scale
  have h : (2^n : ℝ) ≠ 0 := by positivity
  field_simp

/-- Source `simon_zero`: an injective oracle gives a uniform input-register distribution. -/
theorem injective_correct {n : Nat} {U : UnitaryProgram (n+n)}
    {f : Register n → Register n} (hU : IntegerOracle U f)
    (hf : Function.Injective f) (y : Register n) : probability U y = scale n := by
  rw [probability_collision hU]
  simp_rw [hf.eq_iff]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, character_sq]
  simp only [Finset.sum_const, Finset.card_univ, card_register, nsmul_eq_mul, mul_one,
    Nat.cast_pow, Nat.cast_ofNat]
  exact scale_card n

/-- The hidden-period promise, with every collision and no extra collisions. -/
def HiddenPeriod {n : Nat} (f : Register n → Register n) (s : Register n) : Prop :=
  ∀ x t, f x = f t ↔ t=x ∨ t=xor x s

private theorem xor_ne {n : Nat} {s : Register n} (hs : s ≠ zero n) (x : Register n) :
    xor x s ≠ x := by
  intro h
  apply hs
  funext q
  have hq := congrFun h q
  have hb (a b : Bool) : (a ^^ b) = a → b = false := by
    cases a <;> cases b <;> decide
  exact hb (x q) (s q) hq

/-- Exact nonzero-period marginal; the character is +1 precisely on orthogonal outputs. -/
theorem hidden_correct {n : Nat} {U : UnitaryProgram (n+n)}
    {f : Register n → Register n} {s : Register n} (hU : IntegerOracle U f)
    (hf : HiddenPeriod f s) (hs : s ≠ zero n) (y : Register n) :
    probability U y = scale n * (1 + character y s) := by
  rw [probability_collision hU]
  have hsum (x : Register n) :
      (∑ t, if f x = f t then character y x * character y t else 0) =
        1 + character y s := by
    simp_rw [hf x]
    have ht := xor_ne hs x
    calc
      _ = character y x * character y x + character y x * character y (xor x s) := by
        have he (t : Register n) :
            (if t = x ∨ t = xor x s then character y x * character y t else 0) =
              (if t = x then character y x * character y t else 0) +
              (if t = xor x s then character y x * character y t else 0) := by
          by_cases htx : t=x <;> by_cases hts : t=xor x s <;> simp_all
        simp_rw [he]
        rw [Finset.sum_add_distrib]
        simp
      _ = _ := by rw [character_xor, ← mul_assoc, character_sq]; ring
  simp_rw [hsum]
  simp only [Finset.sum_const, Finset.card_univ, card_register, nsmul_eq_mul,
    Nat.cast_pow, Nat.cast_ofNat]
  rw [← mul_assoc, scale_card]

/-- The character is exactly minus one to the integer representative of the binary dot product. -/
theorem character_pow {n : Nat} (y s : Register n) :
    character y s = (-1 : ℝ) ^ BernsteinVazirani.innerExponent y s := by
  unfold character BernsteinVazirani.innerExponent
  rw [← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_congr rfl
  intro q _
  split_ifs <;> simp

/-- Orthogonality over GF(2) means an even ordinary count of common set bits. -/
def Orthogonal {n : Nat} (y s : Register n) : Prop :=
  Even (BernsteinVazirani.innerExponent y s)

private theorem scale_double {n : Nat} (hn : 0 < n) :
    scale n * 2 = (2 ^ (n-1) : ℝ)⁻¹ := by
  have hpow : (2:ℝ)^n = 2^(n-1)*2 := by
    conv_lhs => rw [show n = (n-1)+1 by omega, pow_succ]
  unfold scale
  rw [hpow]
  field_simp

/-- Source `simon_nonzero_A`: every orthogonal output occurs with probability 1/2^(n-1). -/
theorem hidden_orthogonal {n : Nat} {U : UnitaryProgram (n+n)}
    {f : Register n → Register n} {s : Register n} (hU : IntegerOracle U f)
    (hf : HiddenPeriod f s) (hs : s ≠ zero n) (hn : 0 < n)
    (y : Register n) (hy : Orthogonal y s) :
    probability U y = (2 ^ (n-1) : ℝ)⁻¹ := by
  rw [hidden_correct hU hf hs, character_pow, hy.neg_one_pow]
  norm_num
  exact scale_double hn

/-- Source `simon_nonzero_B`: nonorthogonal outcomes have exactly zero probability. -/
theorem hidden_nonorthogonal {n : Nat} {U : UnitaryProgram (n+n)}
    {f : Register n → Register n} {s : Register n} (hU : IntegerOracle U f)
    (hf : HiddenPeriod f s) (hs : s ≠ zero n)
    (y : Register n) (hy : Odd (BernsteinVazirani.innerExponent y s)) :
    probability U y = 0 := by
  rw [hidden_correct hU hf hs, character_pow, hy.neg_one_pow]
  ring

/-- Joint-amplitude correctness reaches the actual emitted native instruction list. -/
theorem native_amplitude {n : Nat} {U : UnitaryProgram (n+n)}
    {f : Register n → Register n} (hU : IntegerOracle U f) (y z : Register n) :
    (circuit U).lower.matrix.val (join y z) (join (zero n) (zero n)) = (amplitude f y z : ℂ) := by
  rw [UnitaryProgram.lower_correct]
  exact correct_amplitude hU y z

/-- The measured marginal is unchanged by lowering to the actual U3/CNOT instruction list. -/
theorem native_probability {n : Nat} (U : UnitaryProgram (n+n)) (y : Register n) :
    (∑ z, Complex.normSq ((circuit U).lower.matrix.val
      (join y z) (join (zero n) (zero n)))) = probability U y := by
  rw [UnitaryProgram.lower_correct]
  rfl

end SQIR.Examples.Simon
