/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.Examples.BernsteinVazirani

/-! # Deutsch–Jozsa with Boolean oracles

Counterpart of `examples/examples/DeutschJozsa.v` at revision
`134fb942265091baa3e3972f78f72da41827351f`. The first coordinate is the
kickback target, as in the source's inductive presentation. Input coordinates keep their order.
-/

@[expose] public section
namespace SQIR.Examples.DeutschJozsa
open scoped BigOperators
set_option backward.isDefEq.respectTransparency false

/-- Number of inputs for which the Boolean function returns true. -/
def countTrue {n : Nat} (f : Register n → Bool) : Nat :=
  ∑ x, if f x then 1 else 0

/-- A constant truth table, specified by its count as in the source. -/
def Constant {n : Nat} (f : Register n → Bool) : Prop :=
  countTrue f = 0 ∨ countTrue f = 2 ^ n

/-- Balanced truth tables have exactly half their values true. -/
def Balanced {n : Nat} (f : Register n → Bool) : Prop :=
  0 < n ∧ 2 * countTrue f = 2 ^ n

/-- Reversible Boolean oracle action; the leading target is XORed with `f`. -/
def oracleInput {n : Nat} (f : Register n → Bool) (a : Register (n + 1)) : Register (n + 1) :=
  Fin.cons (a 0 ^^ f (Fin.tail a)) (Fin.tail a)

@[simp] theorem oracleInput_involutive {n : Nat} (f : Register n → Bool)
    (a : Register (n + 1)) : oracleInput f (oracleInput f a) = a := by
  ext q
  refine Fin.cases ?_ (fun i => ?_) q <;> simp [oracleInput, Fin.tail]

/-- The source basis-vector oracle contract, using intrinsic Boolean register labels. -/
def BooleanOracle {n : Nat} (U : UnitaryProgram (n + 1)) (f : Register n → Bool) : Prop :=
  ∀ a, U.matrix.val.mulVec (Pi.single a 1) = Pi.single (oracleInput f a) 1

/-- Equivalent row action on arbitrary coherent input vectors. -/
theorem oracle_action {n : Nat} {U : UnitaryProgram (n + 1)} {f : Register n → Bool}
    (hU : BooleanOracle U f) (v : Register (n + 1) → ℂ) (a : Register (n + 1)) :
    U.matrix.val.mulVec v a = v (oracleInput f a) := by
  have he (b : Register (n + 1)) : U.matrix.val a b =
      if b = oracleInput f a then (1 : ℂ) else 0 := by
    have h := congrFun (hU b) a
    simp only [Matrix.mulVec_single_one, Pi.single_apply] at h
    have hi : a = oracleInput f b ↔ b = oracleInput f a := by
      constructor
      · intro h; rw [h, oracleInput_involutive]
      · intro h; rw [h, oracleInput_involutive]
    simpa only [hi, Matrix.col_apply] using h
  simp [Matrix.mulVec, dotProduct, he]

/-- A complete coherent row-action specification also discharges the basis promise. -/
theorem booleanOracle_of_action {n : Nat} {U : UnitaryProgram (n+1)} {f : Register n → Bool}
    (h : ∀ (v : Register (n+1) → ℂ) a, U.matrix.val.mulVec v a = v (oracleInput f a)) :
    BooleanOracle U f := by
  intro b
  funext a
  rw [h]
  simp only [Pi.single_apply]
  have hi : oracleInput f a = b ↔ a = oracleInput f b := by
    constructor <;> intro hh
    · rw [← hh, oracleInput_involutive]
    · rw [hh, oracleInput_involutive]
  simp only [hi]

/-- An idle actual program is the constant-false oracle. -/
theorem skip_oracle (n : Nat) : BooleanOracle (.skip (n+1)) (fun _ => false) := by
  apply booleanOracle_of_action
  intro v a
  simp [UnitaryProgram.matrix, oracleInput]

/-- The actual X instruction is the constant-true oracle on arbitrary registers. -/
theorem x_oracle (n : Nat) : BooleanOracle (Circuit.toProgram ([.x 0] : Circuit (n+1)))
    (fun _ => true) := by
  apply booleanOracle_of_action
  intro v a
  rw [Circuit.toProgram_matrix]
  simp only [Circuit.matrix_cons, Circuit.matrix_nil, one_mul]
  have h := x_mul_apply (0 : Fin (n+1)) (fun a (_ : Register (n+1)) => v a) a a
  change (Gate.x (0 : Fin (n+1))).matrix.val.mulVec v a = _ at h
  rw [h]
  congr 1
  ext q
  refine Fin.cases ?_ (fun i => ?_) q <;> simp [oracleInput, Fin.tail]

/-- A CNOT controlled by any input coordinate is a balanced Boolean oracle. -/
theorem cnot_oracle {n : Nat} (q : Fin n) :
    BooleanOracle (.cnot q.succ 0 (Fin.succ_ne_zero q)) (fun x => x q) := by
  apply booleanOracle_of_action
  intro v a
  have h := Matrix.unitaryPerm_mul_apply (Register.cnot q.succ 0 (Fin.succ_ne_zero q))
    (fun a (_ : Register (n+1)) => v a) a a
  change (UnitaryProgram.cnot q.succ 0 (Fin.succ_ne_zero q)).matrix.val.mulVec v a = _ at h
  rw [h]
  congr 1
  ext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [Register.cnot, oracleInput, Fin.tail]

/-- X on the leading target, then H on every wire, one oracle call, and H on every wire. -/
noncomputable def circuit {n : Nat} (U : UnitaryProgram (n + 1)) : UnitaryProgram (n + 1) :=
  .seq (Circuit.toProgram [.x 0])
    (.seq (BernsteinVazirani.hadamards (n + 1))
      (.seq U (BernsteinVazirani.hadamards (n + 1))))

private noncomputable def root : ℂ := Real.sqrt (1 / 2)

private theorem root_sq : root * root = (1 / 2 : ℂ) := by
  unfold root
  rw [← Complex.ofReal_mul]
  have h : Real.sqrt (1 / 2) * Real.sqrt (1 / 2) = (1 / 2 : ℝ) := by
    rw [← pow_two, Real.sq_sqrt (by norm_num)]
  rw [h]
  norm_num

private theorem H_entry (a b : Bool) :
    (qubitUnitary Qubit.H).val a b = root * (if a && b then -1 else 1) := by
  cases a <;> cases b <;> simp [qubitUnitary, Qubit.H, finTwoEquiv, root]

private theorem H_split {n : Nat} (a b : Register (n + 1)) :
    (BernsteinVazirani.hadamards (n + 1)).matrix.val a b =
      (qubitUnitary Qubit.H).val (a 0) (b 0) *
        ∏ q : Fin n, (qubitUnitary Qubit.H).val (a q.succ) (b q.succ) := by
  rw [BernsteinVazirani.hadamards_entry, Fin.prod_univ_succ]

private theorem H_zero {n : Nat} (x : Register n) :
    (∏ q : Fin n, (qubitUnitary Qubit.H).val false (x q)) = root ^ n := by
  simp only [H_entry, Bool.false_and, Bool.false_eq_true, ↓reduceIte, mul_one,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private theorem H_zero' {n : Nat} (x : Register n) :
    (∏ q : Fin n, (qubitUnitary Qubit.H).val (x q) false) = root ^ n := by
  simp only [H_entry, Bool.and_false, Bool.false_eq_true, ↓reduceIte, mul_one,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private theorem initial {n : Nat} :
    (Circuit.toProgram ([.x 0] : Circuit (n + 1))).matrix.val.mulVec
      (Pi.single (fun _ => false) 1) = Pi.single (Fin.cons true (fun _ => false)) 1 := by
  funext a
  rw [Circuit.toProgram_matrix]
  simp only [Circuit.matrix_cons, Circuit.matrix_nil, one_mul]
  have h := x_mul_apply (0 : Fin (n+1))
    (fun a (_ : Register (n+1)) => (Pi.single (fun _ : Fin (n+1) => false) (1:ℂ) : Register (n+1) → ℂ) a) a a
  change (Gate.x (0 : Fin (n+1))).matrix.val.mulVec _ a = _ at h
  rw [h]
  simp only [Pi.single_apply]
  have hi : Function.update a 0 (!(a 0)) = (fun _ => false) ↔
      a = Fin.cons true (fun _ => false) := by
    constructor
    · intro h
      ext q
      refine Fin.cases ?_ (fun i => ?_) q
      · have h := congrFun h 0; simpa using h
      · have h := congrFun h i.succ; simpa using h
    · intro h; subst a
      ext q
      refine Fin.cases ?_ (fun i => ?_) q <;> simp
  simp only [hi]

private theorem amplitude_sum {n : Nat} {U : UnitaryProgram (n+1)} {f : Register n → Bool}
    (hU : BooleanOracle U f) (b : Bool) :
    (circuit U).matrix.val.mulVec (Pi.single (fun _ => false) 1)
        (Fin.cons b (fun _ => false)) =
      if b then (1 / 2 : ℂ) ^ n * ∑ x, if f x then (-1 : ℂ) else 1 else 0 := by
  simp only [circuit, UnitaryProgram.matrix, Matrix.UnitaryGroup.mul_val,
    ← Matrix.mulVec_mulVec, initial]
  rw [Matrix.mulVec]
  change (∑ a, _ * _) = _
  simp_rw [oracle_action hU, Matrix.mulVec_single_one, Matrix.col_apply, H_split]
  simp only [Fin.cons_zero, Fin.cons_succ, oracleInput]
  simp_rw [H_zero, H_zero']
  rw [← (Register.splitSucc n).symm.sum_comp]
  simp only [Fintype.sum_prod_type, Register.splitSucc, Equiv.coe_fn_symm_mk]
  have ht (b : Bool) (x : Register n) : Fin.tail (fun i : Fin (n+1) => Fin.cases (motive := fun _ => Bool) b x i) = x := rfl
  simp only [ht]
  simp_rw [H_entry]
  cases b
  · simp
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro x _
    cases f x <;> simp
  · simp
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    have hp : root ^ n * root ^ n = (1 / 2 : ℂ) ^ n := by
      rw [← mul_pow, root_sq]
    have hh : root ^ 2 = (1 / 2 : ℂ) := by simpa [pow_two] using root_sq
    have hpn : root ^ (n * 2) = (1 / 2 : ℂ) ^ n := by
      rw [Nat.mul_comm n 2, pow_mul, hh]
    cases f x <;> simp <;> ring_nf <;> simp [hh, hpn] <;> ring

/-- The sum of kickback signs is the cardinality minus twice the number of true values. -/
theorem sign_sum {n : Nat} (f : Register n → Bool) :
    (∑ x, if f x then (-1 : ℂ) else 1) = (2 : ℂ) ^ n - 2 * countTrue f := by
  have ht (x : Register n) : (if f x then (-1 : ℂ) else 1) =
      1 - 2 * ((if f x then 1 else 0 : Nat) : ℂ) := by
    cases f x <;> norm_num
  simp_rw [ht]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp [countTrue, Fintype.card_pi]

/-- Exact amplitude of zero in the input register, with either target result. -/
theorem correct_amplitude {n : Nat} {U : UnitaryProgram (n+1)} {f : Register n → Bool}
    (hU : BooleanOracle U f) (b : Bool) :
    (circuit U).matrix.val.mulVec (Pi.single (fun _ => false) 1)
        (Fin.cons b (fun _ => false)) =
      if b then 1 - 2 * (countTrue f : ℂ) / 2 ^ n else 0 := by
  rw [amplitude_sum hU b, sign_sum]
  split_ifs
  · have hn : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [div_pow]
    field_simp
    simp
  · rfl

/-- Probability of zero on all input wires; the target is not postselected. -/
noncomputable def zeroProbability {n : Nat} (U : UnitaryProgram (n+1)) : ℝ :=
  ∑ b : Bool, Complex.normSq ((circuit U).matrix.val.mulVec
    (Pi.single (fun _ => false) 1) (Fin.cons b (fun _ => false)))

/-- Exact probability for every truth table, without a constant/balanced promise. -/
theorem success_probability {n : Nat} {U : UnitaryProgram (n+1)} {f : Register n → Bool}
    (hU : BooleanOracle U f) :
    zeroProbability U = (1 - 2 * (countTrue f : ℝ) / 2 ^ n) ^ 2 := by
  unfold zeroProbability
  simp_rw [correct_amplitude hU]
  simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte, Complex.normSq_zero,
    add_zero]
  have he : (1 - 2 * (countTrue f : ℂ) / 2 ^ n) =
      ((1 - 2 * (countTrue f : ℝ) / 2 ^ n : ℝ) : ℂ) := by push_cast; rfl
  rw [he, Complex.normSq_ofReal]
  ring

/-- Constant functions are accepted with certainty. -/
theorem constant_correct {n : Nat} {U : UnitaryProgram (n+1)} {f : Register n → Bool}
    (hU : BooleanOracle U f) (hf : Constant f) : zeroProbability U = 1 := by
  rw [success_probability hU]
  rcases hf with h | h
  · simp [h]
  · rw [h]
    push_cast
    have hn : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
    field_simp
    ring

/-- Balanced functions are rejected with certainty. -/
theorem balanced_correct {n : Nat} {U : UnitaryProgram (n+1)} {f : Register n → Bool}
    (hU : BooleanOracle U f) (hf : Balanced f) : zeroProbability U = 0 := by
  rw [success_probability hU]
  have h : (2 : ℝ) * countTrue f = 2 ^ n := by exact_mod_cast hf.2
  rw [h, div_self (pow_ne_zero n (by norm_num))]
  norm_num

/-- This form is equivalent to the source's half-cardinality definition. -/
theorem balanced_iff_source {n : Nat} (f : Register n → Bool) :
    Balanced f ↔ 0 < n ∧ countTrue f = 2 ^ (n-1) := by
  cases n with
  | zero => simp [Balanced]
  | succ n => simp only [Balanced, Nat.succ_pos, true_and, Nat.add_sub_cancel]
              rw [Nat.pow_succ]
              omega

/-- The same exact amplitude is obtained from actual emitted U3/CNOT instructions. -/
theorem native_correct_amplitude {n : Nat} {U : UnitaryProgram (n+1)} {f : Register n → Bool}
    (hU : BooleanOracle U f) (b : Bool) :
    (circuit U).lower.matrix.val.mulVec (Pi.single (fun _ => false) 1)
        (Fin.cons b (fun _ => false)) =
      if b then 1 - 2 * (countTrue f : ℂ) / 2 ^ n else 0 := by
  rw [UnitaryProgram.lower_correct]
  exact correct_amplitude hU b

end SQIR.Examples.DeutschJozsa
