/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VyZX.CoreData.Addition
public import VyZX.CoreRules.AdditionControlRules
public import VyZX.CoreRules.ControlizerRecursive
public import VyZX.CoreRules.GadgetRules
public import VyZX.CoreRules.ChoiJamiolkowski

/-! # Exact graph addition and finite sums -/
@[expose] public section
namespace VyZX
open scoped Matrix BigOperators
namespace ZX
set_option backward.isDefEq.respectTransparency false

/-- The source repeated-scalar definition equals exact scaling of the unbent sum state. -/
theorem add_defn_scale {n m : Nat} (d e : ZX n m) :
    Exact (add d e) (scale ((Real.sqrt 2 : ℂ)⁻¹^(n+m))
      ((state1.compose (sumControlizer (controlizer d) (controlizer e))).stateToProc)) := by
  rw [Exact, add, denote_scale, denote_cast, denote_stack,
    (scalarInvSqrt2.nStack (n+m)).denote_scalar, constValue_nStack,
    constValue_scalarInvSqrt2, tensor_smul_left, Matrix.submatrix_smul]
  apply congrArg (fun A : Operator n m => (Real.sqrt 2 : ℂ)⁻¹^(n+m) • A)
  ext y x
  simp only [Nat.mul_zero, Matrix.submatrix_apply, tensor_apply, Matrix.one_apply,
    eq_iff_true_of_subsingleton, ite_true, one_mul, split_zero_add_cast]

/-- Exact matrix addition, including zero maps, cancellation and empty boundaries. -/
theorem denote_add {n m : Nat} (d e : ZX n m) :
    (add d e).denote = d.denote + e.denote := by
  have hs : (state1.compose (sumControlizer (controlizer d) (controlizer e))).denote =
      (Real.sqrt 2 : ℂ)^(n+m) • (d.procToState.denote + e.procToState.denote) := by
    ext y x
    rw [sumControlizer_state_one_apply _ _ (controlizer_state_zero d)
      (controlizer_state_zero e), controlizer_state_one d, controlizer_state_one e]
    simp only [denote_scale, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, mul_add]
  rw [add_defn_scale, denote_scale, denote_stateToProc, hs, unvectorize_smul,
    unvectorize_add, denote_procToState, denote_procToState,
    unvectorize_vectorize, unvectorize_vectorize, smul_smul, ← mul_pow,
    inv_mul_cancel₀ sqrtTwo_ne_zero, one_pow, one_smul]

theorem add_congr {n m : Nat} {d d' e e' : ZX n m}
    (hd : Exact d d') (he : Exact e e') : Exact (add d e) (add d' e') := by
  rw [Exact, denote_add, denote_add, hd, he]

theorem add_zero_left {n m : Nat} (d : ZX n m) : Exact (add (zero n m) d) d := by
  simp only [Exact, denote_add, denote_zero, zero_add]
theorem add_zero_right {n m : Nat} (d : ZX n m) : Exact (add d (zero n m)) d := by
  simp only [Exact, denote_add, denote_zero, add_zero]
theorem add_comm {n m : Nat} (d e : ZX n m) : Exact (add d e) (add e d) := by
  simp only [Exact, denote_add, _root_.add_comm]
theorem add_assoc {n m : Nat} (d e f : ZX n m) :
    Exact (add d (add e f)) (add (add d e) f) := by
  simp only [Exact, denote_add, _root_.add_assoc]

theorem add_compose {n m k : Nat} (d e : ZX n m) (f : ZX m k) :
    Exact ((add d e).compose f) (add (d.compose f) (e.compose f)) := by
  simp only [Exact, denote_compose, denote_add, Matrix.mul_add]
theorem compose_add {n m k : Nat} (d : ZX n m) (e f : ZX m k) :
    Exact (d.compose (add e f)) (add (d.compose e) (d.compose f)) := by
  simp only [Exact, denote_compose, denote_add, Matrix.add_mul]
theorem add_stack {n m p q : Nat} (d e : ZX n m) (f : ZX p q) :
    Exact ((add d e).stack f) (add (d.stack f) (e.stack f)) := by
  simp only [Exact, denote_stack, denote_add, tensor_add_left]
theorem stack_add {n m p q : Nat} (d : ZX n m) (e f : ZX p q) :
    Exact (d.stack (add e f)) (add (d.stack e) (d.stack f)) := by
  simp only [Exact, denote_stack, denote_add, tensor_add_right]
theorem scale_add {n m : Nat} (c : ℂ) (d e : ZX n m) :
    Exact (scale c (add d e)) (add (scale c d) (scale c e)) := by
  simp only [Exact, denote_scale, denote_add, smul_add]
theorem add_scale {n m : Nat} (c c' : ℂ) (d : ZX n m) :
    Exact (scale (c+c') d) (add (scale c d) (scale c' d)) := by
  simp only [Exact, denote_scale, denote_add, add_smul]

/-- Every successor prefix is the previous sum plus its next summand, including zero. -/
theorem sum_succ {n m : Nat} (f : Nat → ZX n m) (k : Nat) :
    Exact (sum f (k+1)) (add (sum f k) (f k)) := by
  cases k with
  | zero => exact (add_zero_left (f 0)).symm
  | succ k => rfl

theorem denote_sum {n m : Nat} (f : Nat → ZX n m) (k : Nat) :
    (sum f k).denote = ∑ i ∈ Finset.range k, (f i).denote := by
  induction k with
  | zero => simp [sum]
  | succ k ih => rw [sum_succ, denote_add, ih, Finset.sum_range_succ]

theorem sum_congr {n m : Nat} (f g : Nat → ZX n m) (k : Nat)
    (h : ∀ i < k, Exact (f i) (g i)) : Exact (sum f k) (sum g k) := by
  rw [Exact, denote_sum, denote_sum]
  exact Finset.sum_congr rfl (fun i hi => h i (Finset.mem_range.mp hi))

theorem denote_listSum {n m : Nat} (ds : List (ZX n m)) :
    (listSum ds).denote = (ds.map (fun d => d.denote)).sum := by
  induction ds with
  | nil => simp [listSum]
  | cons d ds ih =>
    cases ds with
    | nil => simp [listSum]
    | cons e es => simp only [listSum, denote_add, ih, List.map_cons, List.sum_cons]

theorem denote_finiteSum {ι : Type*} [Fintype ι] {n m : Nat} (f : ι → ZX n m) :
    (finiteSum f).denote = ∑ i, (f i).denote := by
  rw [finiteSum, denote_listSum, List.map_map]
  exact Finset.sum_map_toList _ _

end ZX
end VyZX
