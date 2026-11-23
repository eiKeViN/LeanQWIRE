/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SQIR.Examples.Grover.Search
public import SQIR.Examples.DeutschJozsa.Basic

/-! # Padded Boolean-oracle phase kickback for the actual Grover program

The source oracle contract is required only on the subspace with clean scratch.
Coherent amplitudes, the kickback target, and all scratch coordinates remain explicit.
-/

@[expose] public section
namespace SQIR.Examples.Grover.Padded
open scoped BigOperators
set_option backward.isDefEq.respectTransparency false

noncomputable def root : ℂ := Real.sqrt (1 / 2)

/-- Fixed auxiliary state `|-⟩ ⊗ |0...0⟩`. -/
noncomputable def auxiliary (s : Nat) (w : Register (s+1)) : ℂ :=
  if Fin.tail w = (fun _ => false) then root * (if w 0 then -1 else 1) else 0

/-- Data, kickback bit, and scratch in the source order. -/
def pack {m s : Nat} (x : Register m) (b : Bool) : Register (m+(s+1)) :=
  (Register.splitAdd m (s+1)).symm (x, Fin.cons b (fun _ => false))

/-- Tensor a data vector with the prepared auxiliary state. -/
noncomputable def lift {m : Nat} (s : Nat) (v : Register m → ℂ) : Register (m+(s+1)) → ℂ :=
  fun a => v ((Register.splitAdd m (s+1)) a).1 * auxiliary s ((Register.splitAdd m (s+1)) a).2

/-- Source padded oracle promise on every basis input with zero scratch. -/
def BooleanOracle {m s : Nat} (U : UnitaryProgram (m+(s+1))) (f : Register m → Bool) : Prop :=
  ∀ x b, U.matrix.val.mulVec (Pi.single (pack (s:=s) x b) 1) =
    Pi.single (pack x (b ^^ f x)) 1

/-- A checked permutation implementation discharges the clean-workspace source promise. -/
theorem BooleanOracle.of_permutation {m s : Nat} (U : UnitaryProgram (m+(s+1)))
    (f : Register m → Bool) (e : Equiv.Perm (Register (m+(s+1))))
    (hM : U.matrix = Matrix.unitaryPerm e)
    (he : ∀ x b, e (pack (s:=s) x b) = pack x (b ^^ f x)) : BooleanOracle U f := by
  intro x b
  funext a
  simp only [hM, Matrix.mulVec_single_one, Matrix.col_apply, Matrix.unitaryPerm_apply,
    Pi.single_apply, Equiv.symm_apply_eq, he]

private theorem lift_expansion {m : Nat} (s : Nat) (v : Register m → ℂ) :
    lift s v = ∑ x : Register m, ∑ b : Bool,
      (v x * root * (if b then -1 else 1)) •
        Pi.single (pack (s:=s) x b) 1 := by
  funext a
  have ha := (Register.splitAdd m (s+1)).symm_apply_apply a
  have hpack (x : Register m) (b : Bool) : a = pack (s:=s) x b ↔
      ((Register.splitAdd m (s+1)) a).1 = x ∧
        ((Register.splitAdd m (s+1)) a).2 = Fin.cons b (fun _ => false) := by
    change a = (Register.splitAdd m (s+1)).symm _ ↔ _
    rw [Equiv.eq_symm_apply]
    exact Prod.ext_iff
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, hpack,
    mul_ite, mul_one, mul_zero]
  rw [Finset.sum_comm]
  simp only [↓reduceIte, Fintype.sum_bool]
  unfold lift auxiliary
  by_cases hz : Fin.tail (((Register.splitAdd m (s+1)) a).2) = (fun _ => false)
  · have hw : ((Register.splitAdd m (s+1)) a).2 =
        Fin.cons (((Register.splitAdd m (s+1)) a).2 0) (fun _ => false) := by
      rw [← hz, Fin.cons_self_tail]
    cases hb : ((Register.splitAdd m (s+1)) a).2 0 <;> simp [hw, hb]
  · have hn (b : Bool) : ((Register.splitAdd m (s+1)) a).2 ≠ Fin.cons b (fun _ => false) := by
      intro h
      apply hz
      rw [h, Fin.tail_cons]
    simp [hz, hn]

/-- The padded Boolean oracle implements an exact phase oracle on the entire clean subspace. -/
theorem phase_kickback {m s : Nat} {U : UnitaryProgram (m+(s+1))} {f : Register m → Bool}
    (hU : BooleanOracle U f) (v : Register m → ℂ) :
    U.matrix.val.mulVec (lift s v) = lift s (fun x => (if f x then (-1 : ℂ) else 1) * v x) := by
  unfold BooleanOracle at hU
  rw [lift_expansion, lift_expansion]
  simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, hU]
  apply Finset.sum_congr rfl
  intro x _
  cases f x <;> simp; module

/-- Parallel application of a data program tensors its actual operator with identity spectators. -/
theorem par_action {m s : Nat} (V : UnitaryProgram m) (v : Register m → ℂ) :
    (UnitaryProgram.par V (.skip (s+1))).matrix.val.mulVec (lift s v) =
      lift s (V.matrix.val.mulVec v) := by
  funext a
  simp only [UnitaryProgram.matrix]
  rw [Matrix.mulVec]
  change (∑ b, _ * _) = _
  rw [← (Register.splitAdd m (s+1)).symm.sum_comp]
  simp only [Equiv.apply_symm_apply, Fintype.sum_prod_type, lift,
    Matrix.unitaryTransport_apply, Matrix.unitaryTensor_apply,
    Matrix.UnitaryGroup.one_val, Matrix.one_apply]
  simp only [ite_mul, mul_ite, mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc]

/-- One actual padded Grover iteration, with diffusion confined to the data register. -/
noncomputable def step {n s : Nat} (U : UnitaryProgram ((n+1)+(s+1))) :
    UnitaryProgram ((n+1)+(s+1)) :=
  .seq U (.par (diffusion n) (.skip (s+1)))

/-- Exact intertwining with the data-only Grover matrix, without postselecting the scratch. -/
theorem step_action {n s : Nat} {U : UnitaryProgram ((n+1)+(s+1))}
    {f : Register (n+1) → Bool} (hU : BooleanOracle U f) (v : Register (n+1) → ℂ) :
    (step U).matrix.val.mulVec (lift s v) =
      lift s ((diffusion n).matrix.val.mulVec (fun x => (if f x then (-1 : ℂ) else 1) * v x)) := by
  change ((UnitaryProgram.par (diffusion n) (.skip (s+1))).matrix * U.matrix).val.mulVec _ = _
  rw [Matrix.UnitaryGroup.mul_val, ← Matrix.mulVec_mulVec, phase_kickback hU, par_action]

/-- Actual preparation of the kickback bit and clean workspace. -/
noncomputable def auxiliaryPreparation (s : Nat) : UnitaryProgram (s+1) :=
  Circuit.toProgram [.x 0, .h 0]

private theorem auxiliary_preparation (s : Nat) :
    (auxiliaryPreparation s).matrix.val.mulVec (Pi.single (fun _ => false) 1) = auxiliary s := by
  have hx : (Circuit.toProgram ([.x 0] : Circuit (s+1))).matrix.val.mulVec
      (Pi.single (fun _ => false) 1) = Pi.single (Fin.cons true (fun _ => false)) 1 := by
    have ht : Fin.tail (fun _ : Fin (s+1) => false) = (fun _ => false) := rfl
    simpa [DeutschJozsa.oracleInput, ht] using
      DeutschJozsa.x_oracle s (fun _ => false)
  funext a
  rw [auxiliaryPreparation, Circuit.toProgram_matrix]
  simp only [Circuit.matrix_cons, Circuit.matrix_nil, one_mul]
  rw [Matrix.UnitaryGroup.mul_val, ← Matrix.mulVec_mulVec]
  have hx' : (Gate.x (0 : Fin (s+1))).matrix.val.mulVec (Pi.single (fun _ => false) 1) =
      Pi.single (Fin.cons true (fun _ => false)) 1 := by
    simpa using hx
  rw [hx']
  have hh := hadamard_mul_apply (0 : Fin (s+1))
    (fun a (_ : Register (s+1)) => (Pi.single (Fin.cons true (fun _ => false)) (1:ℂ) : Register (s+1) → ℂ) a) a a
  change (Gate.h (0 : Fin (s+1))).matrix.val.mulVec _ a = _ at hh
  rw [hh]
  have h0 : Function.update a 0 false ≠ Fin.cons true (fun _ => false) := by
    intro h
    have h := congrFun h 0
    simp at h
  have h1 : Function.update a 0 true = Fin.cons true (fun _ => false) ↔
      Fin.tail a = (fun _ => false) := by
    constructor
    · intro h
      ext q
      have h := congrFun h q.succ
      simpa [Fin.tail] using h
    · intro h
      ext q
      refine Fin.cases ?_ (fun i => ?_) q
      · simp
      · simpa [Fin.tail] using congrFun h i
  simp only [Pi.single_apply, h0, ↓reduceIte, h1, zero_add]
  cases ha : a 0 <;> simp [auxiliary, root, ha]

/-- Actual preparation on the complete register. -/
noncomputable def preparation (n s : Nat) : UnitaryProgram ((n+1)+(s+1)) :=
  .par (BernsteinVazirani.hadamards (n+1)) (auxiliaryPreparation s)

theorem preparation_correct (n s : Nat) :
    (preparation n s).matrix.val.mulVec (Pi.single (fun _ => false) 1) =
      lift s (uniform (n+1)) := by
  funext a
  simp only [Matrix.mulVec_single_one, Matrix.col_apply, preparation, UnitaryProgram.matrix,
    Matrix.unitaryTransport_apply, Matrix.unitaryTensor_apply, lift, uniform]
  have hz : Register.splitAdd (n+1) (s+1) (fun _ => false) =
      ((fun _ => false), (fun _ => false)) := rfl
  rw [hz]
  have ha := congrFun (auxiliary_preparation s) ((Register.splitAdd (n+1) (s+1) a).2)
  simpa only [Matrix.mulVec_single_one, Matrix.col_apply] using
    congrArg (fun z => (BernsteinVazirani.hadamards (n+1)).matrix.val
      ((Register.splitAdd (n+1) (s+1) a).1) (fun _ => false) * z) ha

/-- Every actual iteration is intertwined with the independently specified data-space step. -/
theorem repeat_action {n s : Nat} {U : UnitaryProgram ((n+1)+(s+1))}
    {f : Register (n+1) → Bool} (hU : BooleanOracle U f) (i : Nat)
    (v : Register (n+1) → ℂ) :
    ((step U).repeat i).matrix.val.mulVec (lift s v) =
      lift s ((stepLinear n f)^[i] v) := by
  induction i generalizing v with
  | zero => simp [UnitaryProgram.repeat, UnitaryProgram.matrix]
  | succ i ih =>
    change (((step U).repeat i).matrix * (step U).matrix).val.mulVec _ = _
    rw [Matrix.UnitaryGroup.mul_val, ← Matrix.mulVec_mulVec, step_action hU]
    rw [ih]
    have hS : stepLinear n f v =
        (diffusion n).matrix.val.mulVec (fun x => (if f x then (-1:ℂ) else 1) * v x) := by
      simp only [stepLinear, LinearMap.comp_apply, Matrix.mulVecLin_apply, phaseLinear]
      congr 1
      exact funext (Matrix.mulVec_diagonal _ v)
    rw [Function.iterate_succ_apply, hS]

/-- Complete physical Grover program: prepare once and execute the chosen number of queries. -/
noncomputable def circuit {n s : Nat} (U : UnitaryProgram ((n+1)+(s+1))) (i : Nat) :
    UnitaryProgram ((n+1)+(s+1)) := .seq (preparation n s) ((step U).repeat i)

/-- Exact full-register output of the emitted native circuit, retaining target and scratch. -/
theorem native_correct {n s : Nat} {U : UnitaryProgram ((n+1)+(s+1))}
    {f : Register (n+1) → Bool} (hU : BooleanOracle U f) (i : Nat) :
    (circuit U i).lower.matrix.val.mulVec (Pi.single (fun _ => false) 1) =
      lift s ((stepLinear n f)^[i] (uniform (n+1))) := by
  rw [UnitaryProgram.lower_correct]
  change (((step U).repeat i).matrix * (preparation n s).matrix).val.mulVec _ = _
  rw [Matrix.UnitaryGroup.mul_val, ← Matrix.mulVec_mulVec, preparation_correct, repeat_action hU]

/-- The auxiliary target/scratch state has total norm one. -/
theorem auxiliary_normalized (s : Nat) : ∑ w, Complex.normSq (auxiliary s w) = 1 := by
  have hr : Complex.normSq root = (1 / 2 : ℝ) := by
    simp [root, Complex.normSq_ofReal, ← pow_two]
  rw [← (Register.splitSucc s).symm.sum_comp]
  simp only [Fintype.sum_prod_type, Register.splitSucc, Equiv.coe_fn_symm_mk]
  have ht (b : Bool) (x : Register s) : Fin.tail (fun i : Fin (s+1) =>
      Fin.cases (motive:=fun _ => Bool) b x i) = x := rfl
  simp [auxiliary, ht, apply_ite Complex.normSq, hr]

/-- Born probability of obtaining a marked data assignment; all auxiliary outcomes are summed. -/
noncomputable def markedProbability {m : Nat} (s : Nat) (f : Register m → Bool)
    (v : Register (m+(s+1)) → ℂ) : ℝ :=
  ∑ a, if f (((Register.splitAdd m (s+1)) a).1) then Complex.normSq (v a) else 0

/-- Taking the physical marginal preserves every data probability, without postselection. -/
theorem lift_probability {m : Nat} (s : Nat) (f : Register m → Bool) (v : Register m → ℂ) :
    markedProbability s f (lift s v) = ∑ x, if f x then Complex.normSq (v x) else 0 := by
  unfold markedProbability
  rw [← (Register.splitAdd m (s+1)).symm.sum_comp]
  simp only [Equiv.apply_symm_apply, lift, Fintype.sum_prod_type, Complex.normSq_mul]
  apply Finset.sum_congr rfl
  intro x _
  cases f x
  · simp
  · simp only [ ↓reduceIte, ← Finset.mul_sum, auxiliary_normalized, mul_one]

/-- Exact full native output in the normalized good/bad rotation plane. -/
theorem native_rotation {n s : Nat} {U : UnitaryProgram ((n+1)+(s+1))}
    {f : Register (n+1) → Bool} (hU : BooleanOracle U f)
    (hK : 0 < goodCount f) (hKN : goodCount f < (2 : ℝ)^(n+1)) (i : Nat) :
    (circuit U i).lower.matrix.val.mulVec (Pi.single (fun _ => false) 1) =
      lift s ((-1 : ℂ)^i • rotationState
        (((2*i+1 : Nat) : ℝ) * angle ((2 : ℝ)^(n+1)) (goodCount f))
          (goodState f) (badState f)) := by
  rw [native_correct hU, iterate_correct n f hK hKN]

/-- The source sine-squared success law for the complete emitted padded circuit. -/
theorem success_probability {n s : Nat} {U : UnitaryProgram ((n+1)+(s+1))}
    {f : Register (n+1) → Bool} (hU : BooleanOracle U f)
    (hK : 0 < goodCount f) (hKN : goodCount f < (2 : ℝ)^(n+1)) (i : Nat) :
    markedProbability s f ((circuit U i).lower.matrix.val.mulVec (Pi.single (fun _ => false) 1)) =
      Real.sin ((((2*i+1 : Nat) : ℝ) * angle ((2 : ℝ)^(n+1)) (goodCount f)))^2 := by
  rw [native_correct hU, lift_probability]
  exact Grover.success_probability n f hK hKN i

end SQIR.Examples.Grover.Padded
