/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.Equivalences.HadamardDuality
public import SQIR.UnitaryOps.NativeLowering

/-! # Deutsch's algorithm with an explicit reversible-oracle contract

Counterpart of `examples/examples/Deutsch.v` at SQIR revision
`134fb942265091baa3e3972f78f72da41827351f`. Position zero is the answer,
position one the phase-kickback target. Exact amplitudes retain the oracle-dependent global sign.
-/

@[expose] public section
namespace SQIR.Examples.Deutsch

noncomputable def root : ℂ := Real.sqrt (1 / 2)

private theorem root_sq : root * root = (1 / 2 : ℂ) := by
  have h : Real.sqrt (1 / 2) * Real.sqrt (1 / 2) = (1 / 2 : ℝ) := by
    rw [← pow_two, Real.sq_sqrt (by norm_num)]
  unfold root
  calc
    _ = ((Real.sqrt (1 / 2) * Real.sqrt (1 / 2) : ℝ) : ℂ) := (Complex.ofReal_mul _ _).symm
    _ = ((1 / 2 : ℝ) : ℂ) := congrArg Complex.ofReal h
    _ = _ := by norm_num

private theorem h_action {n : Nat} (q : Fin n) (v : Register n → ℂ) (a : Register n) :
    (Gate.h q).matrix.val.mulVec v a = root *
      (v (Function.update a q false) +
        (if a q then -1 else 1) * v (Function.update a q true)) := by
  exact hadamard_mul_apply q (fun a _ => v a) a a

private theorem x_action {n : Nat} (q : Fin n) (v : Register n → ℂ) (a : Register n) :
    (Gate.x q).matrix.val.mulVec v a = v (Function.update a q (!(a q))) := by
  exact x_mul_apply q (fun a _ => v a) a a

private theorem cx_action {n : Nat} (c t : Fin n) (hct : c ≠ t)
    (v : Register n → ℂ) (a : Register n) :
    (Gate.cx c t hct).matrix.val.mulVec v a =
      v (Function.update a t (a t ^^ a c)) := by
  exact cnot_mul_apply c t hct (fun a _ => v a) a a

/-- The four one-bit reversible oracles as actual X/CNOT instruction lists. -/
def oracle (f : Bool → Bool) : Circuit 2 :=
  (if f false ^^ f true then [.cx 0 1 (by decide)] else []) ++
  (if f false then [.x 1] else [])

/-- A supplied circuit must implement `|x,y⟩ ↦ |x,y xor f(x)⟩` on every amplitude vector. -/
def OracleContract (c : Circuit 2) (f : Bool → Bool) : Prop :=
  ∀ (v : Register 2 → ℂ) (a : Register 2),
    c.matrix.val.mulVec v a = v (Function.update a 1 (a 1 ^^ f (a 0)))

/-- The concrete oracle compiler satisfies the complete linear-operator contract. -/
theorem oracle_correct (f : Bool → Bool) : OracleContract (oracle f) f := by
  intro v a
  have hu := Function.update_eq_self (1 : Fin 2) a
  cases h₀ : f false <;> cases h₁ : f true <;>
    cases ha : a 0 <;> cases hb : a 1
  all_goals simp only [hb] at hu
  all_goals simp [oracle, h₀, h₁, Circuit.matrix_cons, Circuit.matrix_nil,
    ← Matrix.mulVec_mulVec, x_action, cx_action, ha, hb, hu]

/-- The source circuit makes exactly one call to the supplied oracle. -/
def circuit (c : Circuit 2) : Circuit 2 := [.h 0, .h 1] ++ c ++ [.h 0]

/-- Computational input `|0,1⟩`; it is normalized without an extra assumption. -/
def input : Register 2 → ℂ := fun a => if a 0 = false ∧ a 1 = true then 1 else 0

/-- Final `|answer⟩ ⊗ |-⟩`, with the exact sign `(-1)^(f false)`. -/
noncomputable def output (f : Bool → Bool) : Register 2 → ℂ := fun a =>
  if a 0 = (f false ^^ f true) then
    (if f false then -1 else 1) * root * (if a 1 then -1 else 1) else 0

/-- Exact state-vector correctness for every circuit satisfying the reversible oracle promise. -/
theorem correct (c : Circuit 2) (f : Bool → Bool) (hc : OracleContract c f) :
    (circuit c).matrix.val.mulVec input = output f := by
  funext a
  unfold OracleContract at hc
  simp only [circuit, Circuit.matrix_append, Circuit.matrix_cons, Circuit.matrix_nil,
    one_mul, Matrix.UnitaryGroup.mul_val, ← Matrix.mulVec_mulVec]
  simp only [h_action, hc]
  cases h₀ : f false <;> cases h₁ : f true <;>
    cases ha : a 0 <;> cases hb : a 1
  all_goals simp [input, output, h₀, h₁, ha, hb]
  all_goals ring_nf
  all_goals norm_num [show root ^ 3 = root / 2 by rw [pow_succ, pow_two, root_sq]; ring]

/-- Correctness also holds for the actual U3/CNOT lowering of the circuit. -/
theorem native_correct (c : Circuit 2) (f : Bool → Bool) (hc : OracleContract c f) :
    (NativeCircuit.matrix (circuit c).toProgram.lower).val.mulVec input = output f := by
  rw [UnitaryProgram.lower_correct, Circuit.toProgram_matrix]
  exact correct c f hc

/-- Computational measurement probability of the answer, summing over the target bit. -/
noncomputable def answerProbability (v : Register 2 → ℂ) (b : Bool) : ℝ :=
  Complex.normSq (v ![b, false]) + Complex.normSq (v ![b, true])

/-- One query returns the constant/balanced answer with probability one. -/
theorem correct_probability (c : Circuit 2) (f : Bool → Bool) (hc : OracleContract c f) :
    answerProbability ((circuit c).matrix.val.mulVec input) (f false ^^ f true) = 1 := by
  rw [correct c f hc]
  cases h₀ : f false <;> cases h₁ : f true
  all_goals norm_num [answerProbability, output, root, h₀, h₁,
    Complex.normSq_ofReal, ← pow_two, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)]

end SQIR.Examples.Deutsch
