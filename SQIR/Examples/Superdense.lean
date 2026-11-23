/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.Equivalences.HadamardDuality
public import SQIR.UnitaryOps.NativeLowering
public import SQIR.NDSem

/-! # SQIR superdense coding

Exact counterpart of `examples/examples/Superdense.v` at upstream revision
`134fb942265091baa3e3972f78f72da41827351f`.
-/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace SQIR.Examples.Superdense

noncomputable def root : ℂ := Real.sqrt (1 / 2)

private theorem root_sq : root * root = (1 / 2 : ℂ) := by
  unfold root
  rw [← Complex.ofReal_mul, ← pow_two, Real.sq_sqrt (by norm_num)]
  norm_num

private theorem h_action {n : Nat} (q : Fin n) (v : Register n → ℂ) (a : Register n) :
    (Gate.h q).matrix.val.mulVec v a = root *
      (v (Function.update a q false) +
        (if a q then -1 else 1) * v (Function.update a q true)) :=
  hadamard_mul_apply q (fun a _ => v a) a a

private theorem x_action {n : Nat} (q : Fin n) (v : Register n → ℂ) (a : Register n) :
    (Gate.x q).matrix.val.mulVec v a = v (Function.update a q (!(a q))) :=
  x_mul_apply q (fun a _ => v a) a a

private theorem z_action {n : Nat} (q : Fin n) (v : Register n → ℂ) (a : Register n) :
    (Gate.z q).matrix.val.mulVec v a = (if a q then -1 else 1) * v a := by
  have hm := Matrix.unitaryAt_mul_apply q (qubitUnitary Qubit.Z)
    (show Matrix (Register n) (Register n) ℂ from fun a _ => v a) a a
  have hm' : (Matrix.unitaryAt q (qubitUnitary Qubit.Z)).val.mulVec v a =
      ∑ b : Bool, (qubitUnitary Qubit.Z).val (a q) b * v (Function.update a q b) := by
    simpa only [Matrix.mul_apply, Matrix.mulVec, dotProduct] using hm
  change (Matrix.unitaryAt q (qubitUnitary Qubit.Z)).val.mulVec v a = _
  cases h : a q
  · have hu : Function.update a q false = a := by simp [h]
    simpa [qubitUnitary, Qubit.Z, finTwoEquiv, h, hu] using hm'
  · have hu : Function.update a q true = a := by simp [h]
    simpa [qubitUnitary, Qubit.Z, finTwoEquiv, h, hu] using hm'

private theorem cx_action {n : Nat} (c t : Fin n) (hct : c ≠ t)
    (v : Register n → ℂ) (a : Register n) :
    (Gate.cx c t hct).matrix.val.mulVec v a =
      v (Function.update a t (a t ^^ a c)) :=
  cnot_mul_apply c t hct (fun a _ => v a) a a

/-- Shared Bell-pair preparation. -/
def bell : Circuit 2 := [.h 0, .cx 0 1 (by decide)]

/-- Alice sends two classical bits by X followed by Z on her half. -/
def encode (b₁ b₂ : Bool) : Circuit 2 :=
  (if b₂ then [.x 0] else []) ++ (if b₁ then [.z 0] else [])

/-- Bob reverses Bell preparation. -/
def decode : Circuit 2 := [.cx 0 1 (by decide), .h 0]

def circuit (b₁ b₂ : Bool) : Circuit 2 := bell ++ encode b₁ b₂ ++ decode

/-- The exact input computational basis vector. -/
def input : StateVector 2 := fun x => if x 0 = false ∧ x 1 = false then 1 else 0

/-- The exact decoded classical pair. -/
def output (b₁ b₂ : Bool) : StateVector 2 :=
  fun x => if x 0 = b₁ ∧ x 1 = b₂ then 1 else 0

/-- The shared Bell pair has its two exact coherent amplitudes. -/
noncomputable def bellState : StateVector 2 := fun x => if x 0 = x 1 then root else 0

theorem bell_correct : bell.matrix.val.mulVec input = bellState := by
  ext x
  simp only [bell, Circuit.matrix_cons, Circuit.matrix_nil, one_mul,
    Matrix.UnitaryGroup.mul_val, ← Matrix.mulVec_mulVec, h_action, cx_action]
  cases h₀ : x 0 <;> cases h₁ : x 1 <;> simp [input, bellState, h₀, h₁]

/-- Both bits are decoded with their original ordering and with no extra phase. -/
theorem correct (b₁ b₂ : Bool) :
    (circuit b₁ b₂).matrix.val.mulVec input = output b₁ b₂ := by
  rw [circuit, Circuit.matrix_append, Circuit.matrix_append]
  simp only [Matrix.UnitaryGroup.mul_val, ← Matrix.mulVec_mulVec]
  rw [bell_correct]
  funext x
  cases b₁ <;> cases b₂
  all_goals simp only [encode, Bool.false_eq_true, ↓reduceIte, decode,
    Circuit.matrix_append, Circuit.matrix_cons, Circuit.matrix_nil,
    one_mul, Matrix.UnitaryGroup.mul_val, ← Matrix.mulVec_mulVec]
  all_goals simp only [h_action, x_action, z_action, cx_action]
  all_goals cases h₀ : x 0 <;> cases h₁ : x 1
  all_goals simp [bellState, output, h₀, h₁]
  all_goals ring_nf
  all_goals norm_num [show root ^ 2 = (1/2 : ℂ) by rw [pow_two, root_sq]]

/-- The theorem applies to the actual lowered U3/CNOT list. -/
theorem native_correct (b₁ b₂ : Bool) :
    (circuit b₁ b₂).toNative.matrix.val.mulVec input = output b₁ b₂ := by
  rw [Circuit.matrix_toNative, correct]

/-- Density semantics retains the exact decoded basis state. -/
theorem channel_correct (b₁ b₂ : Bool) :
    (circuit b₁ b₂).channel (Program.pureDensity input) =
      Program.pureDensity (output b₁ b₂) := by
  rw [Circuit.channel, Program.conj_pureDensity, correct]

/-- The complete probability of reading the intended pair is one. -/
theorem success_probability (b₁ b₂ : Bool) :
    Complex.normSq ((circuit b₁ b₂).matrix.val.mulVec input ![b₁,b₂]) = 1 := by
  rw [correct]
  simp [output]

end SQIR.Examples.Superdense
