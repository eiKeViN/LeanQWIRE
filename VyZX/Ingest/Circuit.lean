/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VyZX.Ingest.Placement
public import VyZX.Gates.GateRules
public import VyZX.CoreRules.GadgetRules
public import SQIR.Syntax.Frontend

/-! # Exact and source-normalized import of actual SQIR circuits

The normalized importer retains the full SQIR amplitude operator. The source-style
raw importer records one inverse-square-root factor per CNOT, including in long
circuits and on nonadjacent operands. Rational SQIR phases are multiples of π.
-/
@[expose] public section
namespace VyZX
open SQIR

def gateCnotCount {n : Nat} : Gate n → Nat
  | .cx _ _ _ => 1
  | _ => 0

def cnotCount {n : Nat} : Circuit n → Nat
  | [] => 0
  | g :: gs => gateCnotCount g + cnotCount gs

theorem cnotCount_append {n : Nat} (c d : Circuit n) :
    cnotCount (c ++ d) = cnotCount c + cnotCount d := by
  induction c with
  | nil => simp [cnotCount]
  | cons g gs ih => simp [cnotCount, ih, Nat.add_assoc]

/-- Exact gate import on the existing SQIR register, including its actual operand order. -/
noncomputable def ZX.ingestGate {n : Nat} : Gate n → ZX n n
  | .h q => placeOne q .box
  | .x q => placeOne q xGate
  | .z q => placeOne q zGate
  | .phase a q => placeOne q (rzGate ((a : ℝ) * Real.pi))
  | .cx c t hct => placeTwo c t hct cnotNormalized

/-- Source-style gate import retains the unnormalized CNOT graph. -/
noncomputable def ZX.ingestGateRaw {n : Nat} : Gate n → ZX n n
  | .cx c t hct => placeTwo c t hct cnotRaw
  | g => ingestGate g

theorem ZX.denote_ingestGate {n : Nat} (g : Gate n) :
    (ingestGate g).denote = g.matrix.val := by
  cases g with
  | h q =>
    apply denote_placeOne q box (qubitUnitary Qubit.H)
    intro y x
    change hadamards 1 y x = hadamard (y 0) (x 0)
    exact hadamards_one y x
  | x q =>
    exact denote_placeOne q xGate (qubitUnitary Qubit.X) denote_xGate
  | z q =>
    exact denote_placeOne q zGate (qubitUnitary Qubit.Z) denote_zGate
  | phase a q =>
    apply denote_placeOne q (rzGate ((a : ℝ) * Real.pi)) (qubitUnitary (Qubit.phaseQ a))
    intro y x
    rw [denote_rzGate]
    rfl
  | cx c t hct =>
    simpa only [ingestGate, one_smul] using
      denote_placeTwo_cnot c t hct cnotNormalized 1
        (by simpa only [one_smul] using denote_cnotNormalized)

theorem ZX.denote_ingestGateRaw {n : Nat} (g : Gate n) :
    (ingestGateRaw g).denote = (Real.sqrt 2 : ℂ)⁻¹ ^ gateCnotCount g • g.matrix.val := by
  cases g with
  | h q | x q | z q | phase a q =>
    simpa only [ingestGateRaw, gateCnotCount, pow_zero, one_smul] using denote_ingestGate _
  | cx c t hct =>
    simpa only [ingestGateRaw, gateCnotCount, pow_one] using
      denote_placeTwo_cnot c t hct cnotRaw _ denote_cnotRaw

/-- Arbitrary-length SQIR circuits execute in their existing left-to-right list order. -/
noncomputable def ZX.ingestCircuit {n : Nat} : Circuit n → ZX n n
  | [] => wires n
  | g :: gs => (ingestGate g).compose (ingestCircuit gs)

noncomputable def ZX.ingestCircuitRaw {n : Nat} : Circuit n → ZX n n
  | [] => wires n
  | g :: gs => (ingestGateRaw g).compose (ingestCircuitRaw gs)

@[simp] theorem ZX.denote_ingestCircuit {n : Nat} (c : Circuit n) :
    (ingestCircuit c).denote = c.matrix.val := by
  induction c with
  | nil => simp [ingestCircuit]
  | cons g gs ih =>
    simp only [ingestCircuit, denote_compose, denote_ingestGate, ih,
      Circuit.matrix_cons, Matrix.UnitaryGroup.mul_val]

/-- Every raw CNOT contributes its nonunit amplitude factor to the complete circuit. -/
theorem ZX.denote_ingestCircuitRaw {n : Nat} (c : Circuit n) :
    (ingestCircuitRaw c).denote = (Real.sqrt 2 : ℂ)⁻¹ ^ cnotCount c • c.matrix.val := by
  induction c with
  | nil => simp [ingestCircuitRaw, cnotCount]
  | cons g gs ih =>
    simp only [ingestCircuitRaw, denote_compose, ih, denote_ingestGateRaw,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, Circuit.matrix_cons,
      Matrix.UnitaryGroup.mul_val, cnotCount, pow_add]

theorem ZX.ingestCircuitRaw_proportionalBy {n : Nat} (c : Circuit n) :
    ProportionalBy ((Real.sqrt 2 : ℂ)⁻¹ ^ cnotCount c)
      (ingestCircuitRaw c) (ingestCircuit c) := by
  refine ⟨?_, pow_ne_zero _ (inv_ne_zero sqrtTwo_ne_zero)⟩
  rw [denote_ingestCircuitRaw, denote_ingestCircuit]

theorem ZX.ingestCircuit_append {n : Nat} (c d : Circuit n) :
    Exact (ingestCircuit (c ++ d)) ((ingestCircuit c).compose (ingestCircuit d)) := by
  simp only [Exact, denote_ingestCircuit, denote_compose,
    Circuit.matrix_append, Matrix.UnitaryGroup.mul_val]

theorem ZX.ingestCircuitRaw_append {n : Nat} (c d : Circuit n) :
    Exact (ingestCircuitRaw (c ++ d)) ((ingestCircuitRaw c).compose (ingestCircuitRaw d)) := by
  change _ = _
  induction c with
  | nil => simp [ingestCircuitRaw]
  | cons g gs ih =>
    simp only [List.cons_append, ingestCircuitRaw, denote_compose, ih, Matrix.mul_assoc]

theorem ZX.ingestCircuit_dagger {n : Nat} (c : Circuit n) :
    Exact (ingestCircuit c.dagger) (ingestCircuit c).adjoint := by
  simp only [Exact, denote_ingestCircuit, denote_adjoint, Circuit.matrix_dagger,
    Matrix.UnitaryGroup.inv_val]
  rfl

/-- Checked raw-natural import rejects bad operands rather than replacing them by identity. -/
noncomputable def ZX.ingestChecked (n : Nat) (raw : RawCircuit) : Option (ZX n n) :=
  (RawCircuit.check n raw).map ingestCircuit

@[simp] theorem ZX.ingestChecked_erase {n : Nat} (c : Circuit n) :
    ingestChecked n c.erase = some (ingestCircuit c) := by
  simp [ingestChecked]

theorem ZX.ingestChecked_isSome_iff (n : Nat) (raw : RawCircuit) :
    (ingestChecked n raw).isSome = true ↔ raw.WellFormed n := by
  simp [ingestChecked]

/-- Successful checking preserves the complete external instruction sequence and its matrix. -/
theorem ZX.ingestChecked_correct {n : Nat} {raw : RawCircuit} {d : ZX n n}
    (h : ingestChecked n raw = some d) :
    ∃ c : Circuit n, c.erase = raw ∧ d.denote = c.matrix.val := by
  unfold ingestChecked at h
  cases hc : RawCircuit.check n raw with
  | none => simp [hc] at h
  | some c =>
    simp only [hc, Option.map_some, Option.some.injEq] at h
    subst d
    exact ⟨c, RawCircuit.erase_of_check hc, denote_ingestCircuit c⟩

end VyZX
