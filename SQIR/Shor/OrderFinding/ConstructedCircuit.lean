/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.Shor.OrderFinding.Initialization
public import SQIR.Shor.OrderFinding.ModularPowers
public import SQIR.Shor.Arithmetic.ModularMultiply

/-! # The constructed clean-arithmetic Shor circuit and its actual sampler

Each controlled power uses one synthesized modular multiplier for a classically
computed residue. The circuit begins on all zeroes and includes the actual X
which prepares one in the data register. Correct sampling and postprocessing
follow from the arithmetic implementation theorem, without a circuit premise.
-/

@[expose] public section
noncomputable section
namespace SQIR.Shor.Constructed
open scoped BigOperators Classical
open Examples
open Arithmetic
set_option backward.isDefEq.respectTransparency false

/-- Total physical estimator/data/workspace width of this implementation. -/
def qubits (m n : Nat) : Nat := m+(n+Modular.workspace n)

/-- Actual constant-multiplier programs in descending estimator-bit order. -/
def powers (m n a N : Nat) : Fin m → UnitaryProgram (n+Modular.workspace n) :=
  fun q => Modular.program n N (powerConstant m a N q)

/-- Complete state-preparation and efficient variable-power QPE program. -/
def circuit (m n a N : Nat) : UnitaryProgram (qubits m n) :=
  .seq (Initialization.prepare m n (Modular.workspace n)) (QPE.variableCircuit (powers m n a N))

/-- Complete all-zero input to the actual emitted circuit. -/
def zeroInput (m n : Nat) : Register (qubits m n) → ℂ :=
  Pi.single (Initialization.zero (qubits m n)) 1

theorem zeroInput_normalized (m n : Nat) :
    ∑ x, Complex.normSq (zeroInput m n x) = 1 :=
  Initialization.zero_normalized (qubits m n)

/-- The emitted preparation produces the required physical clean input internally. -/
theorem circuit_zero (m n a N : Nat) :
    (circuit m n a N).matrix.val.mulVec (zeroInput m n) =
      (QPE.variableCircuit (powers m n a N)).matrix.val.mulVec
        (QPE.joint (Pi.single (Initialization.zero m) 1)
          (Pi.single (Orbit.cleanEncoding n (Modular.workspace n) 1) 1)) := by
  change ((QPE.variableCircuit (powers m n a N)).matrix.val *
    (Initialization.prepare m n (Modular.workspace n)).matrix.val).mulVec _ = _
  rw [← Matrix.mulVec_mulVec]
  change (QPE.variableCircuit (powers m n a N)).matrix.val.mulVec
    ((Initialization.prepare m n (Modular.workspace n)).matrix.val.mulVec
      (Pi.single (Initialization.zero (m+(n+Modular.workspace n))) 1)) = _
  rw [Initialization.prepare_zero]

/-- Complete Born distribution of the actual native instruction list on zero input. -/
def fullSampler (m n a N : Nat) : PMF (Register (qubits m n)) :=
  circuitPMF (circuit m n a N) (zeroInput m n) (zeroInput_normalized m n)

/-- Measure every estimator bit, summing all data/workspace outcomes, and decode BE. -/
def gridSampler (m n a N : Nat) : PMF (Fin (2^m)) :=
  ((fullSampler m n a N).map (fun z => ((Register.splitAdd m (n+Modular.workspace n)) z).1)).map
    (Register.toFinBE m)

/-- The complete constructed native output has the proved orbit-input sampling law. -/
theorem fullSampler_eq_variable {m n a N : Nat} [NeZero N]
    (hN : 1 < N) (ha : a.Coprime N) :
    fullSampler m n a N =
      circuitPMF (QPE.variableCircuit (powers m n a N))
        (OrderFinding.initial m (Orbit.cleanModularOrbit n (Modular.workspace n) a N))
        (OrderFinding.initial_normalized m (Orbit.cleanModularOrbit n (Modular.workspace n) a N)) := by
  let : NeZero (orderOf (a : ZMod N)) := ⟨Nat.ne_of_gt (ZMod.orderOf_natCast_pos ha)⟩
  ext z
  simp only [fullSampler, circuitPMF, Born.pmf_apply, UnitaryProgram.lower_correct]
  rw [circuit_zero, OrderFinding.initial_clean_modular hN]
  rfl

/-- The actual circuit's estimator distribution agrees at every finite integer label. -/
theorem gridSampler_eq_variable {m n a N : Nat} [NeZero N]
    (hN : 1 < N) (ha : a.Coprime N) :
    gridSampler m n a N = OrderFinding.cleanVariableGridSampler (n := n)
      (w := Modular.workspace n) ha (powers m n a N) := by
  let : NeZero (orderOf (a : ZMod N)) := ⟨Nat.ne_of_gt (ZMod.orderOf_natCast_pos ha)⟩
  change gridSampler m n a N = OrderFinding.variableGridSampler (powers m n a N)
    (Orbit.cleanModularOrbit n (Modular.workspace n) a N)
  unfold gridSampler OrderFinding.variableGridSampler OrderFinding.variableEstimatorSampler
  rw [fullSampler_eq_variable hN ha]

/-- Actual synthesized arithmetic discharges every descending modular-power contract. -/
theorem powers_implements {m n a N : Nat} (hN : 1 < N) (hwidth : N < 2^n)
    (ha : a.Coprime N) (q : Fin m) :
    Orbit.ImplementsCleanModularMultiply (n := n) (w := Modular.workspace n)
      (powers m n a N q) (powerConstant m a N q) N := by
  exact Modular.program_implements hN hwidth (powerConstant_lt (by omega) q)
    (powerConstant_coprime ha q)

/-- Complete law correspondence with the reference order-finding sampler follows
from proved arithmetic correctness; no implementation premise is supplied. -/
theorem sampler_eq_reference {m n a N : Nat} [NeZero N]
    (hN : 1 < N) (hwidth : N < 2^n) (ha : a.Coprime N) (haN : a < N) :
    gridSampler m n a N = OrderFinding.cleanModularGridSampler (n := n)
      (w := Modular.workspace n) m ha (Modular.program n N a) := by
  rw [gridSampler_eq_variable hN ha]
  exact OrderFinding.cleanVariableGridSampler_eq ha (Modular.program n N a)
    (Modular.program_implements hN hwidth haN ha) (powers m n a N)
    (powers_implements hN hwidth ha)

/-- A favorable base in the intended interval has the final checked recovery bound
for the actual synthesized circuit, starting on all zeroes. -/
theorem postprocess_success {n a N : Nat} [NeZero N]
    (hapos : 0 < a) (hN : 1 < N) (hwidth : N < 2^n)
    (ha : a.Coprime N) (haN : a < N)
    (heven : Even (orderOf (a : ZMod N)))
    (hneg : a^(orderOf (a : ZMod N)/2) % N ≠ N-1) :
    (1/4 : ℝ)/((N.log2 : ℝ)+1) ≤
      (((gridSampler (estimatorWidth N) n a N).map
        (fun y => postprocess a N (estimatorWidth N) y.val)).toOuterMeasure
          {o | o.isSome}).toReal := by
  rw [sampler_eq_reference hN hwidth ha haN]
  exact OrderFinding.clean_modular_default_success hapos hN ha hwidth.le heven hneg
    (Modular.program n N a) (Modular.program_implements hN hwidth haN ha)

/-- The computed arithmetic width also discharges the final representation premise. -/
theorem default_success {a N : Nat} [NeZero N]
    (hapos : 0 < a) (hN : 1 < N) (ha : a.Coprime N) (haN : a < N)
    (heven : Even (orderOf (a : ZMod N)))
    (hneg : a^(orderOf (a : ZMod N)/2) % N ≠ N-1) :
    (1/4 : ℝ)/((N.log2 : ℝ)+1) ≤
      (((gridSampler (estimatorWidth N) (arithmeticWidth N) a N).map
        (fun y => postprocess a N (estimatorWidth N) y.val)).toOuterMeasure
          {o | o.isSome}).toReal :=
  postprocess_success hapos hN (arithmeticWidth_bounds (by omega)).1 ha haN heven hneg

end SQIR.Shor.Constructed
