/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.Shor.OrderFinding.ConstructedCircuit
public import SQIR.Shor.ExtrShor.SymbolicQPE
public import SQIR.Shor.Arithmetic.ModularMultiply
public import SQIR.Shor.ExtrShor.QASM

/-! # Executable exact-angle gate plan for the complete Shor circuit

No real number is evaluated during generation. The rational-angle native list
is executable, and its mathematical realization is the constructed circuit.
-/

@[expose] public section
namespace SQIR.Shor.Executable
open Arithmetic Examples
set_option backward.isDefEq.respectTransparency false

def prepare (m n w : Nat) : SymbolicNative.Circuit (m+(n+w)) :=
  if hn : 0 < n then
    SymbolicNative.Circuit.ofNamed [.x (Initialization.dataOneWire m n w hn)]
  else []

theorem prepare_realize (m n w : Nat) :
    (prepare m n w).realize = (Initialization.prepare m n w).lower := by
  by_cases hn : 0 < n <;>
    simp [prepare, Initialization.prepare, hn, SQIR.Circuit.toProgram,
      NativeCircuit.lower_toProgram, SymbolicNative.Circuit.realize_ofNamed,
      UnitaryProgram.lower]

theorem prepare_length_le (m n w : Nat) : (prepare m n w).length ≤ 1 := by
  unfold prepare
  split_ifs <;> simp [SymbolicNative.Circuit.ofNamed]

/-- Every controlled power is a single generated modular multiplier. -/
def powers (m n a N : Nat) : Fin m → SymbolicNative.Circuit (n+Modular.workspace n) :=
  fun q => Modular.symbolicProgram n N (powerConstant m a N q)

/-- The complete plan is a computable list of exact rational*pi U3 and CNOT instructions. -/
def circuit (m n a N : Nat) : SymbolicNative.Circuit (Constructed.qubits m n) :=
  prepare m n (Modular.workspace n) ++ SymbolicQPE.circuit (powers m n a N)

/-- Exact operator correspondence, including global phase, justifies export and execution. -/
theorem circuit_matrix (m n a N : Nat) :
    (circuit m n a N).realize.matrix = (Constructed.circuit m n a N).matrix := by
  rw [circuit, SymbolicNative.Circuit.realize_append, NativeCircuit.matrix_append,
    prepare_realize, UnitaryProgram.lower_correct, SymbolicQPE.circuit_matrix]
  have hW : ∀ q : Fin m,
      ((powers m n a N q).realize.toProgram).matrix = (Constructed.powers m n a N q).matrix := by
    intro q
    simp only [powers, Constructed.powers, Modular.symbolicProgram_realize,
      NativeCircuit.toProgram_matrix, UnitaryProgram.lower_correct]
  have hP := QPE.variablePowersList_congr (qs := List.finRange m) hW
  change _ = (Constructed.circuit m n a N).matrix
  simp only [Constructed.circuit, QPE.variableCircuit, QPE.variablePowers,
    UnitaryProgram.matrix, hP]

/-- Resource bound on the actual exported list, supplied with a uniform multiplier bound. -/
theorem circuit_length_le_of_multiplier_bound (m n a N B : Nat)
    (hB : ∀ q : Fin m, (Modular.symbolicProgram n N (powerConstant m a N q)).length ≤ B) :
    (circuit m n a N).length ≤ 1+15*m*B+3*m^2+4*m := by
  have h := SymbolicQPE.circuit_length_le_of_multiplier_bound (powers m n a N) B hB
  have hp := prepare_length_le m n (Modular.workspace n)
  rw [circuit, List.length_append]
  omega

/-- Assembly measures estimator bits in the postprocessor's proven integer convention. -/
def assembly (m n a N : Nat) : Except QWIRE.QASM.Syntax.RenderError String :=
  Assembly.render m (by simp [Constructed.qubits]) (circuit m n a N)

noncomputable section

/-- Born law of the exact exported native instruction list on its all-zero input. -/
def fullSampler (m n a N : Nat) : PMF (Register (Constructed.qubits m n)) :=
  circuitPMF ((circuit m n a N).realize.toProgram) (Constructed.zeroInput m n)
    (Constructed.zeroInput_normalized m n)

/-- Export preserves the complete physical distribution, including all workspace outcomes. -/
theorem fullSampler_eq (m n a N : Nat) :
    fullSampler m n a N = Constructed.fullSampler m n a N := by
  ext z
  simp only [fullSampler, Constructed.fullSampler, circuitPMF, Born.pmf_apply,
    UnitaryProgram.lower_correct, NativeCircuit.toProgram_matrix, circuit_matrix]

/-- Actual exported-program measurement, with the same proved BE integer decoding. -/
def gridSampler (m n a N : Nat) : PMF (Fin (2^m)) :=
  ((fullSampler m n a N).map (fun z =>
    ((Register.splitAdd m (n+Modular.workspace n)) z).1)).map (Register.toFinBE m)

theorem gridSampler_eq (m n a N : Nat) :
    gridSampler m n a N = Constructed.gridSampler m n a N := by
  unfold gridSampler Constructed.gridSampler
  rw [fullSampler_eq]

end

end SQIR.Shor.Executable
