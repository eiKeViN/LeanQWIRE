/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.UnitaryOps.NativeToffoli
public import SQIR.UnitaryOps.Projectors

/-! # Three-qubit repetition code with coherent syndrome recovery

Counterpart of `examples/error-correction/ThreeQubitCode.v` at SQIR revision
`134fb942265091baa3e3972f78f72da41827351f`. Wires 0–2 carry the code and wires
3–4 the syndrome. All correction gates are actual H/phase/CNOT lists: the Toffoli
is the existing exact fifteen-instruction decomposition.
-/

@[expose] public section
namespace SQIR.Examples.ThreeQubitCode

/-- The supported discrete error set: identity or one flip on a data coordinate. -/
inductive Error where
  | none | q0 | q1 | q2
  deriving DecidableEq, Repr

/-- Syndrome order is wire 3 followed by wire 4, matching the pinned source. -/
def syndrome : Error → Bool × Bool
  | .none => (false, false)
  | .q0 => (false, true)
  | .q1 => (true, false)
  | .q2 => (true, true)

def inputBasis (b : Bool) : Register 5 := ![b, false, false, false, false]
def encodedBasis (b : Bool) : Register 5 := ![b, b, b, false, false]
def encodedSyndromeBasis (b : Bool) (s : Bool × Bool) : Register 5 :=
  ![b, b, b, s.1, s.2]

def decodedSyndromeBasis (b : Bool) (s : Bool × Bool) : Register 5 :=
  ![b, false, false, s.1, s.2]

def outputBasis (e : Error) (b : Bool) : Register 5 :=
  ![b, false, false, (syndrome e).1, (syndrome e).2]

def ket (x : Register 5) : Register 5 → ℂ := Pi.single x 1

/-- The zero-controlled Toffoli is X on its first control, CCX, then X again. -/
def zccx (a b t : Fin 5) (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) : Circuit 5 :=
  [.x a] ++ nativeToffoli a b t hab hat hbt ++ [.x a]

def zccxPerm (a b t : Fin 5) (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) :
    Equiv.Perm (Register 5) :=
  Measurement.flipPerm a * Register.toffoli a b t hab hat hbt * Measurement.flipPerm a

private theorem x_matrix (q : Fin 5) :
    (Gate.x q).matrix = Matrix.unitaryPerm (Measurement.flipPerm q) :=
  Measurement.flip_matrix q

theorem zccx_matrix (a b t : Fin 5) (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) :
    (zccx a b t hab hat hbt).matrix = Matrix.unitaryPerm (zccxPerm a b t hab hat hbt) := by
  simp only [zccx, Circuit.matrix_append, Circuit.matrix_cons, Circuit.matrix_nil,
    one_mul, nativeToffoli_matrix, x_matrix, ← Matrix.unitaryPerm_mul, zccxPerm, mul_assoc]

/-- A permutation matrix sends a basis ket to the ket at the forward image. -/
theorem permutation_ket (p : Equiv.Perm (Register 5)) (x : Register 5) :
    (Matrix.unitaryPerm p).val.mulVec (ket x) = ket (p x) := by
  ext y
  simp only [ket, Matrix.mulVec_single_one, Pi.single_apply]
  simp only [Matrix.col_apply, Matrix.unitaryPerm_apply]
  simp [p.eq_symm_apply, eq_comm]

namespace BitFlip

def encode : Circuit 5 := [.cx 0 1 (by decide), .cx 0 2 (by decide)]
def decode : Circuit 5 := encode

def applyError : Error → Circuit 5
  | .none => []
  | .q0 => [.x 0]
  | .q1 => [.x 1]
  | .q2 => [.x 2]

/-- Literal source syndrome extraction and controlled correction, in execution order. -/
def recover : Circuit 5 :=
  [.cx 0 4 (by decide), .cx 1 4 (by decide),
   .cx 1 3 (by decide), .cx 2 3 (by decide), .cx 3 4 (by decide)] ++
  zccx 3 4 0 (by decide) (by decide) (by decide) ++
  zccx 4 3 1 (by decide) (by decide) (by decide) ++
  nativeToffoli 3 4 2 (by decide) (by decide) (by decide)

def circuit (e : Error) : Circuit 5 := encode ++ applyError e ++ recover ++ decode

def encodePerm : Equiv.Perm (Register 5) :=
  Register.cnot 0 2 (by decide) * Register.cnot 0 1 (by decide)

def errorPerm : Error → Equiv.Perm (Register 5)
  | .none => 1
  | .q0 => Measurement.flipPerm 0
  | .q1 => Measurement.flipPerm 1
  | .q2 => Measurement.flipPerm 2

def recoverPerm : Equiv.Perm (Register 5) :=
  Register.toffoli 3 4 2 (by decide) (by decide) (by decide) *
  zccxPerm 4 3 1 (by decide) (by decide) (by decide) *
  zccxPerm 3 4 0 (by decide) (by decide) (by decide) *
  Register.cnot 3 4 (by decide) * Register.cnot 2 3 (by decide) *
  Register.cnot 1 3 (by decide) * Register.cnot 1 4 (by decide) *
  Register.cnot 0 4 (by decide)

def circuitPerm (e : Error) : Equiv.Perm (Register 5) :=
  encodePerm * recoverPerm * errorPerm e * encodePerm

theorem encode_matrix : encode.matrix = Matrix.unitaryPerm encodePerm := by
  simp [encode, encodePerm, Circuit.matrix_cons, Gate.matrix, ← Matrix.unitaryPerm_mul]

theorem error_matrix (e : Error) : (applyError e).matrix = Matrix.unitaryPerm (errorPerm e) := by
  cases e <;> simp [applyError, errorPerm, Circuit.matrix_cons, x_matrix]

theorem recover_matrix : recover.matrix = Matrix.unitaryPerm recoverPerm := by
  simp only [recover, Circuit.matrix_append, Circuit.matrix_cons, Circuit.matrix_nil,
    one_mul, zccx_matrix, nativeToffoli_matrix, Gate.matrix, ← Matrix.unitaryPerm_mul]
  congr 1


theorem circuit_matrix (e : Error) : (circuit e).matrix = Matrix.unitaryPerm (circuitPerm e) := by
  simp only [circuit, Circuit.matrix_append, decode, encode_matrix, error_matrix,
    recover_matrix, ← Matrix.unitaryPerm_mul, circuitPerm]
  congr 1


/-- Finite Boolean evaluation establishes the actual circuit's action on both code words. -/
theorem circuitPerm_input (e : Error) (b : Bool) :
    circuitPerm e (inputBasis b) = outputBasis e b := by
  cases e <;> cases b <;> decide

theorem encode_basis (b : Bool) : encode.matrix.val.mulVec (ket (inputBasis b)) =
    ket (encodedBasis b) := by
  rw [encode_matrix, permutation_ket]
  congr 1
  cases b <;> decide

/-- Encoding preserves arbitrary complex superpositions. -/
theorem encode_correct (α β : ℂ) :
    encode.matrix.val.mulVec (α • ket (inputBasis false) + β • ket (inputBasis true)) =
      α • ket (encodedBasis false) + β • ket (encodedBasis true) := by
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, encode_basis, encode_basis]

/-- Decoding preserves both syndrome wires, for each possible syndrome. -/
theorem decode_basis (b : Bool) (s : Bool × Bool) :
    decode.matrix.val.mulVec (ket (encodedSyndromeBasis b s)) =
      ket (decodedSyndromeBasis b s) := by
  rw [show decode = encode from rfl, encode_matrix, permutation_ket]
  congr 1
  rcases s with ⟨s, t⟩
  cases b <;> cases s <;> cases t <;> decide

/-- Recovery restores the repeated codeword and writes its error syndrome. -/
theorem recover_correct_basis (e : Error) (b : Bool) :
    (applyError e ++ recover).matrix.val.mulVec (ket (encodedBasis b)) =
      ket (encodedSyndromeBasis b (syndrome e)) := by
  rw [Circuit.matrix_append, error_matrix, recover_matrix, ← Matrix.unitaryPerm_mul,
    permutation_ket]
  congr 1
  cases e <;> cases b <;> decide

/-- Exact recovery, retaining the syndrome and all complex amplitudes. -/
theorem correct_basis (e : Error) (b : Bool) :
    (circuit e).matrix.val.mulVec (ket (inputBasis b)) = ket (outputBasis e b) := by
  rw [circuit_matrix, permutation_ket, circuitPerm_input]

/-- No normalization or reality assumption on the two logical amplitudes is needed. -/
theorem correct (e : Error) (α β : ℂ) :
    (circuit e).matrix.val.mulVec (α • ket (inputBasis false) + β • ket (inputBasis true)) =
      α • ket (outputBasis e false) + β • ket (outputBasis e true) := by
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, correct_basis, correct_basis]

end BitFlip
end SQIR.Examples.ThreeQubitCode
