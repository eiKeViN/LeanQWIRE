/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.Examples.NineQubitCode.PhaseWords

/-! # Shor's nine-qubit circuit and its full discrete error family

Counterpart of SQIR `examples/error-correction/NineQubitCode.v` at revision
`134fb942265091baa3e3972f78f72da41827351f`. The decoder retains eight syndrome wires.
-/

@[expose] public section
namespace SQIR.Examples.NineQubitCode
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 4000
set_option maxHeartbeats 800000

/-- Arbitrary phase words in one block, and at most one X in each of the three blocks. -/
structure Error where
  phaseBlock : Fin 3
  phases : List (Fin 3)
  bits : Fin 3 → Option (Fin 3)

def localPhases (e : Error) (j : Fin 3) : List (Fin 3) :=
  if j = e.phaseBlock then e.phases else []

def phaseAt (e : Error) (j : Fin 3) : Bool := phaseParity (localPhases e j)

def inputBasis (b : Bool) : Register 9 := ![b,false,false,false,false,false,false,false,false]
def leaderBasis (b : Bool) : Register 9 := ![b,false,false,b,false,false,b,false,false]

def blockOutputBasis (e : Error) (b : Bool) : Register 9 :=
  ![b ^^ phaseAt e 0, (blockSyndrome (e.bits 0)).1, (blockSyndrome (e.bits 0)).2,
    b ^^ phaseAt e 1, (blockSyndrome (e.bits 1)).1, (blockSyndrome (e.bits 1)).2,
    b ^^ phaseAt e 2, (blockSyndrome (e.bits 2)).1, (blockSyndrome (e.bits 2)).2]

def outputBasis (e : Error) (b : Bool) : Register 9 :=
  ![b, (blockSyndrome (e.bits 0)).1, (blockSyndrome (e.bits 0)).2,
    phaseAt e 0 ^^ phaseAt e 1, (blockSyndrome (e.bits 1)).1, (blockSyndrome (e.bits 1)).2,
    phaseAt e 0 ^^ phaseAt e 2, (blockSyndrome (e.bits 2)).1, (blockSyndrome (e.bits 2)).2]

def ket (x : Register 9) : Register 9 → ℂ := Pi.single x 1

def tripleProgram (a b c : UnitaryProgram 3) : UnitaryProgram 9 :=
  .par a (.par b c)

noncomputable def tripleMatrix (a b c : Matrix.unitaryGroup Block ℂ) :
    Matrix.unitaryGroup (Register 9) ℂ :=
  Matrix.unitaryTransport (Register.splitAdd 3 6)
    (Matrix.unitaryTensor a (Matrix.unitaryTransport (Register.splitAdd 3 3)
      (Matrix.unitaryTensor b c)))

def outerEncode : Circuit 9 := [.cx 0 3 (by decide), .cx 0 6 (by decide)]
def outerDecode : Circuit 9 := outerEncode ++
  nativeToffoli 6 3 0 (by decide) (by decide) (by decide)

def outerEncodePerm : Equiv.Perm (Register 9) :=
  Register.cnot 0 6 (by decide) * Register.cnot 0 3 (by decide)
def outerDecodePerm : Equiv.Perm (Register 9) :=
  Register.toffoli 6 3 0 (by decide) (by decide) (by decide) * outerEncodePerm

noncomputable def encode : UnitaryProgram 9 :=
  .seq outerEncode.toProgram
    (tripleProgram blockEncode.toProgram blockEncode.toProgram blockEncode.toProgram)

noncomputable def applyError (e : Error) : UnitaryProgram 9 :=
  tripleProgram ((blockPhase (localPhases e 0) ++ blockFlip (e.bits 0)).toProgram)
    ((blockPhase (localPhases e 1) ++ blockFlip (e.bits 1)).toProgram)
    ((blockPhase (localPhases e 2) ++ blockFlip (e.bits 2)).toProgram)

noncomputable def decode : UnitaryProgram 9 :=
  .seq (tripleProgram blockDecode.toProgram blockDecode.toProgram blockDecode.toProgram)
    outerDecode.toProgram

noncomputable def circuit (e : Error) : UnitaryProgram 9 :=
  .seq encode (.seq (applyError e) decode)

def blockCircuit (e : Error) (j : Fin 3) : Circuit 3 :=
  blockEncode ++ blockPhase (localPhases e j) ++ blockFlip (e.bits j) ++ blockDecode

private theorem triple_mul (a b c d e f : Matrix.unitaryGroup Block ℂ) :
    tripleMatrix (a*b) (c*d) (e*f) = tripleMatrix a c e * tripleMatrix b d f := by
  simp only [tripleMatrix, Matrix.unitaryTransport_mul, Matrix.unitaryTensor_mul]

/-- Parallel source operations retain their actual tensor semantics. -/
theorem circuit_factor (e : Error) : (circuit e).matrix =
    outerDecode.matrix * tripleMatrix (blockCircuit e 0).matrix (blockCircuit e 1).matrix
      (blockCircuit e 2).matrix * outerEncode.matrix := by
  simp only [circuit, encode, applyError, decode, tripleProgram, UnitaryProgram.matrix,
    Circuit.toProgram_matrix]
  change outerDecode.matrix * tripleMatrix blockDecode.matrix blockDecode.matrix blockDecode.matrix *
    tripleMatrix (blockPhase (localPhases e 0) ++ blockFlip (e.bits 0)).matrix
      (blockPhase (localPhases e 1) ++ blockFlip (e.bits 1)).matrix
      (blockPhase (localPhases e 2) ++ blockFlip (e.bits 2)).matrix *
    (tripleMatrix blockEncode.matrix blockEncode.matrix blockEncode.matrix * outerEncode.matrix) = _
  simp only [blockCircuit, Circuit.matrix_append]
  simp only [tripleMatrix, Matrix.unitaryTransport_mul, Matrix.unitaryTensor_mul, mul_assoc]

private theorem outerEncode_matrix : outerEncode.matrix = Matrix.unitaryPerm outerEncodePerm := by
  simp [outerEncode, outerEncodePerm, Gate.matrix, ← Matrix.unitaryPerm_mul]
private theorem outerDecode_matrix : outerDecode.matrix = Matrix.unitaryPerm outerDecodePerm := by
  simp [outerDecode, Circuit.matrix_append, outerDecodePerm, outerEncode_matrix, nativeToffoli_matrix,
    ← Matrix.unitaryPerm_mul]

private theorem perm_ket (p : Equiv.Perm (Register 9)) (x : Register 9) :
    (Matrix.unitaryPerm p).val.mulVec (ket x) = ket (p x) := by
  ext y
  simp only [ket, Matrix.mulVec_single_one, Matrix.col_apply, Matrix.unitaryPerm_apply, Pi.single_apply]
  simp [p.eq_symm_apply, eq_comm]

private theorem outerEncode_input (b : Bool) : outerEncodePerm (inputBasis b) = leaderBasis b := by
  cases b <;> decide

private theorem block_col (e : Error) (j : Fin 3) (b : Bool) (x : Block) :
    (blockCircuit e j).matrix.val x (blockInput b) =
      blockKet (blockOutput (b ^^ phaseAt e j) (e.bits j)) x := by
  simpa only [blockCircuit, blockKet, Matrix.mulVec_single_one, Matrix.col_apply, phaseAt] using
    congrFun (block_correct (localPhases e j) (e.bits j) b) x

private theorem register_eq (x y : Register 9) :
    x = y ↔ x 0 = y 0 ∧ x 1 = y 1 ∧ x 2 = y 2 ∧ x 3 = y 3 ∧ x 4 = y 4 ∧
      x 5 = y 5 ∧ x 6 = y 6 ∧ x 7 = y 7 ∧ x 8 = y 8 := by
  constructor
  · intro h; simp [h]
  · rintro ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩; ext q; fin_cases q <;> assumption

private theorem block_eq (x y : Block) : x = y ↔ x 0 = y 0 ∧ x 1 = y 1 ∧ x 2 = y 2 := by
  constructor
  · intro h; simp [h]
  · rintro ⟨h0,h1,h2⟩; ext q; fin_cases q <;> assumption

private theorem triple_basis (e : Error) (b : Bool) :
    (tripleMatrix (blockCircuit e 0).matrix (blockCircuit e 1).matrix
      (blockCircuit e 2).matrix).val.mulVec (ket (leaderBasis b)) = ket (blockOutputBasis e b) := by
  ext x
  simp only [ket, Matrix.mulVec_single_one, Matrix.col_apply, tripleMatrix,
    Matrix.unitaryTransport_apply, Matrix.unitaryTensor_apply]
  have h0 : ((Register.splitAdd 3 6) (leaderBasis b)).1 = blockInput b := by
    ext q; fin_cases q <;> rfl
  have h1 : ((Register.splitAdd 3 3) ((Register.splitAdd 3 6) (leaderBasis b)).2).1 = blockInput b := by
    ext q; fin_cases q <;> rfl
  have h2 : ((Register.splitAdd 3 3) ((Register.splitAdd 3 6) (leaderBasis b)).2).2 = blockInput b := by
    ext q; fin_cases q <;> rfl
  rw [h0,h1,h2,block_col,block_col,block_col]
  have hx0 : ((Register.splitAdd 3 6) x).1 = ![x 0,x 1,x 2] := by
    ext q; fin_cases q <;> rfl
  have hx1 : ((Register.splitAdd 3 3) ((Register.splitAdd 3 6) x).2).1 = ![x 3,x 4,x 5] := by
    ext q; fin_cases q <;> rfl
  have hx2 : ((Register.splitAdd 3 3) ((Register.splitAdd 3 6) x).2).2 = ![x 6,x 7,x 8] := by
    ext q; fin_cases q <;> rfl
  rw [hx0,hx1,hx2]
  simp only [blockKet, Pi.single_apply, block_eq, register_eq, blockOutputBasis,
    blockOutput, Register.splitAdd_left, Register.splitAdd_right,
    Matrix.cons_val_zero, Matrix.cons_val_succ]
  split_ifs <;> simp_all

/-- At most one block has odd phase parity, so the outer majority operation restores the logical bit. -/
private theorem outerDecode_output (e : Error) (b : Bool) :
    outerDecodePerm (blockOutputBasis e b) = outputBasis e b := by
  rcases e with ⟨p,zs,bits⟩
  fin_cases p
  all_goals cases hp : phaseParity zs
  all_goals cases b
  all_goals ext q; fin_cases q
  all_goals simp [outerDecodePerm, outerEncodePerm, blockOutputBasis, outputBasis,
    phaseAt, localPhases, phaseParity, hp, Register.cnot, Register.toffoli,
    Equiv.Perm.coe_mul, Function.update]

/-- The actual nine-qubit circuit corrects all source discrete error families. -/
theorem correct_basis (e : Error) (b : Bool) :
    (circuit e).matrix.val.mulVec (ket (inputBasis b)) = ket (outputBasis e b) := by
  rw [circuit_factor]
  simp only [Matrix.UnitaryGroup.mul_val, ← Matrix.mulVec_mulVec]
  rw [outerEncode_matrix, perm_ket, outerEncode_input, triple_basis,
    outerDecode_matrix, perm_ket, outerDecode_output]

/-- Actual emitted native U3/CNOT instructions inherit the exact recovery theorem. -/
theorem lower_correct_basis (e : Error) (b : Bool) :
    (NativeCircuit.matrix (circuit e).lower).val.mulVec (ket (inputBasis b)) =
      ket (outputBasis e b) := by
  rw [UnitaryProgram.lower_correct, correct_basis]

/-- No phase error and no bit error. -/
def noError : Error := ⟨0, [], fun _ => none⟩

/-- One X at a selected block and offset. -/
def oneBitError (j q : Fin 3) : Error := ⟨0, [], Function.update (fun _ => none) j (some q)⟩

/-- One Z at a selected block and offset. -/
def onePhaseError (j q : Fin 3) : Error := ⟨j, [q], fun _ => none⟩

/-- The source's phase-then-bit family, including a same-coordinate XZ error. -/
def phaseBitError (j : Fin 3) (zs : List (Fin 3)) (bits : Fin 3 → Option (Fin 3)) : Error :=
  ⟨j, zs, bits⟩

noncomputable def blockEncoded (b : Bool) : Block → ℂ :=
  (Real.sqrt (1/2) : ℂ) • (blockKet (blockUniform false) +
    (if b then (-1 : ℂ) else 1) • blockKet (blockUniform true))

/-- Independent tensor of GHZ-plus/minus blocks, with the source normalization. -/
noncomputable def encodedState (b : Bool) (x : Register 9) : ℂ :=
  blockEncoded b ((Register.splitAdd 3 6) x).1 *
    (blockEncoded b ((Register.splitAdd 3 3) ((Register.splitAdd 3 6) x).2).1 *
      blockEncoded b ((Register.splitAdd 3 3) ((Register.splitAdd 3 6) x).2).2)

/-- The physical encoder produces the independently specified three GHZ blocks. -/
theorem encode_basis (b : Bool) :
    encode.matrix.val.mulVec (ket (inputBasis b)) = encodedState b := by
  have hc (x : Block) : blockEncode.matrix.val x (blockInput b) = blockEncoded b x := by
    simpa only [blockKet, Matrix.mulVec_single_one, Matrix.col_apply, blockEncoded] using
      congrFun (blockEncode_correct b) x
  simp only [encode, UnitaryProgram.matrix, Circuit.toProgram_matrix,
    Matrix.UnitaryGroup.mul_val, ← Matrix.mulVec_mulVec]
  rw [outerEncode_matrix, perm_ket, outerEncode_input]
  ext x
  simp only [tripleProgram, UnitaryProgram.matrix, Circuit.toProgram_matrix, ket,
    Matrix.mulVec_single_one, Matrix.col_apply, Matrix.unitaryTransport_apply,
    Matrix.unitaryTensor_apply]
  have h0 : ((Register.splitAdd 3 6) (leaderBasis b)).1 = blockInput b := by
    ext q; fin_cases q <;> rfl
  have h1 : ((Register.splitAdd 3 3) ((Register.splitAdd 3 6) (leaderBasis b)).2).1 = blockInput b := by
    ext q; fin_cases q <;> rfl
  have h2 : ((Register.splitAdd 3 3) ((Register.splitAdd 3 6) (leaderBasis b)).2).2 = blockInput b := by
    ext q; fin_cases q <;> rfl
  rw [h0,h1,h2,hc,hc,hc]
  rfl

/-- Encoding retains arbitrary complex logical amplitudes. -/
theorem encode_correct (α β : ℂ) :
    encode.matrix.val.mulVec (α • ket (inputBasis false) + β • ket (inputBasis true)) =
      α • encodedState false + β • encodedState true := by
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, encode_basis, encode_basis]

/-- Every complex logical superposition is recovered with its exact error syndrome. -/
theorem correct (e : Error) (α β : ℂ) :
    (circuit e).matrix.val.mulVec (α • ket (inputBasis false) + β • ket (inputBasis true)) =
      α • ket (outputBasis e false) + β • ket (outputBasis e true) := by
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, correct_basis, correct_basis]

end SQIR.Examples.NineQubitCode
