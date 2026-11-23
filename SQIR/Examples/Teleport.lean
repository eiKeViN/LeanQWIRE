/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.Equivalences.HadamardDuality
public import SQIR.UnitaryOps.NativeLowering
public import SQIR.Syntax.ProgramGates
public import SQIR.NDSem

/-! # SQIR teleportation

Counterpart of the coherent, density and nondeterministic teleportation examples in
`examples/examples/Teleport.v` at revision `134fb942265091baa3e3972f78f72da41827351f`.
Wire 0 is the input, wire 1 Alice's Bell half, and wire 2 Bob's output.
-/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace SQIR.Examples.Teleport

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

private theorem cx_action {n : Nat} (c t : Fin n) (hct : c ≠ t)
    (v : Register n → ℂ) (a : Register n) :
    (Gate.cx c t hct).matrix.val.mulVec v a =
      v (Function.update a t (a t ^^ a c)) :=
  cnot_mul_apply c t hct (fun a _ => v a) a a

private theorem x_action {n : Nat} (q : Fin n) (v : Register n → ℂ) (a : Register n) :
    (Gate.x q).matrix.val.mulVec v a = v (Function.update a q (!(a q))) :=
  x_mul_apply q (fun a _ => v a) a a

/-- Source Bell preparation, acting beside the unknown input. -/
def bell : Circuit 3 := [.h 1, .cx 1 2 (by decide)]
/-- Alice's coherent operations before the two unread measurements. -/
def alice : Circuit 3 := [.cx 0 1 (by decide), .h 0]
/-- Bob's CX and decomposed CZ corrections, with their exact phases. -/
def correction : Circuit 3 := [.cx 1 2 (by decide), .h 2, .cx 0 2 (by decide), .h 2]

def coherent : Circuit 3 := alice ++ correction

def input (ψ : Bool → ℂ) : StateVector 3 :=
  fun x => if x 1 = false ∧ x 2 = false then ψ (x 0) else 0

noncomputable def bellState (ψ : Bool → ℂ) : StateVector 3 :=
  fun x => if x 1 = x 2 then root * ψ (x 0) else 0

/-- Alice's complete amplitude function, including both correction bits. -/
noncomputable def aliceState (ψ : Bool → ℂ) : StateVector 3 :=
  fun x => (if x 0 && (x 1 ^^ x 2) then -1 else 1) * (ψ (x 1 ^^ x 2) / 2)

/-- The restored output with both Alice coordinates reset. -/
def output (ψ : Bool → ℂ) : StateVector 3 :=
  fun x => if x 0 = false ∧ x 1 = false then ψ (x 2) else 0

/-- Bell preparation is connected to the actual H/CNOT circuit. -/
theorem bell_correct (ψ : Bool → ℂ) : bell.matrix.val.mulVec (input ψ) = bellState ψ := by
  ext x
  simp only [bell, Circuit.matrix_cons, Circuit.matrix_nil, one_mul,
    Matrix.UnitaryGroup.mul_val, ← Matrix.mulVec_mulVec, cx_action, h_action]
  cases h₀ : x 0 <;> cases h₁ : x 1 <;> cases h₂ : x 2 <;>
    simp [input, bellState, h₀, h₁, h₂]

/-- Exact Alice amplitudes before measurement, for every input including zero. -/
theorem alice_correct (ψ : Bool → ℂ) :
    alice.matrix.val.mulVec (bellState ψ) = aliceState ψ := by
  ext x
  simp only [alice, Circuit.matrix_cons, Circuit.matrix_nil, one_mul,
    Matrix.UnitaryGroup.mul_val, ← Matrix.mulVec_mulVec, h_action, cx_action]
  cases h₀ : x 0 <;> cases h₁ : x 1 <;> cases h₂ : x 2
  all_goals simp [bellState, aliceState, h₀, h₁, h₂]
  all_goals ring_nf
  all_goals norm_num [show root ^ 2 = (1/2 : ℂ) by rw [pow_two, root_sq]]
  all_goals ring

/-- Bob's actual decomposed gate list acts by the source CX then CZ. -/
theorem correction_action (v : StateVector 3) (x : Register 3) :
    correction.matrix.val.mulVec v x =
      (if x 0 && x 2 then -1 else 1) * v (Function.update x 2 (x 2 ^^ x 1)) := by
  have hm : correction.matrix.val =
      Matrix.diagonal (fun x : Register 3 => if x 0 && x 2 then (-1 : ℂ) else 1) *
        (Gate.cx 1 2 (by decide)).matrix.val := by
    simp only [correction, Circuit.matrix_cons, Circuit.matrix_nil, one_mul,
      Matrix.UnitaryGroup.mul_val]
    change ((Gate.h (2 : Fin 3)).matrix * (Gate.cx 0 2 (by decide)).matrix *
      (Gate.h 2).matrix).val * (Gate.cx 1 2 (by decide)).matrix.val = _
    rw [hch_diagonal]
  rw [hm, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]
  rw [cx_action]

/-- The coherent circuit leaves Alice in two plus states and transfers the input exactly. -/
theorem coherent_correct (ψ : Bool → ℂ) :
    coherent.matrix.val.mulVec (bellState ψ) = fun x => ψ (x 2) / 2 := by
  ext x
  simp only [coherent, Circuit.matrix_append, Matrix.UnitaryGroup.mul_val,
    ← Matrix.mulVec_mulVec, alice_correct, correction_action]
  cases h₀ : x 0 <;> cases h₁ : x 1 <;> cases h₂ : x 2 <;>
    simp [aliceState, h₀, h₁]

/-- Source measured protocol: Bell preparation, Alice's measurements, coherent Bob
corrections, then reset Alice's two wires. -/
noncomputable def program : Program 3 :=
  .seq (.unitary bell.toProgram)
    (.seq (.unitary alice.toProgram)
      (.seq (.observe 1) (.seq (.observe 0)
        (.seq (.unitary correction.toProgram) (.seq (.reset 1) (.reset 0))))))

/-- One of Alice's four projected unnormalized branches. -/
noncomputable def branchState (ψ : Bool → ℂ) (q a : Bool) : StateVector 3 :=
  fun x => if x 0 = q ∧ x 1 = a then aliceState ψ x else 0

/-- Corrected state before resets: Alice's known bits and half the input on Bob's wire. -/
noncomputable def correctedState (ψ : Bool → ℂ) (q a : Bool) : StateVector 3 :=
  fun x => if x 0 = q ∧ x 1 = a then ψ (x 2) / 2 else 0

theorem correction_branch (ψ : Bool → ℂ) (q a : Bool) :
    correction.matrix.val.mulVec (branchState ψ q a) = correctedState ψ q a := by
  ext x
  rw [correction_action]
  cases q <;> cases a <;> cases h₀ : x 0 <;> cases h₁ : x 1 <;> cases h₂ : x 2 <;>
    simp [branchState, correctedState, aliceState, h₀, h₁, h₂]

private theorem corrected_ne_zero (ψ : Bool → ℂ) (hψ : ψ ≠ 0) (q a : Bool) :
    correctedState ψ q a ≠ 0 := by
  intro h
  apply hψ
  funext b
  have hb := congrFun h ![q,a,b]
  simpa [correctedState] using hb

private theorem branch_ne_zero (ψ : Bool → ℂ) (hψ : ψ ≠ 0) (q a : Bool) :
    branchState ψ q a ≠ 0 := by
  intro h
  apply hψ
  funext b
  have hb := congrFun h ![q,a,a ^^ b]
  cases q <;> cases a <;> cases b <;> simpa [branchState, aliceState] using hb

/-- Alice's first projection, before her input-qubit measurement. -/
noncomputable def firstBranch (ψ : Bool → ℂ) (a : Bool) : StateVector 3 :=
  fun x => if x 1 = a then aliceState ψ x else 0

private theorem first_ne_zero (ψ : Bool → ℂ) (hψ : ψ ≠ 0) (a : Bool) :
    firstBranch ψ a ≠ 0 := by
  intro h
  apply hψ
  funext b
  have hb := congrFun h ![false,a,a ^^ b]
  cases a <;> cases b <;> simpa [firstBranch, aliceState] using hb

private theorem project_alice (ψ : Bool → ℂ) (a : Bool) :
    (Measurement.projector (1 : Fin 3) a).mulVec (aliceState ψ) = firstBranch ψ a := by
  ext x; simp [Measurement.projector_mulVec, firstBranch]

private theorem project_first (ψ : Bool → ℂ) (q a : Bool) :
    (Measurement.projector (0 : Fin 3) q).mulVec (firstBranch ψ a) = branchState ψ q a := by
  ext x
  simp [Measurement.projector_mulVec, firstBranch, branchState, ite_and]

private theorem project_corrected (ψ : Bool → ℂ) (q a o : Bool) :
    (Measurement.projector (1 : Fin 3) o).mulVec (correctedState ψ q a) =
      if o = a then correctedState ψ q a else 0 := by
  ext x
  cases o <;> cases a <;> cases hx : x 1 <;>
    simp [Measurement.projector_mulVec, correctedState, hx]

private theorem project_corrected_zero (ψ : Bool → ℂ) (q a o : Bool) :
    (Measurement.projector (0 : Fin 3) o).mulVec (correctedState ψ q a) =
      if o = q then correctedState ψ q a else 0 := by
  ext x
  cases o <;> cases q <;> cases hx : x 0 <;>
    simp [Measurement.projector_mulVec, correctedState, hx]

private theorem x_corrected_one (ψ : Bool → ℂ) (q a : Bool) :
    (Gate.x (1 : Fin 3)).matrix.val.mulVec (correctedState ψ q a) =
      correctedState ψ q (!a) := by
  ext x
  rw [x_action]
  cases a <;> cases hx : x 1 <;> simp [correctedState, hx]

private theorem x_corrected_zero (ψ : Bool → ℂ) (q a : Bool) :
    (Gate.x (0 : Fin 3)).matrix.val.mulVec (correctedState ψ q a) =
      correctedState ψ (!q) a := by
  ext x
  rw [x_action]
  cases q <;> cases hx : x 0 <;> simp [correctedState, hx]

private theorem reset_one_outcomes (ψ : Bool → ℂ) (hψ : ψ ≠ 0) (q a : Bool) :
    (Program.reset (1 : Fin 3)).outcomes (correctedState ψ q a) =
      [correctedState ψ q false] := by
  cases a <;>
    simp [Program.reset, Program.reset0, Program.X, Program.outcomes, project_corrected,
      corrected_ne_zero ψ hψ, UnitaryProgram.matrix, Qubit.U3_X,
      show Matrix.unitaryAt (1 : Fin 3) (qubitUnitary Qubit.X) =
        (Gate.x 1).matrix from rfl, x_corrected_one]

private theorem reset_zero_outcomes (ψ : Bool → ℂ) (hψ : ψ ≠ 0) (q a : Bool) :
    (Program.reset (0 : Fin 3)).outcomes (correctedState ψ q a) =
      [correctedState ψ false a] := by
  cases q <;>
    simp [Program.reset, Program.reset0, Program.X, Program.outcomes, project_corrected_zero,
      corrected_ne_zero ψ hψ, UnitaryProgram.matrix, Qubit.U3_X,
      show Matrix.unitaryAt (0 : Fin 3) (qubitUnitary Qubit.X) =
        (Gate.x 0).matrix from rfl, x_corrected_zero]

/-- Every nonzero input has four reachable measurement histories. Their equal final
vectors remain four list entries, preserving the probability weight. -/
theorem outcomes_correct (ψ : Bool → ℂ) (hψ : ψ ≠ 0) :
    program.outcomes (input ψ) = List.replicate 4 (correctedState ψ false false) := by
  simp only [program, Program.outcomes, Circuit.toProgram_matrix, bell_correct,
    alice_correct, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.flatMap_append,
    Program.observe, project_alice, first_ne_zero ψ hψ, ↓reduceIte,
    project_first, branch_ne_zero ψ hψ, correction_branch,
    reset_one_outcomes ψ hψ, reset_zero_outcomes ψ hψ]
  rfl

/-- The source nondeterministic claim, with its scalar sharpened to exactly 1/2. -/
theorem nondeterministic_correct_nonzero (ψ : Bool → ℂ) (hψ : ψ ≠ 0) (φ : StateVector 3)
    (h : program.Evaluates (input ψ) φ) : φ = (1/2 : ℂ) • output ψ := by
  rw [Program.evaluates_iff_mem_outcomes, outcomes_correct ψ hψ] at h
  have he : φ = correctedState ψ false false := (List.mem_replicate.mp h).2
  rw [he]
  ext x
  simp [correctedState, output, div_eq_mul_inv, mul_comm, mul_ite]

/-- The zero vector has no reachable measured branch. -/
theorem zero_outcomes : program.outcomes (input (0 : Bool → ℂ)) = [] := by
  have hi : input (0 : Bool → ℂ) = 0 := by ext x; simp [input]
  simp [hi, program, Program.outcomes, Program.observe]

/-- Exact branch result without a normalization or nonzero premise. -/
theorem nondeterministic_correct (ψ : Bool → ℂ) (φ : StateVector 3)
    (h : program.Evaluates (input ψ) φ) : φ = (1/2 : ℂ) • output ψ := by
  by_cases hψ : ψ = 0
  · subst ψ
    rw [Program.evaluates_iff_mem_outcomes, zero_outcomes] at h
    exact False.elim (List.not_mem_nil h)
  · exact nondeterministic_correct_nonzero ψ hψ φ h

/-- Complete pure-state density correctness obtained from the actual reachable path list. -/
theorem density_pure_correct (ψ : Bool → ℂ) :
    program.denote (Program.pureDensity (input ψ)) = Program.pureDensity (output ψ) := by
  by_cases hψ : ψ = 0
  · subst ψ
    have hi : input (0 : Bool → ℂ) = 0 := by ext x; simp [input]
    have ho : output (0 : Bool → ℂ) = 0 := by ext x; simp [output]
    simp [hi, ho]
  · rw [Program.denote_pureDensity, outcomes_correct ψ hψ]
    ext x y
    simp only [List.replicate_succ, List.replicate_zero, Program.ensemble_cons,
      Program.ensemble_nil, Matrix.add_apply, Matrix.zero_apply]
    by_cases hx : x 0 = false ∧ x 1 = false <;>
      by_cases hy : y 0 = false ∧ y 1 = false <;>
      simp [Program.pureDensity, Matrix.vecMulVec, correctedState, output, hx, hy]
    norm_num [map_ofNat]
    ring

/-- Rectangular preparation of the two zero ancillas. -/
def inputEmbedding : Matrix (Register 3) Bool ℂ :=
  fun x b => if x 1 = false ∧ x 2 = false ∧ x 0 = b then 1 else 0

/-- Rectangular placement of the teleported input on Bob's coordinate. -/
def outputEmbedding : Matrix (Register 3) Bool ℂ :=
  fun x b => if x 0 = false ∧ x 1 = false ∧ x 2 = b then 1 else 0

private theorem inputEmbedding_mulVec (ψ : Bool → ℂ) : inputEmbedding.mulVec ψ = input ψ := by
  ext x
  cases h₀ : x 0 <;> cases h₁ : x 1 <;> cases h₂ : x 2 <;>
    simp [Matrix.mulVec, dotProduct, inputEmbedding, input, h₀, h₁, h₂]

private theorem outputEmbedding_mulVec (ψ : Bool → ℂ) : outputEmbedding.mulVec ψ = output ψ := by
  ext x
  cases h₀ : x 0 <;> cases h₁ : x 1 <;> cases h₂ : x 2 <;>
    simp [Matrix.mulVec, dotProduct, outputEmbedding, output, h₀, h₁, h₂]

private def qubitDensity (ψ : Bool → ℂ) : Matrix Bool Bool ℂ := Matrix.vecMulVec ψ (star ψ)

private theorem conj_qubitDensity (M : Matrix (Register 3) Bool ℂ) (ψ : Bool → ℂ) :
    MatrixMap.conj M (qubitDensity ψ) = Program.pureDensity (M.mulVec ψ) := by
  change M * Matrix.vecMulVec ψ (star ψ) * M.conjTranspose =
    Matrix.vecMulVec (M.mulVec ψ) (star (M.mulVec ψ))
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec]

private theorem linear_qubit_ext (F G : MatrixMap Bool (Register 3) ℂ)
    (h : ∀ ψ : Bool → ℂ, F (qubitDensity ψ) = G (qubitDensity ψ)) : F = G := by
  let e₀ : Bool → ℂ := fun b => if b then 0 else 1
  let e₁ : Bool → ℂ := fun b => if b then 1 else 0
  let p : Bool → ℂ := fun _ => 1
  let pI : Bool → ℂ := fun b => if b then Complex.I else 1
  apply LinearMap.ext
  intro ρ
  let a : ℂ := (ρ false true + ρ true false) / 2
  let b : ℂ := (ρ true false - ρ false true) * (-Complex.I / 2)
  have hd : ρ = (ρ false false - a - b) • qubitDensity e₀ +
      (ρ true true - a - b) • qubitDensity e₁ + a • qubitDensity p + b • qubitDensity pI := by
    ext i j
    cases i <;> cases j <;>
      simp [qubitDensity, Matrix.vecMulVec, e₀, e₁, p, pI, a, b, Complex.conj_I] <;>
      ring_nf <;> simp [Complex.I_sq] <;> ring
  rw [hd]
  simp only [map_add, map_smul, h]

/-- The full source measured-and-reset program transports every complex input matrix,
including mixed states and off-diagonal coherences, and clears both Alice wires. -/
theorem density_correct (ρ : Matrix Bool Bool ℂ) :
    program.denote (MatrixMap.conj inputEmbedding ρ) = MatrixMap.conj outputEmbedding ρ := by
  have he : program.denote.comp (MatrixMap.conj inputEmbedding) =
      MatrixMap.conj outputEmbedding := by
    apply linear_qubit_ext
    intro ψ
    simp only [LinearMap.comp_apply, conj_qubitDensity,
      inputEmbedding_mulVec, outputEmbedding_mulVec, density_pure_correct]
  exact congrArg (fun F => F ρ) he

/-- Alice's projected branch has fixed coordinates q,a, so its squared norm sums
only over Bob's remaining coordinate. -/
noncomputable def branchProbability (ψ : Bool → ℂ) (q a : Bool) : ℝ :=
  ∑ b : Bool, Complex.normSq (branchState ψ q a ![q,a,b])

private def registerThree : Register 3 ≃ Bool × Bool × Bool where
  toFun x := (x 0, x 1, x 2)
  invFun p := ![p.1,p.2.1,p.2.2]
  left_inv x := by funext q; fin_cases q <;> simp
  right_inv p := by rcases p with ⟨q,a,b⟩; rfl

/-- The branch probability is exactly its full-register squared norm; no amplitude
outside the two supported Bob states is omitted. -/
theorem branchProbability_eq_normSq (ψ : Bool → ℂ) (q a : Bool) :
    branchProbability ψ q a = ∑ x : Register 3, Complex.normSq (branchState ψ q a x) := by
  rw [← registerThree.symm.sum_comp]
  cases q <;> cases a <;>
    simp [Fintype.sum_prod_type, registerThree, branchProbability, branchState]

/-- All four classical measurement outcomes have the same unnormalized weight. -/
theorem branch_probability (ψ : Bool → ℂ) (q a : Bool) :
    branchProbability ψ q a = (Complex.normSq (ψ false) + Complex.normSq (ψ true)) / 4 := by
  cases q <;> cases a <;>
    simp [branchProbability, branchState, aliceState] <;> ring

/-- Each measurement outcome has probability 1/4 for a normalized input. -/
theorem normalized_branch_probability (ψ : Bool → ℂ)
    (hψ : Complex.normSq (ψ false) + Complex.normSq (ψ true) = 1) (q a : Bool) :
    branchProbability ψ q a = 1/4 := by rw [branch_probability, hψ]

/-- All coherent preparation and correction primitives are connected to emitted native gates. -/
theorem coherent_native_correct (ψ : Bool → ℂ) :
    coherent.toNative.matrix.val.mulVec (bellState ψ) = fun x => ψ (x 2) / 2 := by
  rw [Circuit.matrix_toNative, coherent_correct]

end SQIR.Examples.Teleport
