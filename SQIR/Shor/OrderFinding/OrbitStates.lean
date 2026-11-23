/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SQIR.Shor.Registers
public import ForMathlib.Analysis.Fourier.ZMod.Orthogonality
public import ForMathlib.Data.ZMod.Order

/-! # Periodic-orbit eigenstates for Shor order finding

An injective orbit embeds the normalized cyclic Fourier columns into actual
computational-basis coordinates. Only the action on that valid orbit is required
from an implementation; no behavior outside it is prescribed.
-/
@[expose] public section
noncomputable section
namespace SQIR.Shor.Orbit
open scoped BigOperators ComplexConjugate
set_option backward.isDefEq.respectTransparency false
attribute [local instance 2000] Matrix.instHMulOfFintypeOfMulOfAddCommMonoid
variable {r : Nat} [NeZero r] {A : Type*} [Fintype A] [DecidableEq A]

/-- Inclusion of an orbit into the full physical basis. -/
def inclusion (orbit : ZMod r → A) : Matrix A (ZMod r) ℂ :=
  fun x i => if x = orbit i then 1 else 0

/-- Normalized discrete Fourier columns, using Mathlib's standard cyclic character. -/
def fourier : Matrix (ZMod r) (ZMod r) ℂ := fun i j => ZMod.fourierCoefficient j i

/-- Actual amplitudes on the full physical basis, including zeros outside the orbit. -/
def state (orbit : ZMod r → A) (j : ZMod r) : A → ℂ :=
  fun x => (inclusion orbit * fourier : Matrix A (ZMod r) ℂ) x j

omit [Fintype A] in
/-- On an injective orbit, amplitudes are exactly the normalized cyclic Fourier coefficients. -/
theorem state_at_orbit (orbit : ZMod r → A) (hinj : Function.Injective orbit)
    (j i : ZMod r) : state orbit j (orbit i) = ZMod.fourierCoefficient j i := by
  simp [state, Matrix.mul_apply, inclusion, fourier, hinj.eq_iff]

omit [Fintype A] in
/-- The embedded eigenstates have no support outside the valid orbit. -/
theorem state_eq_zero_of_not_mem (orbit : ZMod r → A) (x : A)
    (hx : x ∉ Set.range orbit) (j : ZMod r) : state orbit j x = 0 := by
  have h (i : ZMod r) : x ≠ orbit i := fun he => hx ⟨i, he.symm⟩
  simp [state, Matrix.mul_apply, inclusion, h]

omit [NeZero r] in
theorem inclusion_gram (orbit : ZMod r → A) (hinj : Function.Injective orbit) :
    (inclusion orbit).conjTranspose * inclusion orbit = 1 := by
  ext i j
  simp [inclusion, Matrix.mul_apply, Matrix.conjTranspose_apply, hinj.eq_iff,
    Matrix.one_apply, eq_comm]

theorem fourier_gram : (fourier (r := r)).conjTranspose * fourier = 1 := by
  ext j k
  simpa only [fourier, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, starRingEnd_apply] using
    ZMod.fourierCoefficient_inner j k

/-- Orthonormality is proved on the complete actual register, not assumed on abstract labels. -/
theorem orthonormal (orbit : ZMod r → A) (hinj : Function.Injective orbit) (j k : ZMod r) :
    (∑ x : A, conj (state orbit j x) * state orbit k x) = if j = k then 1 else 0 := by
  have h : (inclusion orbit * fourier : Matrix A (ZMod r) ℂ).conjTranspose *
      (inclusion orbit * fourier : Matrix A (ZMod r) ℂ) = (1 : Matrix (ZMod r) (ZMod r) ℂ) := by
    rw [Matrix.conjTranspose_mul]
    calc
      _ = fourier.conjTranspose * ((inclusion orbit).conjTranspose * inclusion orbit) * fourier := by
        simp only [Matrix.mul_assoc]
      _ = 1 := by rw [inclusion_gram orbit hinj, Matrix.mul_one, fourier_gram]
  exact congrFun (congrFun h j) k

/-- Each orbit eigenvector has unit Born norm on the full computational basis. -/
theorem normalized (orbit : ZMod r → A) (hinj : Function.Injective orbit) (j : ZMod r) :
    (∑ x : A, Complex.normSq (state orbit j x)) = 1 := by
  have h := congrArg Complex.re (orthonormal orbit hinj j j)
  simpa [Complex.mul_re, Complex.normSq_apply] using h

omit [Fintype A] in
@[simp] theorem inclusion_mulVec_single (orbit : ZMod r → A) (i : ZMod r) :
    (inclusion orbit).mulVec (Pi.single i 1) = Pi.single (orbit i) 1 := by
  ext x
  simp [inclusion, Pi.single_apply]

omit [Fintype A] in
/-- The orbit-zero basis state is the uniform coherent superposition of all eigenvectors. -/
theorem initial_decomposition (orbit : ZMod r → A) :
    ZMod.fourierScale r • (∑ j : ZMod r, state orbit j) = Pi.single (orbit 0) 1 := by
  have hF : (fourier (r := r)).mulVec (fun _ => ZMod.fourierScale r) = Pi.single 0 1 := by
    ext i
    change (∑ j : ZMod r, ZMod.fourierCoefficient j i * ZMod.fourierScale r) = _
    rw [← Finset.sum_mul, mul_comm]
    simpa only [Pi.single_apply] using ZMod.fourierCoefficient_sum i
  have h := congrArg ((inclusion orbit).mulVec) hF
  rw [Matrix.mulVec_mulVec, inclusion_mulVec_single] at h
  ext x
  simpa [Matrix.mulVec, dotProduct, state, Finset.sum_apply, Pi.smul_apply,
    Finset.mul_sum, mul_comm] using congrFun h x

/-- Forward shift of the cycle labels. -/
def shift : Matrix (ZMod r) (ZMod r) ℂ := fun i k => if i = k+1 then 1 else 0

theorem shift_fourier : shift (r := r) * fourier =
    fourier * Matrix.diagonal (fun j : ZMod r => ZMod.stdAddChar j) := by
  ext i j
  have he (k : ZMod r) : i = k+1 ↔ k = i-1 := by
    constructor
    · intro h; exact eq_sub_iff_add_eq.mpr h.symm
    · intro h; exact (eq_sub_iff_add_eq.mp h).symm
  rw [Matrix.mul_diagonal]
  simp [Matrix.mul_apply, shift, he, fourier, ZMod.fourierCoefficient_sub_one, mul_comm]

/-- Any real implementation shifting the valid orbit has the proved Fourier eigenstates. -/
theorem eigenvector (orbit : ZMod r → A) (M : Matrix A A ℂ)
    (hM : ∀ i, M.mulVec (Pi.single (orbit i) 1) = Pi.single (orbit (i+1)) 1)
    (j : ZMod r) :
    M.mulVec (state orbit j) = ZMod.stdAddChar j • state orbit j := by
  have hMJ : M * inclusion orbit = inclusion orbit * shift := by
    ext x i
    have hh := congrFun (hM i) x
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, inclusion, shift, Pi.single_apply] using hh
  ext x
  change (M * (inclusion orbit * fourier : Matrix A (ZMod r) ℂ) : Matrix A (ZMod r) ℂ) x j = _
  rw [← Matrix.mul_assoc, hMJ, Matrix.mul_assoc, shift_fourier, ← Matrix.mul_assoc,
    Matrix.mul_diagonal]
  simp [state, mul_comm]

/-- The cyclic character is exactly the real-angle phase consumed by the QPE interface. -/
theorem eigenphase (j : ZMod r) :
    ZMod.stdAddChar j = Examples.QFT.turn ((j.val : ℝ) / r) := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
  unfold Examples.QFT.turn
  congr 1
  push_cast
  ring

/-- The concrete orbit used by Shor: bounded modular powers in the actual big-endian register. -/
def modularOrbit (n a N : Nat) (i : ZMod (orderOf (a : ZMod N))) : Register n :=
  Register.ofNatBE n (a^i.val % N)

/-- The orbit embedding loses no arithmetic information when the modulus fits the register. -/
theorem value_modularOrbit {n a N : Nat} [NeZero N] (hwidth : N ≤ 2^n)
    (i : ZMod (orderOf (a : ZMod N))) :
    Examples.QFT.value (modularOrbit n a N i) = a^i.val % N := by
  exact Register.value_ofNatBE_of_lt (lt_of_lt_of_le (Nat.mod_lt _ (NeZero.pos N)) hwidth)

/-- Coprimality supplies the actual nonzero cycle length; it is not an additional certificate. -/
theorem modularOrder_pos {a N : Nat} [NeZero N] (ha : a.Coprime N) :
    0 < orderOf (a : ZMod N) := ZMod.orderOf_natCast_pos ha

/-- Distinct labels in one exact period are distinct physical computational-basis states. -/
theorem modularOrbit_injective {n a N : Nat} [NeZero N] (ha : a.Coprime N)
    (hwidth : N ≤ 2^n) : Function.Injective (modularOrbit n a N) := by
  let : NeZero (orderOf (a : ZMod N)) := ⟨Nat.ne_of_gt (modularOrder_pos ha)⟩
  intro i j hij
  apply ZMod.val_injective
  have h := congrArg Examples.QFT.value hij
  rw [value_modularOrbit hwidth, value_modularOrbit hwidth] at h
  have hp := (ZMod.pow_mod_eq_pow_mod_iff ha).mp h
  simpa only [Nat.mod_eq_of_lt (ZMod.val_lt i), Nat.mod_eq_of_lt (ZMod.val_lt j)] using hp

@[simp] theorem modularOrbit_zero {n a N : Nat} (hN : 1 < N) :
    modularOrbit n a N 0 = Register.ofNatBE n 1 := by
  simp [modularOrbit, Nat.mod_eq_of_lt hN]

/-- The period-wrapped orbit successor is precisely natural modular multiplication. -/
theorem modularOrbit_succ {n a N : Nat} [NeZero N] (ha : a.Coprime N)
    (i : ZMod (orderOf (a : ZMod N))) :
    modularOrbit n a N (i+1) = Register.ofNatBE n ((a*(a^i.val % N)) % N) := by
  let : NeZero (orderOf (a : ZMod N)) := ⟨Nat.ne_of_gt (modularOrder_pos ha)⟩
  have hval : (i+1).val = (i.val+1) % orderOf (a : ZMod N) := by
    have hi : ((i.val+1 : Nat) : ZMod (orderOf (a : ZMod N))) = i+1 := by simp
    rw [← hi, ZMod.val_natCast]
  have hp : a^(i+1).val % N = a^(i.val+1) % N := by
    apply (ZMod.pow_mod_eq_pow_mod_iff ha).mpr
    rw [Nat.mod_eq_of_lt (ZMod.val_lt (i+1)), hval]
  unfold modularOrbit
  rw [hp]
  congr 1
  simp [pow_succ, Nat.mul_mod, mul_comm]

/-- Whole-target modular-multiplication specification without a separate workspace. Values
outside `y < N` are unspecified. The source clean-workspace contract is defined below. -/
def ImplementsModularMultiply {n : Nat} (U : UnitaryProgram n) (a N : Nat) : Prop :=
  ∀ y : Nat, y < N → U.matrix.val.mulVec (Pi.single (Register.ofNatBE n y) 1) =
    Pi.single (Register.ofNatBE n ((a*y) % N)) 1

/-- The compiler-facing modular-multiplication contract implies the orbit shift. -/
theorem implementsModularMultiply_shift {n a N : Nat} [NeZero N] (ha : a.Coprime N)
    (U : UnitaryProgram n) (hU : ImplementsModularMultiply U a N)
    (i : ZMod (orderOf (a : ZMod N))) :
    U.matrix.val.mulVec (Pi.single (modularOrbit n a N i) 1) =
      Pi.single (modularOrbit n a N (i+1)) 1 := by
  rw [modularOrbit_succ ha]
  exact hU _ (Nat.mod_lt _ (NeZero.pos N))

/-- Actual circuit eigenstates of modular multiplication, on the complete physical register. -/
theorem modular_eigenvector {n a N : Nat} [NeZero N]
    [NeZero (orderOf (a : ZMod N))] (ha : a.Coprime N)
    (U : UnitaryProgram n) (hU : ImplementsModularMultiply U a N)
    (j : ZMod (orderOf (a : ZMod N))) :
    U.matrix.val.mulVec (state (modularOrbit n a N) j) =
      Examples.QFT.turn ((j.val : ℝ) / orderOf (a : ZMod N)) • state (modularOrbit n a N) j := by
  rw [← eigenphase]
  exact eigenvector _ _ (implementsModularMultiply_shift ha U hU) j

/-- Lowering to native U3/CNOT instructions preserves the proved orbit eigenstates. -/
theorem native_modular_eigenvector {n a N : Nat} [NeZero N]
    [NeZero (orderOf (a : ZMod N))] (ha : a.Coprime N)
    (U : UnitaryProgram n) (hU : ImplementsModularMultiply U a N)
    (j : ZMod (orderOf (a : ZMod N))) :
    U.lower.matrix.val.mulVec (state (modularOrbit n a N) j) =
      Examples.QFT.turn ((j.val : ℝ) / orderOf (a : ZMod N)) • state (modularOrbit n a N) j := by
  rw [UnitaryProgram.lower_correct]
  exact modular_eigenvector ha U hU j

/-- Put the data register first and append a separate, explicitly zero workspace. -/
def cleanEmbedding (n w : Nat) (x : Register n) : Register (n+w) :=
  (Register.splitAdd n w).symm (x, fun _ => false)

@[simp] theorem split_cleanEmbedding (n w : Nat) (x : Register n) :
    Register.splitAdd n w (cleanEmbedding n w x) = (x, fun _ => false) :=
  (Register.splitAdd n w).apply_symm_apply _

/-- The clean data embedding is injective independently of the workspace width. -/
theorem cleanEmbedding_injective (n w : Nat) : Function.Injective (cleanEmbedding n w) := by
  intro x y h
  have hh := congrArg (fun z => (Register.splitAdd n w z).1) h
  simpa using hh

/-- Encode a natural only in the data register; the trailing workspace remains zero. -/
def cleanEncoding (n w y : Nat) : Register (n+w) :=
  cleanEmbedding n w (Register.ofNatBE n y)

@[simp] theorem split_cleanEncoding (n w y : Nat) :
    Register.splitAdd n w (cleanEncoding n w y) = (Register.ofNatBE n y, fun _ => false) :=
  split_cleanEmbedding n w _

/-- Big-endian concatenation gives the workspace its own low-order coordinates. -/
theorem value_splitAdd_symm {n w : Nat} (x : Register n) (s : Register w) :
    Examples.QFT.value ((Register.splitAdd n w).symm (x,s)) =
      Examples.QFT.value x * 2^w + Examples.QFT.value s := by
  rw [Examples.QFT.value_sum, Fin.sum_univ_add, Examples.QFT.value_sum,
    Examples.QFT.value_sum, Finset.sum_mul]
  congr 1
  · apply Finset.sum_congr rfl
    intro q _
    have hpow : n+w-1-q.val = (n-1-q.val)+w := by omega
    simp [Register.splitAdd, hpow, Nat.pow_add, ite_mul]
  · apply Finset.sum_congr rfl
    intro q _
    have hpow : n+w-1-(n+q.val) = w-1-q.val := by omega
    simp [Register.splitAdd, hpow]

/-- The full encoded integer is shifted by the workspace width, rather than equal to `y`. -/
theorem value_cleanEncoding (n w y : Nat) :
    Examples.QFT.value (cleanEncoding n w y) = (y % 2^n)*2^w := by
  rw [cleanEncoding, cleanEmbedding, value_splitAdd_symm, Register.value_ofNatBE,
    Examples.QFT.value_sum]
  simp

/-- The concrete modular-power orbit with the complete clean workspace retained. -/
def cleanModularOrbit (n w a N : Nat) :
    ZMod (orderOf (a : ZMod N)) → Register (n+w) :=
  cleanEmbedding n w ∘ modularOrbit n a N

@[simp] theorem cleanModularOrbit_eq (n w a N : Nat)
    (i : ZMod (orderOf (a : ZMod N))) :
    cleanModularOrbit n w a N i = cleanEncoding n w (a^i.val % N) := rfl

/-- The clean physical orbit remains injective on the exact period. -/
theorem cleanModularOrbit_injective {n w a N : Nat} [NeZero N] (ha : a.Coprime N)
    (hwidth : N ≤ 2^n) : Function.Injective (cleanModularOrbit n w a N) :=
  (cleanEmbedding_injective n w).comp (modularOrbit_injective ha hwidth)

@[simp] theorem cleanModularOrbit_zero {n w a N : Nat} (hN : 1 < N) :
    cleanModularOrbit n w a N 0 = cleanEncoding n w 1 := by
  change cleanEmbedding n w (modularOrbit n a N 0) = _
  rw [modularOrbit_zero hN]
  rfl

/-- Source-style contract on `data ⊗ |0 workspace⟩`; arbitrary other inputs are unconstrained. -/
def ImplementsCleanModularMultiply {n w : Nat} (U : UnitaryProgram (n+w))
    (a N : Nat) : Prop :=
  ∀ y : Nat, y < N → U.matrix.val.mulVec (Pi.single (cleanEncoding n w y) 1) =
    Pi.single (cleanEncoding n w ((a*y) % N)) 1

/-- The source clean-workspace contract supplies the orbit shift on the whole target register. -/
theorem implementsCleanModularMultiply_shift {n w a N : Nat} [NeZero N] (ha : a.Coprime N)
    (U : UnitaryProgram (n+w)) (hU : ImplementsCleanModularMultiply (n := n) (w := w) U a N)
    (i : ZMod (orderOf (a : ZMod N))) :
    U.matrix.val.mulVec (Pi.single (cleanModularOrbit n w a N i) 1) =
      Pi.single (cleanModularOrbit n w a N (i+1)) 1 := by
  change U.matrix.val.mulVec (Pi.single (cleanEmbedding n w (modularOrbit n a N i)) 1) =
    Pi.single (cleanEmbedding n w (modularOrbit n a N (i+1))) 1
  rw [modularOrbit_succ ha]
  exact hU _ (Nat.mod_lt _ (NeZero.pos N))

/-- Actual eigenvectors retain the source multiplier's clean workspace in every amplitude. -/
theorem clean_modular_eigenvector {n w a N : Nat} [NeZero N]
    [NeZero (orderOf (a : ZMod N))] (ha : a.Coprime N)
    (U : UnitaryProgram (n+w)) (hU : ImplementsCleanModularMultiply (n := n) (w := w) U a N)
    (j : ZMod (orderOf (a : ZMod N))) :
    U.matrix.val.mulVec (state (cleanModularOrbit n w a N) j) =
      Examples.QFT.turn ((j.val : ℝ) / orderOf (a : ZMod N)) •
        state (cleanModularOrbit n w a N) j := by
  rw [← eigenphase]
  exact eigenvector _ _ (implementsCleanModularMultiply_shift ha U hU) j

/-- Native lowering preserves these complete data-plus-workspace eigenvectors. -/
theorem native_clean_modular_eigenvector {n w a N : Nat} [NeZero N]
    [NeZero (orderOf (a : ZMod N))] (ha : a.Coprime N)
    (U : UnitaryProgram (n+w)) (hU : ImplementsCleanModularMultiply (n := n) (w := w) U a N)
    (j : ZMod (orderOf (a : ZMod N))) :
    U.lower.matrix.val.mulVec (state (cleanModularOrbit n w a N) j) =
      Examples.QFT.turn ((j.val : ℝ) / orderOf (a : ZMod N)) •
        state (cleanModularOrbit n w a N) j := by
  rw [UnitaryProgram.lower_correct]
  exact clean_modular_eigenvector ha U hU j

/-- A multiplier with independent idle spectator wires satisfies the clean-workspace contract. -/
theorem implementsCleanModularMultiply_par_skip {n : Nat} (w : Nat)
    (U : UnitaryProgram n) {a N : Nat} (hU : ImplementsModularMultiply U a N) :
    ImplementsCleanModularMultiply (n := n) (w := w) (U.par (.skip w)) a N := by
  intro y hy
  ext z
  obtain ⟨⟨x,s⟩,rfl⟩ := (Register.splitAdd n w).symm.surjective z
  have hu := congrFun (hU y hy) x
  simp only [Matrix.mulVec_single_one, Matrix.col_apply] at hu ⊢
  simp only [UnitaryProgram.matrix, Matrix.unitaryTransport_apply, Matrix.unitaryTensor_apply,
    Matrix.UnitaryGroup.one_val, Matrix.one_apply, cleanEncoding, cleanEmbedding,
    Equiv.apply_symm_apply]
  rw [hu]
  by_cases hs : s = (fun _ => false) <;> simp [Pi.single_apply, Prod.ext_iff, hs]

end SQIR.Shor.Orbit
