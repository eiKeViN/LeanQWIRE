/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.Examples.QPE.Reversal
public import SQIR.UnitaryOps.ProgramControlAt

/-! # Actual controlled powers and phase kickback for QPE -/

@[expose] public section
namespace SQIR.Examples.QPE
open scoped BigOperators
set_option backward.isDefEq.respectTransparency false

/-- A product vector with an arbitrary estimator state and target eigenvector. -/
def productState {k n : Nat} (φ : Register k → ℂ) (ψ : Register n → ℂ) :
    Register (k+n) → ℂ := fun z =>
  φ ((Register.splitAdd k n) z).1 * ψ ((Register.splitAdd k n) z).2

/-- Target padding makes every estimator coordinate syntactically fresh. -/
theorem padded_fresh {k n : Nat} (W : UnitaryProgram n) (q : Fin k) :
    (UnitaryProgram.par (.skip k) W).Fresh (q.castAdd n) := by
  change NativeCircuit.Fresh (q.castAdd n) _
  intro g hg
  change g ∈ List.map (NativeGate.map (Fin.natAddEmb k)) W.lower at hg
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hg
  have hne (t : Fin n) : q.castAdd n ≠ t.natAdd k := by
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
    omega
  cases a <;> simp [NativeGate.map, NativeGate.Fresh, NativeGate.support, hne]

/-- A real synthesized controlled gate at the selected existing estimator coordinate. -/
noncomputable def controlledTarget {k n : Nat} (W : UnitaryProgram n) (q : Fin k) :
    UnitaryProgram (k+n) :=
  (UnitaryProgram.par (.skip k) W).controlAt (q.castAdd n) (padded_fresh W q)

theorem controlledTarget_entry {k n : Nat} (W : UnitaryProgram n) (q : Fin k)
    (x a : Register k) (y b : Register n) :
    (controlledTarget W q).matrix.val ((Register.splitAdd k n).symm (x,y))
      ((Register.splitAdd k n).symm (a,b)) =
      if x=a then (if x q then W.matrix.val y b else if y=b then 1 else 0) else 0 := by
  rw [controlledTarget, UnitaryProgram.controlAt_matrix_apply]
  have hx : (Register.splitAdd k n).symm (x,y) (q.castAdd n) = x q := by
    exact congrFun (congrArg Prod.fst ((Register.splitAdd k n).apply_symm_apply (x,y))) q
  rw [hx, UnitaryProgram.par_apply]
  simp only [UnitaryProgram.matrix, Matrix.UnitaryGroup.one_val, Matrix.one_apply]
  by_cases hxa : x=a <;> by_cases hxy : y=b <;> cases x q <;>
    simp [hxa,hxy,Prod.ext_iff]

/-- One native controlled block applies the eigenvalue only to its enabled estimator rows. -/
theorem controlledTarget_action {k n : Nat} (W : UnitaryProgram n) (q : Fin k)
    (ψ : Register n → ℂ) (eig : ℂ) (hW : W.matrix.val.mulVec ψ = eig • ψ)
    (φ : Register k → ℂ) (x : Register k) (y : Register n) :
    (controlledTarget W q).matrix.val.mulVec (productState φ ψ)
      ((Register.splitAdd k n).symm (x,y)) =
      φ x * (if x q then eig else 1) * ψ y := by
  simp only [Matrix.mulVec, dotProduct]
  rw [← (Register.splitAdd k n).symm.sum_comp]
  simp only [Fintype.sum_prod_type]
  change (∑ a, ∑ b, (controlledTarget W q).matrix.val
    ((Register.splitAdd k n).symm (x,y)) ((Register.splitAdd k n).symm (a,b)) *
      productState φ ψ ((Register.splitAdd k n).symm (a,b))) = _
  simp_rw [controlledTarget_entry]
  simp only [productState, Equiv.apply_symm_apply]
  simp only [ite_mul, zero_mul]
  rw [Finset.sum_eq_single x]
  · cases hx : x q
    · simp
    · simp only [↓reduceIte]
      have he := congrFun hW y
      change (∑ b, W.matrix.val y b * (φ x * ψ b)) = _
      calc
        _ = φ x * (W.matrix.val.mulVec ψ y) := by
          simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]; apply Finset.sum_congr rfl
          intro b _; ring
        _ = _ := by rw [he]; simp [mul_assoc]
  · intro a _ hax
    simp [Ne.symm hax]
  · simp

/-- Execute the supplied powers in increasing estimator-coordinate order. -/
noncomputable def variablePowersList {k n : Nat} (W : Fin k → UnitaryProgram n) :
    List (Fin k) → UnitaryProgram (k+n)
  | [] => .skip (k+n)
  | q::qs => .seq (controlledTarget (W q) q) (variablePowersList W qs)

noncomputable def variablePowers {k n : Nat} (W : Fin k → UnitaryProgram n) :
    UnitaryProgram (k+n) := variablePowersList W (List.finRange k)

theorem variablePowersList_action {k n : Nat} (W : Fin k → UnitaryProgram n)
    (ψ : Register n → ℂ) (eig : Fin k → ℂ)
    (hW : ∀ q, (W q).matrix.val.mulVec ψ = eig q • ψ)
    (φ : Register k → ℂ) (qs : List (Fin k)) (x : Register k) (y : Register n) :
    (variablePowersList W qs).matrix.val.mulVec (productState φ ψ)
      ((Register.splitAdd k n).symm (x,y)) =
      φ x * (qs.map (fun q => if x q then eig q else 1)).prod * ψ y := by
  induction qs generalizing φ with
  | nil => simp [variablePowersList, UnitaryProgram.matrix, productState]
  | cons q qs ih =>
    simp only [variablePowersList, UnitaryProgram.matrix, Matrix.UnitaryGroup.mul_val,
      ← Matrix.mulVec_mulVec]
    have he : (controlledTarget (W q) q).matrix.val.mulVec (productState φ ψ) =
        productState (fun x => φ x * if x q then eig q else 1) ψ := by
      funext z
      obtain ⟨⟨a,b⟩,rfl⟩ := (Register.splitAdd k n).symm.surjective z
      simpa only [productState, Equiv.apply_symm_apply] using
        controlledTarget_action (W q) q ψ (eig q) (hW q) φ a b
    rw [he, ih]
    simp only [List.map_cons, List.prod_cons]
    ring

/-- Simultaneous eigenvectors acquire the product of the enabled supplied eigenvalues. -/
theorem variablePowers_action {k n : Nat} (W : Fin k → UnitaryProgram n)
    (ψ : Register n → ℂ) (eig : Fin k → ℂ)
    (hW : ∀ q, (W q).matrix.val.mulVec ψ = eig q • ψ)
    (φ : Register k → ℂ) (x : Register k) (y : Register n) :
    (variablePowers W).matrix.val.mulVec (productState φ ψ)
      ((Register.splitAdd k n).symm (x,y)) =
      φ x * (∏ q, if x q then eig q else 1) * ψ y := by
  rw [variablePowers, variablePowersList_action W ψ eig hW]
  rw [← List.ofFn_eq_map, List.prod_ofFn]

private theorem turn_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    QFT.turn (∑ q ∈ s, f q) = ∏ q ∈ s, QFT.turn (f q) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [ha, QFT.turn_add, ih]

/-- The descending source powers match the big-endian value of the estimator register. -/
theorem phase_product {k : Nat} (θ : ℝ) (x : Register k) :
    (∏ q : Fin k, if x q then QFT.turn (θ * 2^(k-1-q.val)) else 1) =
      QFT.turn (θ * QFT.value x) := by
  have hv : θ * (QFT.value x : ℝ) =
      ∑ q : Fin k, if x q then θ * 2^(k-1-q.val) else 0 := by
    rw [QFT.value_sum]
    push_cast
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q _
    split_ifs <;> simp
  rw [hv, turn_sum]
  apply Finset.prod_congr rfl
  intro q _
  cases x q <;> simp

/-- Phase kickback for arbitrary supplied implementations of the descending powers. -/
theorem variablePowers_phase_action {k n : Nat} (W : Fin k → UnitaryProgram n)
    (ψ : Register n → ℂ) (θ : ℝ)
    (hW : ∀ q, (W q).matrix.val.mulVec ψ = QFT.turn (θ * 2^(k-1-q.val)) • ψ)
    (φ : Register k → ℂ) (x : Register k) (y : Register n) :
    (variablePowers W).matrix.val.mulVec (productState φ ψ)
      ((Register.splitAdd k n).symm (x,y)) =
      φ x * QFT.turn (θ * QFT.value x) * ψ y := by
  rw [variablePowers_action W ψ _ hW, phase_product]

/-- Genuine repeated circuit execution raises a target eigenvalue to the same power. -/
theorem repeat_eigenvector {n : Nat} (W : UnitaryProgram n) (ψ : Register n → ℂ)
    (eig : ℂ) (hW : W.matrix.val.mulVec ψ = eig • ψ) (m : Nat) :
    (W.repeat m).matrix.val.mulVec ψ = eig^m • ψ := by
  induction m with
  | zero => simp [UnitaryProgram.repeat, UnitaryProgram.matrix]
  | succ m ih =>
    simp only [UnitaryProgram.repeat, UnitaryProgram.matrix, Matrix.UnitaryGroup.mul_val,
      ← Matrix.mulVec_mulVec, hW, Matrix.mulVec_smul, ih]
    simp [smul_smul, pow_succ, mul_comm]

/-- Literal powers of a single supplied circuit, descending with estimator bit significance. -/
def powers {n : Nat} (k : Nat) (W : UnitaryProgram n) : Fin k → UnitaryProgram n :=
  fun q => W.repeat (2^(k-1-q.val))

private theorem turn_mul_nat (θ : ℝ) (m : Nat) :
    QFT.turn (θ * m) = QFT.turn θ ^ m := by
  induction m with
  | zero => simp
  | succ m ih => simp [Nat.cast_add, mul_add, QFT.turn_add, ih, pow_succ]

/-- The source's actual repeated U circuits satisfy the required eigenphase promise. -/
theorem powers_eigenvector {n : Nat} (k : Nat) (W : UnitaryProgram n)
    (ψ : Register n → ℂ) (θ : ℝ)
    (hW : W.matrix.val.mulVec ψ = QFT.turn θ • ψ) (q : Fin k) :
    (powers k W q).matrix.val.mulVec ψ = QFT.turn (θ * 2^(k-1-q.val)) • ψ := by
  rw [powers, repeat_eigenvector W ψ (QFT.turn θ) hW]
  rw [← turn_mul_nat]
  norm_cast

/-- Source variable-power implementations may replace powers when their full operators agree. -/
theorem controlledTarget_congr {k n : Nat} {W V : UnitaryProgram n}
    (h : W.matrix = V.matrix) (q : Fin k) :
    (controlledTarget W q).matrix = (controlledTarget V q).matrix := by
  apply Subtype.ext
  ext a b
  obtain ⟨⟨x,y⟩,rfl⟩ := (Register.splitAdd k n).symm.surjective a
  obtain ⟨⟨t,z⟩,rfl⟩ := (Register.splitAdd k n).symm.surjective b
  rw [controlledTarget_entry, controlledTarget_entry, h]

theorem variablePowersList_congr {k n : Nat} {W V : Fin k → UnitaryProgram n}
    (h : ∀ q, (W q).matrix = (V q).matrix) (qs : List (Fin k)) :
    (variablePowersList W qs).matrix = (variablePowersList V qs).matrix := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    simp only [variablePowersList, UnitaryProgram.matrix, ih, controlledTarget_congr (h q)]

/-- Exact operator equivalence between supplied implementations and literal controlled powers. -/
theorem variablePowers_eq_powers {k n : Nat} (W : UnitaryProgram n)
    (V : Fin k → UnitaryProgram n)
    (h : ∀ q, (V q).matrix = W.matrix ^ (2^(k-1-q.val))) :
    (variablePowers V).matrix = (variablePowers (powers k W)).matrix := by
  apply variablePowersList_congr
  intro q
  rw [powers, UnitaryProgram.matrix_repeat, h q]

/-- Source QPE_var equivalence needs only agreement on the chosen target eigenvector. -/
theorem variablePowers_eigen_equivalent {k n : Nat} (W V : Fin k → UnitaryProgram n)
    (ψ : Register n → ℂ) (eig : Fin k → ℂ)
    (hW : ∀ q, (W q).matrix.val.mulVec ψ = eig q • ψ)
    (hV : ∀ q, (V q).matrix.val.mulVec ψ = eig q • ψ)
    (φ : Register k → ℂ) :
    (variablePowers W).matrix.val.mulVec (productState φ ψ) =
      (variablePowers V).matrix.val.mulVec (productState φ ψ) := by
  funext z
  obtain ⟨⟨x,y⟩,rfl⟩ := (Register.splitAdd k n).symm.surjective z
  rw [variablePowers_action W ψ eig hW, variablePowers_action V ψ eig hV]

/-- Native lowering preserves the complete variable-power kickback statement. -/
theorem variablePowers_native_action {k n : Nat} (W : Fin k → UnitaryProgram n)
    (ψ : Register n → ℂ) (θ : ℝ)
    (hW : ∀ q, (W q).matrix.val.mulVec ψ = QFT.turn (θ * 2^(k-1-q.val)) • ψ)
    (φ : Register k → ℂ) (x : Register k) (y : Register n) :
    (variablePowers W).lower.matrix.val.mulVec (productState φ ψ)
      ((Register.splitAdd k n).symm (x,y)) =
      φ x * QFT.turn (θ * QFT.value x) * ψ y := by
  rw [UnitaryProgram.lower_correct]
  exact variablePowers_phase_action W ψ θ hW φ x y

end SQIR.Examples.QPE
