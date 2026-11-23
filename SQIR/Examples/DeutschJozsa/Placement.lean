/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.Examples.DeutschJozsa.Basic
public import Mathlib.Logic.Equiv.Fin.Rotate

/-! # Deutsch–Jozsa with the source's trailing oracle target

Actual register renaming connects the leading-target inductive version and the
trailing-target textbook version; output positions and the oracle promise are explicit.
-/

@[expose] public section
namespace SQIR.Examples.DeutschJozsa
set_option backward.isDefEq.respectTransparency false

/-- Basis action with the oracle result at the last coordinate, as in the textbook source. -/
def TrailingBooleanOracle {n : Nat} (U : UnitaryProgram (n+1))
    (f : Register n → Bool) : Prop :=
  ∀ a, U.matrix.val.mulVec (Pi.single a 1) =
    Pi.single (Fin.snoc (Fin.init a) (a (Fin.last n) ^^ f (Fin.init a))) 1

private theorem source_basis_iff {n : Nat} (U : UnitaryProgram (n+1)) (f : Register n → Bool) :
    BooleanOracle U f ↔ ∀ a b, U.matrix.val a b =
      if a = oracleInput f b then 1 else 0 := by
  constructor
  · intro h a b
    have hh := congrFun (h b) a
    simpa [Matrix.col_apply, Pi.single_apply] using hh
  · intro h b
    funext a
    simpa [Matrix.col_apply, Pi.single_apply] using h a b

private theorem trailing_basis_iff {n : Nat} (U : UnitaryProgram (n+1)) (f : Register n → Bool) :
    TrailingBooleanOracle U f ↔ ∀ a b, U.matrix.val a b =
      if a = Fin.snoc (Fin.init b) (b (Fin.last n) ^^ f (Fin.init b)) then 1 else 0 := by
  constructor
  · intro h a b
    have hh := congrFun (h b) a
    simpa [Matrix.col_apply, Pi.single_apply] using hh
  · intro h b
    funext a
    simpa [Matrix.col_apply, Pi.single_apply] using h a b

private theorem rotated_register {n : Nat} (a : Register (n+1)) :
    (Register.relabel (finRotate (n+1))).symm a = Fin.snoc (Fin.tail a) (a 0) := by
  change (fun q => a (finRotate (n+1) q)) = _
  rw [Fin.snoc_eq_cons_rotate]
  simp

/-- Renaming an actual oracle transfers the complete basis-vector contract. -/
theorem trailing_oracle_iff {n : Nat} (U : UnitaryProgram (n+1)) (f : Register n → Bool) :
    TrailingBooleanOracle U f ↔ BooleanOracle (.rename (finRotate (n+1)) U) f := by
  rw [trailing_basis_iff, source_basis_iff]
  have hr (b : Register (n+1)) :
      Fin.snoc (Fin.init ((Register.relabel (finRotate (n+1))).symm b))
        (((Register.relabel (finRotate (n+1))).symm b) (Fin.last n) ^^
          f (Fin.init ((Register.relabel (finRotate (n+1))).symm b))) =
        (Register.relabel (finRotate (n+1))).symm (oracleInput f b) := by
    simp only [rotated_register, Fin.init_snoc, Fin.snoc_last, oracleInput,
      Fin.tail_cons, Fin.cons_zero]
  constructor
  · intro h a b
    simp only [UnitaryProgram.matrix, Matrix.unitaryTransport_apply]
    rw [h, hr]
    simp only [Equiv.apply_eq_iff_eq]
  · intro h a b
    obtain ⟨a, rfl⟩ := (Register.relabel (finRotate (n+1))).symm.surjective a
    obtain ⟨b, rfl⟩ := (Register.relabel (finRotate (n+1))).symm.surjective b
    have hh := h a b
    simpa only [UnitaryProgram.matrix, Matrix.unitaryTransport_apply, hr,
      Equiv.apply_eq_iff_eq] using hh

/-- The textbook circuit, compiled by renaming actual instructions to the trailing placement. -/
noncomputable def trailingCircuit {n : Nat} (U : UnitaryProgram (n+1)) : UnitaryProgram (n+1) :=
  .rename (finRotate (n+1)).symm (circuit (.rename (finRotate (n+1)) U))

/-- Exact native amplitude at `|0...0,b⟩`, in the textbook coordinate order. -/
theorem trailing_native_correct {n : Nat} {U : UnitaryProgram (n+1)} {f : Register n → Bool}
    (hU : TrailingBooleanOracle U f) (b : Bool) :
    (trailingCircuit U).lower.matrix.val.mulVec (Pi.single (fun _ => false) 1)
      (Fin.snoc (fun _ => false) b) =
        if b then 1 - 2 * (countTrue f : ℂ) / 2 ^ n else 0 := by
  rw [UnitaryProgram.lower_correct]
  simp only [Matrix.mulVec_single_one, Matrix.col_apply, trailingCircuit,
    UnitaryProgram.matrix, Matrix.unitaryTransport_apply]
  have hr : (Register.relabel (finRotate (n+1))).symm (Fin.cons b (fun _ => false)) =
      Fin.snoc (fun _ => false) b := by rw [rotated_register]; rfl
  have hz : (Register.relabel (finRotate (n+1))) (fun _ => false) = (fun _ => false) := rfl
  have hy : (Register.relabel (finRotate (n+1))) (Fin.snoc (fun _ => false) b) =
      Fin.cons b (fun _ => false) := by rw [← hr]; simp
  change (circuit (UnitaryProgram.rename (finRotate (n+1)) U)).matrix.val
    ((Register.relabel (finRotate (n+1))) (Fin.snoc (fun _ => false) b))
    ((Register.relabel (finRotate (n+1))) (fun _ => false)) = _
  rw [hy, hz]
  simpa [Matrix.mulVec_single_one, Matrix.col_apply] using
    correct_amplitude ((trailing_oracle_iff U f).mp hU) b

/-- The textbook placement measures zero on the input register, summing over the target. -/
noncomputable def trailingZeroProbability {n : Nat} (U : UnitaryProgram (n+1)) : ℝ :=
  ∑ b : Bool, Complex.normSq ((trailingCircuit U).lower.matrix.val.mulVec
    (Pi.single (fun _ => false) 1) (Fin.snoc (fun _ => false) b))

/-- The textbook and inductive placements establish the same general probability formula. -/
theorem trailing_success_probability {n : Nat} {U : UnitaryProgram (n+1)}
    {f : Register n → Bool} (hU : TrailingBooleanOracle U f) :
    trailingZeroProbability U = (1 - 2 * (countTrue f : ℝ) / 2 ^ n) ^ 2 := by
  have he : trailingZeroProbability U = zeroProbability (.rename (finRotate (n+1)) U) := by
    unfold trailingZeroProbability zeroProbability
    apply Finset.sum_congr rfl
    intro b _
    rw [trailing_native_correct hU b, correct_amplitude ((trailing_oracle_iff U f).mp hU) b]
  rw [he]
  exact success_probability ((trailing_oracle_iff U f).mp hU)

theorem trailing_constant_correct {n : Nat} {U : UnitaryProgram (n+1)}
    {f : Register n → Bool} (hU : TrailingBooleanOracle U f) (hf : Constant f) :
    trailingZeroProbability U = 1 := by
  rw [trailing_success_probability hU]
  rw [← success_probability ((trailing_oracle_iff U f).mp hU)]
  exact constant_correct ((trailing_oracle_iff U f).mp hU) hf

theorem trailing_balanced_correct {n : Nat} {U : UnitaryProgram (n+1)}
    {f : Register n → Bool} (hU : TrailingBooleanOracle U f) (hf : Balanced f) :
    trailingZeroProbability U = 0 := by
  rw [trailing_success_probability hU]
  rw [← success_probability ((trailing_oracle_iff U f).mp hU)]
  exact balanced_correct ((trailing_oracle_iff U f).mp hU) hf

end SQIR.Examples.DeutschJozsa
