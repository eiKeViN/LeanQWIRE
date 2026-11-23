/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.Syntax.ProgramGates
public import SQIR.UnitaryOps.NativeControlAt
public import ForPhyslib.QuantumInfo.States.Pure.Rotations

/-! # Source optimized controlled-gate decompositions

Each family below emits the actual native U3/CNOT instruction sequence in the pinned source,
rather than using the generic control compiler as an opaque replacement. Operands are bounded
and all required control/target separations are carried explicitly.
-/

@[expose] public section
namespace SQIR.Decompositions
set_option backward.isDefEq.respectTransparency false

/-- Source's three-native-gate controlled Hadamard. -/
noncomputable def CH {n : Nat} (a b : Fin n) (hab : a ≠ b) : NativeCircuit n :=
  [.single b (Real.pi / 4) 0 0, .cnot a b hab, .single b (-(Real.pi / 4)) 0 0]

/-- Source's five-native-gate controlled phase shift. -/
noncomputable def CU1 {n : Nat} (r : ℝ) (a b : Fin n) (hab : a ≠ b) : NativeCircuit n :=
  [.single a 0 0 (r / 2), .single b 0 0 (r / 2), .cnot a b hab,
    .single b 0 0 (-(r / 2)), .cnot a b hab]

noncomputable def CU2 {n : Nat} (r₁ r₂ : ℝ) (a b : Fin n) (hab : a ≠ b) : NativeCircuit n :=
  [.single a 0 0 ((r₂ + r₁) / 2), .single b 0 0 ((r₂ - r₁) / 2), .cnot a b hab,
    .single b (-(Real.pi / 4)) 0 (-(r₁ + r₂) / 2), .cnot a b hab,
    .single b (Real.pi / 4) r₁ 0]

noncomputable def CU3 {n : Nat} (r₁ r₂ r₃ : ℝ) (a b : Fin n) (hab : a ≠ b) : NativeCircuit n :=
  [.single a 0 0 ((r₃ + r₂) / 2), .single b 0 0 ((r₃ - r₂) / 2), .cnot a b hab,
    .single b (-(r₁ / 2)) 0 (-(r₂ + r₃) / 2), .cnot a b hab,
    .single b (r₁ / 2) r₂ 0]

noncomputable def CCU1 {n : Nat} (r : ℝ) (a b c : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : NativeCircuit n :=
  CU1 (r / 2) a b hab ++ [.cnot b c hbc] ++ CU1 (-r / 2) a c hac ++
    [.cnot b c hbc] ++ CU1 (r / 2) a c hac

noncomputable def CSWAP {n : Nat} (a b c : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : NativeCircuit n :=
  [.cnot c b hbc.symm] ++ (nativeToffoli a b c hab hac hbc).toNative ++ [.cnot c b hbc.symm]

/-- Source CCZ is precisely the thirteen gates between Toffoli's two target Hadamards. -/
noncomputable def CCZ {n : Nat} (a b c : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : NativeCircuit n :=
  (toffoliMiddle a b c hab hac hbc).toNative

@[simp] theorem CH_length {n} (a b : Fin n) (hab : a ≠ b) : (CH a b hab).length = 3 := rfl
@[simp] theorem CU1_length {n} (r : ℝ) (a b : Fin n) (hab : a ≠ b) : (CU1 r a b hab).length = 5 := rfl
@[simp] theorem CU2_length {n} (r s : ℝ) (a b : Fin n) (hab : a ≠ b) : (CU2 r s a b hab).length = 6 := rfl
@[simp] theorem CU3_length {n} (r s t : ℝ) (a b : Fin n) (hab : a ≠ b) : (CU3 r s t a b hab).length = 6 := rfl
@[simp] theorem CCU1_length {n} (r : ℝ) (a b c : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : (CCU1 r a b c hab hac hbc).length = 17 := by
  simp [CCU1]
@[simp] theorem CSWAP_length {n} (a b c : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : (CSWAP a b c hab hac hbc).length = 17 := by
  simp [CSWAP]
@[simp] theorem CCZ_length {n} (a b c : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : (CCZ a b c hab hac hbc).length = 13 := by
  simp [CCZ, toffoliMiddle]

@[simp] theorem native_single_fresh {n} (q t : Fin n) (θ φ lam : ℝ) :
    (NativeGate.single t θ φ lam).Fresh q ↔ q ≠ t := by
  simp [NativeGate.Fresh, NativeGate.support]

@[simp] theorem CH_fresh {n} (q a b : Fin n) (hab : a ≠ b) :
    (CH a b hab).Fresh q ↔ q ≠ a ∧ q ≠ b := by
  simp only [CH, NativeCircuit.fresh_cons, NativeCircuit.fresh_nil,
    native_single_fresh, NativeGate.fresh_cnot]
  tauto

@[simp] theorem CU1_fresh {n} (r : ℝ) (q a b : Fin n) (hab : a ≠ b) :
    (CU1 r a b hab).Fresh q ↔ q ≠ a ∧ q ≠ b := by
  simp only [CU1, NativeCircuit.fresh_cons, NativeCircuit.fresh_nil,
    native_single_fresh, NativeGate.fresh_cnot]
  tauto

@[simp] theorem CU2_fresh {n} (r s : ℝ) (q a b : Fin n) (hab : a ≠ b) :
    (CU2 r s a b hab).Fresh q ↔ q ≠ a ∧ q ≠ b := by
  simp only [CU2, NativeCircuit.fresh_cons, NativeCircuit.fresh_nil,
    native_single_fresh, NativeGate.fresh_cnot]
  tauto

@[simp] theorem CU3_fresh {n} (r s t : ℝ) (q a b : Fin n) (hab : a ≠ b) :
    (CU3 r s t a b hab).Fresh q ↔ q ≠ a ∧ q ≠ b := by
  simp only [CU3, NativeCircuit.fresh_cons, NativeCircuit.fresh_nil,
    native_single_fresh, NativeGate.fresh_cnot]
  tauto

@[simp] theorem CCU1_fresh {n} (r : ℝ) (q a b c : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (CCU1 r a b c hab hac hbc).Fresh q ↔ q ≠ a ∧ q ≠ b ∧ q ≠ c := by
  simp only [CCU1, NativeCircuit.fresh_append, NativeCircuit.fresh_cons,
    NativeCircuit.fresh_nil, CU1_fresh, NativeGate.fresh_cnot]
  tauto

@[simp] theorem CSWAP_fresh {n} (q a b c : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (CSWAP a b c hab hac hbc).Fresh q ↔ q ≠ a ∧ q ≠ b ∧ q ≠ c := by
  simp only [CSWAP, nativeToffoli, toffoliMiddle, Circuit.toNative,
    List.map_append, List.map_cons, List.map_nil, nativeGateOfGate,
    NativeCircuit.fresh_append, NativeCircuit.fresh_cons, NativeCircuit.fresh_nil,
    native_single_fresh, NativeGate.fresh_cnot]
  tauto

@[simp] theorem CCZ_fresh {n} (q a b c : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (CCZ a b c hab hac hbc).Fresh q ↔ q ≠ a ∧ q ≠ b ∧ q ≠ c := by
  simp only [CCZ, toffoliMiddle, Circuit.toNative, List.map_cons, List.map_nil,
    nativeGateOfGate, NativeCircuit.fresh_cons, NativeCircuit.fresh_nil,
    native_single_fresh, NativeGate.fresh_cnot]
  tauto

/-- CU3 retains the exact generic native CU semantics. -/
theorem CU3_matrix {n} (r₁ r₂ r₃ : ℝ) (a b : Fin n) (hab : a ≠ b) :
    (CU3 r₁ r₂ r₃ a b hab).matrix =
      Register.unitaryPair a b hab (Qubit.booleanControllize (qubitUnitary (Qubit.U3 r₁ r₂ r₃))) := by
  simpa only [CU3, nativeCU, neg_div] using nativeCU_matrix a b hab r₁ r₂ r₃

/-- CU2 is the source θ=π/2 specialization, with its literal π/4 native angles. -/
theorem CU2_matrix {n} (r₁ r₂ : ℝ) (a b : Fin n) (hab : a ≠ b) :
    (CU2 r₁ r₂ a b hab).matrix =
      Register.unitaryPair a b hab
        (Qubit.booleanControllize (qubitUnitary (Qubit.U3 (Real.pi / 2) r₁ r₂))) := by
  have h := nativeCU_matrix a b hab (Real.pi / 2) r₁ r₂
  simpa only [CU2, nativeCU, show Real.pi / 2 / 2 = Real.pi / 4 by ring,
    neg_div] using h

/-- The optimized five-gate phase construction drops the generic CU's final identity gate. -/
theorem CU1_matrix {n} (r : ℝ) (a b : Fin n) (hab : a ≠ b) :
    (CU1 r a b hab).matrix =
      Register.unitaryPair a b hab (Qubit.booleanControllize (qubitUnitary (Qubit.phase r))) := by
  have h := nativeCU_matrix a b hab 0 0 r
  simpa [CU1, nativeCU, NativeCircuit.matrix, NativeGate.matrix, Qubit.U3_phase,
    Qubit.U3, Qubit.rotationY_zero, neg_div] using h

/-- The same whole-register coherent row contract used by the source controlled phase. -/
theorem CU1_matrix_apply {n} (r : ℝ) (a b : Fin n) (hab : a ≠ b) (x y : Register n) :
    (CU1 r a b hab).matrix.val x y =
      if x a then (Matrix.unitaryAt b (qubitUnitary (Qubit.phase r))).val x y
      else (1 : Matrix (Register n) (Register n) ℂ) x y := by
  rw [CU1_matrix]
  exact Register.unitaryPair_controlled_apply a b hab _ x y

private theorem target_conjugates_control (U V : Matrix.unitaryGroup Bool ℂ) :
    Matrix.unitaryTensor 1 U⁻¹ * Qubit.booleanControllize V * Matrix.unitaryTensor 1 U =
      Qubit.booleanControllize (U⁻¹ * V * U) := by
  have ht (W : Matrix.unitaryGroup Bool ℂ) :
      (Matrix.unitaryTensor (1 : Matrix.unitaryGroup Bool ℂ) W).val =
        Matrix.boolBlocks W.val W.val := by
    ext ⟨a, i⟩ ⟨b, j⟩
    cases a <;> cases b <;> simp [Matrix.boolBlocks]
  have hc (W : Matrix.unitaryGroup Bool ℂ) :
      (Qubit.booleanControllize W).val = Matrix.boolBlocks 1 W.val := by
    ext ⟨a, i⟩ ⟨b, j⟩
    cases a <;> cases b <;> simp [Matrix.boolBlocks]
  apply Subtype.ext
  simp only [Matrix.UnitaryGroup.mul_val, ht, hc, Matrix.boolBlocks_mul, Matrix.mul_one]
  have hi := congrArg Subtype.val (inv_mul_cancel U)
  simp only [Matrix.UnitaryGroup.mul_val, Matrix.UnitaryGroup.one_val] at hi
  rw [hi]

private theorem rotation_conjugates_X_H :
    Qubit.rotationY (-(Real.pi / 4)) * Qubit.X * Qubit.rotationY (Real.pi / 4) = Qubit.H := by
  have hc : Qubit.X * Qubit.rotationY (Real.pi / 4) =
      Qubit.rotationY (-(Real.pi / 4)) * Qubit.X := by
    calc
      _ = (Qubit.X * Qubit.rotationY (Real.pi / 4) * Qubit.X) * Qubit.X := by
        simp [mul_assoc]
      _ = _ := by rw [Qubit.X_rotationY_X]
  calc
    _ = (Qubit.rotationY (-(Real.pi / 4)) * Qubit.rotationY (-(Real.pi / 4))) * Qubit.X := by
      rw [mul_assoc, hc, ← mul_assoc]
    _ = Qubit.rotationY (-(Real.pi / 2)) * Qubit.X := by
      rw [← Qubit.rotationY_add]
      congr 2
      ring
    _ = Qubit.rotationY (-(Real.pi / 2)) * (Qubit.rotationY Real.pi * Qubit.phase Real.pi) := by
      rw [← Qubit.U3_X]
      simp [Qubit.U3]
    _ = Qubit.rotationY (Real.pi / 2) * Qubit.phase Real.pi := by
      rw [← mul_assoc, ← Qubit.rotationY_add]
      congr 2
      ring
    _ = Qubit.H := by
      simpa [Qubit.U3] using Qubit.U3_H

/-- The optimized three-gate source CH is exact coherent control of H. -/
theorem CH_matrix {n} (a b : Fin n) (hab : a ≠ b) :
    (CH a b hab).matrix =
      Register.unitaryPair a b hab (Qubit.booleanControllize (qubitUnitary Qubit.H)) := by
  let U := qubitUnitary (Qubit.rotationY (Real.pi / 4))
  have hu : qubitUnitary (Qubit.rotationY (-(Real.pi / 4))) = U⁻¹ := by
    simp [U, Qubit.rotationY_neg, qubitUnitary_inv]
  have hinner : U⁻¹ * qubitUnitary Qubit.X * U = qubitUnitary Qubit.H := by
    rw [← hu, ← qubitUnitary_mul, ← qubitUnitary_mul, rotation_conjugates_X_H]
  simp only [CH, NativeCircuit.matrix_cons, NativeCircuit.matrix_nil, one_mul,
    NativeGate.matrix, Qubit.U3_Ry, hu]
  rw [← Register.unitaryPair_target a b hab U⁻¹,
    ← Register.unitaryPair_cnot a b hab,
    ← Register.unitaryPair_target a b hab U,
    ← Register.unitaryPair_mul, ← Register.unitaryPair_mul,
    target_conjugates_control, hinner]

noncomputable def phaseFactor (r : ℝ) : ℂ := Complex.exp ((r : ℂ) * Complex.I)

@[simp] theorem phaseFactor_zero : phaseFactor 0 = 1 := by simp [phaseFactor]

theorem phaseFactor_add (r s : ℝ) : phaseFactor r * phaseFactor s = phaseFactor (r + s) := by
  simp [phaseFactor, Complex.ofReal_add, add_mul, Complex.exp_add]

private theorem phaseAt_diagonal {n} (r : ℝ) (q : Fin n) :
    (Matrix.unitaryAt q (qubitUnitary (Qubit.phase r))).val =
      Matrix.diagonal (fun x : Register n => if x q then phaseFactor r else 1) := by
  have hl : (qubitUnitary (Qubit.phase r)).val =
      Matrix.diagonal (fun b : Bool => if b then phaseFactor r else 1) := by
    ext a b
    cases a <;> cases b <;> simp [qubitUnitary, Qubit.phase, phaseFactor, finTwoEquiv]
  exact Matrix.unitaryAt_diagonal q _ _ hl

/-- A controlled phase is diagonal on the complete, possibly correlated register basis. -/
theorem CU1_diagonal {n} (r : ℝ) (a b : Fin n) (hab : a ≠ b) :
    (CU1 r a b hab).matrix.val =
      Matrix.diagonal (fun x : Register n => if x a && x b then phaseFactor r else 1) := by
  ext x y
  rw [CU1_matrix_apply]
  rw [phaseAt_diagonal]
  cases ha : x a <;> cases hb : x b <;> simp [ha, hb, Matrix.diagonal_apply, Matrix.one_apply]

/-- Row action on an arbitrary matrix exposes the full controlled phase without state assumptions. -/
theorem CU1_mul_apply {n} (r : ℝ) (a b : Fin n) (hab : a ≠ b)
    (M : Matrix (Register n) (Register n) ℂ) (x y : Register n) :
    ((CU1 r a b hab).matrix.val * M) x y =
      (if x a && x b then phaseFactor r else 1) * M x y := by
  rw [CU1_diagonal, Matrix.diagonal_mul]

private theorem native_cnot_mul_apply {n} (a b : Fin n) (hab : a ≠ b)
    (M : Matrix (Register n) (Register n) ℂ) (x y : Register n) :
    ((NativeGate.cnot a b hab).matrix.val * M) x y =
      M (Function.update x b (x b ^^ x a)) y := by
  rw [NativeGate.matrix, Matrix.unitaryPerm_mul_apply]
  rfl

/-- Source CCU1's phase polynomial is r times the conjunction of its three selected bits. -/
theorem CCU1_mul_apply {n} (r : ℝ) (a b c : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (M : Matrix (Register n) (Register n) ℂ) (x y : Register n) :
    ((CCU1 r a b c hab hac hbc).matrix.val * M) x y =
      (if x a && x b && x c then phaseFactor r else 1) * M x y := by
  simp only [CCU1, NativeCircuit.matrix_append, NativeCircuit.matrix_cons, NativeCircuit.matrix_nil,
    Matrix.UnitaryGroup.mul_val, Matrix.UnitaryGroup.one_val, Matrix.one_mul,
    Matrix.mul_assoc, CU1_mul_apply, native_cnot_mul_apply]
  cases ha : x a <;> cases hb : x b <;> cases hc : x c
  all_goals have huC := Function.update_eq_self c x
  all_goals simp only [hc] at huC
  all_goals simp [ha, hb, huC, hac, hbc,
    Function.update_idem, ← mul_assoc, phaseFactor_add]
  all_goals ring_nf
  all_goals simp

/-- Exact native CCU1 operator, retaining every scalar phase. -/
theorem CCU1_diagonal {n} (r : ℝ) (a b c : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (CCU1 r a b c hab hac hbc).matrix.val =
      Matrix.diagonal (fun x : Register n => if x a && x b && x c then phaseFactor r else 1) := by
  ext x y
  have h := CCU1_mul_apply r a b c hab hac hbc (1 : Matrix (Register n) _ ℂ) x y
  simpa [Matrix.diagonal_apply, Matrix.one_apply] using h

/-- The source CSWAP fixes its control and swaps the other two coordinates exactly when true. -/
def controlledSwapPerm {n} (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c)
    (_hbc : b ≠ c) : Equiv.Perm (Register n) :=
  let e := Register.relabel (Equiv.swap b c)
  let f : Register n → Register n := fun x => if x a then e x else x
  have he (x : Register n) : e x a = x a := by
    simp [e, Register.relabel, Equiv.swap_apply_of_ne_of_ne hab hac]
  have hf : ∀ x, f (f x) = x := by
    intro x
    by_cases ha : x a = true
    · simp only [f, ha, ↓reduceIte, he]
      funext q
      simp [e, Register.relabel]
    · simp [f, ha]
  { toFun := f, invFun := f, left_inv := hf, right_inv := hf }

/-- CSWAP's native CNOT–Toffoli–CNOT network is the exact controlled basis swap. -/
theorem CSWAP_matrix {n} (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (CSWAP a b c hab hac hbc).matrix = Matrix.unitaryPerm (controlledSwapPerm a b c hab hac hbc) := by
  have he : Register.cnot c b hbc.symm * Register.toffoli a b c hab hac hbc *
      Register.cnot c b hbc.symm = controlledSwapPerm a b c hab hac hbc := by
    apply Equiv.ext
    intro x
    funext q
    by_cases hqb : q = b
    · subst q
      cases ha : x a <;> cases hb : x b <;> cases hc : x c <;>
        simp [Register.cnot, Register.toffoli, controlledSwapPerm, Register.relabel,
          hab, hbc, hbc.symm, ha, hb, hc]
    · by_cases hqc : q = c
      · subst q
        cases ha : x a <;> cases hb : x b <;> cases hc : x c <;>
          simp [Register.cnot, Register.toffoli, controlledSwapPerm, Register.relabel,
            hab, hbc, hbc.symm, ha, hb, hc]
      · cases ha : x a <;>
          simp [Register.cnot, Register.toffoli, controlledSwapPerm, Register.relabel,
            hqb, hqc, ha, Equiv.swap_apply_of_ne_of_ne hqb hqc,
            Function.update_apply]
  simp only [CSWAP, NativeCircuit.matrix_append, NativeCircuit.matrix_cons, NativeCircuit.matrix_nil,
    one_mul, Circuit.matrix_toNative, nativeToffoli_matrix, NativeGate.matrix,
    ← Matrix.unitaryPerm_mul]
  rw [← mul_assoc, he]

/-- Explicit computational-basis action, independent of the matrix implementation. -/
theorem controlledSwapPerm_apply {n} (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (x : Register n) :
    controlledSwapPerm a b c hab hac hbc x =
      if x a then Register.relabel (Equiv.swap b c) x else x := rfl

/-- Source thirteen-gate CCZ has the full controlled-controlled phase matrix. -/
theorem CCZ_diagonal {n} (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (CCZ a b c hab hac hbc).matrix.val =
      Matrix.diagonal (fun x : Register n => if x a && x b && x c then (-1 : ℂ) else 1) := by
  ext x y
  have h := toffoliMiddle_mul_apply a b c hab hac hbc (1 : Matrix (Register n) _ ℂ) x y
  simpa [CCZ, Circuit.matrix_toNative, Matrix.diagonal_apply, Matrix.one_apply] using h

/-- The optimized CCZ source list equals H followed by native Toffoli followed by H. -/
theorem CCZ_is_H_CCX_H {n} (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (CCZ a b c hab hac hbc).matrix =
      NativeCircuit.matrix ([nativeGateOfGate (.h c)] ++
        (nativeToffoli a b c hab hac hbc).toNative ++ [nativeGateOfGate (.h c)]) := by
  let H := (Gate.h c).matrix
  let M := (toffoliMiddle a b c hab hac hbc).matrix
  have hh : H * H = 1 := Gate.matrix_mul_self (.h c) rfl
  have hcancel : H * (H * M * H) * H = M := by
    calc
      _ = (H * H) * M * (H * H) := by simp only [mul_assoc]
      _ = M := by rw [hh]; simp
  simp only [CCZ, Circuit.matrix_toNative, NativeCircuit.matrix_append,
    NativeCircuit.matrix_cons, NativeCircuit.matrix_nil, one_mul,
    nativeGateOfGate_matrix, nativeToffoli, Circuit.matrix_append,
    Circuit.matrix_cons, Circuit.matrix_nil]
  simpa only [H, M, one_mul, mul_assoc] using hcancel.symm

end SQIR.Decompositions
