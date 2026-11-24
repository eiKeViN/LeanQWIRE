/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VQO.OQASM.Compiler
public import VQO.OQASM.Semantics

/-! # Exact bridges from independent symbolic states

The vector on the right is the product interpretation of the source evaluator;
it is not defined using the compiled physical circuit.
-/

@[expose] public section
namespace VQO.OQASM
set_option backward.isDefEq.respectTransparency false
open SQIR
open SQIR.Shor

variable {k r : Nat} {sizes : Fin r → Nat}

/-- Renaming logical coordinates together with the symbolic state leaves every
physical amplitude unchanged, including all local scalar phases. -/
theorem State.denote_reindex (L : Layout sizes) (π : Equiv.Perm (Pos sizes))
    (s : State k sizes) : State.denote (L.reindex π) (State.permute π s) = State.denote L s := by
  funext x
  exact Fintype.prod_equiv π _ _ (fun p => rfl)

/-- Split the selected source amplitude off the finite product. -/
theorem State.denote_split (L : Layout sizes) (s : State k sizes)
    (p : Pos sizes) (x : Register (width sizes)) :
    State.denote L s x = (s p).amplitude (x (L p)) *
      ∏ t ∈ Finset.univ.erase p, (s t).amplitude (x (L t)) := by
  exact (Finset.mul_prod_erase _ _ (Finset.mem_univ p)).symm

/-- Updating one logical factor changes only that factor in the tensor product. -/
theorem State.denote_update (L : Layout sizes) (s : State k sizes)
    (p : Pos sizes) (v : Val k) (x : Register (width sizes)) :
    State.denote L (Function.update s p v) x = v.amplitude (x (L p)) *
      ∏ t ∈ Finset.univ.erase p, (s t).amplitude (x (L t)) := by
  rw [State.denote_split L _ p]
  simp only [Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro t ht
  rw [Function.update_of_ne (Finset.ne_of_mem_erase ht)]

/-- A physical basis-coordinate update modifies exactly its corresponding
logical amplitude factor. -/
theorem State.denote_update_basis (L : Layout sizes) (s : State k sizes)
    (p : Pos sizes) (x : Register (width sizes)) (b : Bool) :
    State.denote L s (Function.update x (L p) b) = (s p).amplitude b *
      ∏ t ∈ Finset.univ.erase p, (s t).amplitude (x (L t)) := by
  rw [State.denote_split L _ p]
  simp only [Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro t ht
  rw [Function.update_of_ne (fun h => Finset.ne_of_mem_erase ht (L.injective h))]

/-- A local unitary acts by the genuine two-entry matrix-vector product. -/
theorem unitaryAt_mulVec (q : Fin (width sizes))
    (U : Matrix.unitaryGroup Bool ℂ) (ψ : Register (width sizes) → ℂ)
    (x : Register (width sizes)) :
    (Matrix.unitaryAt q U).val.mulVec ψ x =
      ∑ b : Bool, U.val (x q) b * ψ (Function.update x q b) := by
  exact Matrix.unitaryAt_mul_apply q U (fun y _ => ψ y) x (fun _ => false)

/-- Lift a proved one-qubit transition to the whole symbolic product state. -/
theorem State.local_transition (L : Layout sizes) (s : State k sizes)
    (p : Pos sizes) (v : Val k) (U : Matrix.unitaryGroup Bool ℂ)
    (h : U.val.mulVec (s p).amplitude = v.amplitude) :
    (Matrix.unitaryAt (L p) U).val.mulVec (State.denote L s) =
      State.denote L (Function.update s p v) := by
  funext x
  rw [unitaryAt_mulVec, State.denote_update]
  simp_rw [State.denote_update_basis, ← mul_assoc]
  rw [← Finset.sum_mul]
  exact congrArg (fun z => z * ∏ t ∈ Finset.univ.erase p,
    (s t).amplitude (x (L t))) (congrFun h (x (L p)))

/-- Exact Pauli X on a normal symbolic value; the local scalar phase is retained. -/
theorem Val.x_transition (bit : Bool) (phase : Phase k) :
    (qubitUnitary Qubit.X).val.mulVec (Val.nor bit phase).amplitude =
      (Val.nor (!bit) phase).amplitude := by
  funext b
  cases bit <;> cases b <;>
    simp [Matrix.mulVec, dotProduct, qubitUnitary,
      Qubit.X, finTwoEquiv, Val.amplitude]

/-- The compiler's rational source rotation has the exact finite dyadic factor. -/
theorem rotation_factor (q : Nat) (hq : q ≤ k) :
    Complex.exp ((SymbolicNative.angle (Compiler.rotation q) : ℂ) * Complex.I) =
      Phase.factor (Phase.dyadic k q) := by
  rw [Phase.factor_dyadic hq]
  unfold SymbolicNative.angle Compiler.rotation SQIR.Examples.QFT.turn
  congr 1
  push_cast
  ring

/-- The source's positive-angle inverse differs from negation by one full turn. -/
theorem reverseRotation_factor (q : Nat) (hq : q ≤ k) :
    Complex.exp ((SymbolicNative.angle (Compiler.reverseRotation q) : ℂ) * Complex.I) =
      (Phase.factor (Phase.dyadic k q))⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← rotation_factor q hq, ← Complex.exp_add]
  convert Complex.exp_nat_mul_two_pi_mul_I 1 using 1
  unfold SymbolicNative.angle Compiler.reverseRotation
  push_cast
  ring_nf

/-- A source phase rotation agrees with the actual two-by-two phase matrix. -/
theorem Val.rz_transition (q : Nat) (hq : q ≤ k) (v : Val k) :
    (qubitUnitary (Qubit.phase (SymbolicNative.angle (Compiler.rotation q)))).val.mulVec
      v.amplitude = (v.rotate q).amplitude := by
  funext b
  cases v with
  | nor bit phase =>
    cases bit <;> cases b <;>
      simp [Matrix.mulVec, dotProduct, qubitUnitary,
        Qubit.phase, finTwoEquiv, Val.amplitude, Val.rotate, Phase.factor_add,
        ← rotation_factor q hq, mul_comm]
  | phi phase relative =>
    cases b <;>
      simp [Matrix.mulVec, dotProduct, qubitUnitary,
        Qubit.phase, finTwoEquiv, Val.amplitude, Val.rotate, Phase.factor_add,
        ← rotation_factor q hq, mul_assoc, mul_left_comm, mul_comm]

/-- Exact source inverse phase rotation, including the full-turn convention. -/
theorem Val.rrz_transition (q : Nat) (hq : q ≤ k) (v : Val k) :
    (qubitUnitary (Qubit.phase (SymbolicNative.angle (Compiler.reverseRotation q)))).val.mulVec
      v.amplitude = (v.unrotate q).amplitude := by
  have hf := reverseRotation_factor (k := k) q hq
  funext b
  cases v with
  | nor bit phase =>
    cases bit <;> cases b <;>
      simp [Matrix.mulVec, dotProduct, qubitUnitary, Qubit.phase, finTwoEquiv,
        Val.amplitude, Val.unrotate, Phase.factor_sub, hf, div_eq_mul_inv]; ring
  | phi phase relative =>
    cases b <;>
      simp [Matrix.mulVec, dotProduct, qubitUnitary, Qubit.phase, finTwoEquiv,
        Val.amplitude, Val.unrotate, Phase.factor_sub, hf, div_eq_mul_inv]; ring

/-- Actual native Pauli X execution equals direct source-bit exchange. -/
theorem compile_x_correct (L : Layout sizes) (p : Pos sizes) (s : State k sizes)
    (bit : Bool) (phase : Phase k) (hs : s p = .nor bit phase) :
    ((SymbolicNative.Circuit.realize [SymbolicNative.Gate.single (L p) 1 0 1]).matrix).val.mulVec
        (State.denote L s) = State.denote L ((Expr.x p).eval s) := by
  have h := State.local_transition L s p (.nor (!bit) phase) (qubitUnitary Qubit.X)
    (by rw [hs]; exact Val.x_transition bit phase)
  simpa [SymbolicNative.Circuit.realize, SymbolicNative.Gate.realize,
    SymbolicNative.angle, NativeCircuit.matrix, NativeGate.matrix, Qubit.U3_X,
    Expr.eval, hs, Val.flip] using h

/-- Actual native phase execution equals direct finite symbolic rotation. -/
theorem compile_rz_correct (L : Layout sizes) (q : Nat) (p : Pos sizes)
    (s : State k sizes) (hq : q ≤ k) :
    ((SymbolicNative.Circuit.realize [SymbolicNative.Gate.single (L p) 0 0 (Compiler.rotation q)]).matrix).val.mulVec
        (State.denote L s) = State.denote L ((Expr.rz q p).eval s) := by
  have h := State.local_transition L s p ((s p).rotate q)
    (qubitUnitary (Qubit.phase (SymbolicNative.angle (Compiler.rotation q))))
    (Val.rz_transition q hq (s p))
  simpa [SymbolicNative.Circuit.realize, SymbolicNative.Gate.realize,
    NativeCircuit.matrix, NativeGate.matrix, Qubit.U3_phase, Expr.eval] using h

/-- Actual native inverse phase execution equals direct finite symbolic subtraction. -/
theorem compile_rrz_correct (L : Layout sizes) (q : Nat) (p : Pos sizes)
    (s : State k sizes) (hq : q ≤ k) :
    ((SymbolicNative.Circuit.realize [SymbolicNative.Gate.single (L p) 0 0 (Compiler.reverseRotation q)]).matrix).val.mulVec
        (State.denote L s) = State.denote L ((Expr.rrz q p).eval s) := by
  have h := State.local_transition L s p ((s p).unrotate q)
    (qubitUnitary (Qubit.phase (SymbolicNative.angle (Compiler.reverseRotation q))))
    (Val.rrz_transition q hq (s p))
  simpa [SymbolicNative.Circuit.realize, SymbolicNative.Gate.realize,
    NativeCircuit.matrix, NativeGate.matrix, Qubit.U3_phase, Expr.eval] using h

/-- Source skip preserves the actual tensor interpretation. -/
theorem compile_skip_correct (L : Layout sizes) (s : State k sizes) :
    ((SymbolicNative.Circuit.realize ([] : SymbolicNative.Circuit (width sizes))).matrix).val.mulVec (State.denote L s) =
      State.denote L (Expr.eval .skip s) := by
  simp [Expr.eval]

/-- Source left shift is a zero-gate physical operation with a changed layout. -/
theorem compile_lshift_correct (L : Layout sizes) (x : Fin r) (s : State k sizes) :
    ((SymbolicNative.Circuit.realize ([] : SymbolicNative.Circuit (width sizes))).matrix).val.mulVec (State.denote L s) =
      State.denote (L.lshift x) (Expr.eval (.lshift x) s) := by
  simpa [Expr.eval, Layout.lshift] using (State.denote_reindex L
    (Layout.leftPositions sizes x) s).symm

/-- Source right shift is tracked by the inverse finite placement. -/
theorem compile_rshift_correct (L : Layout sizes) (x : Fin r) (s : State k sizes) :
    ((SymbolicNative.Circuit.realize ([] : SymbolicNative.Circuit (width sizes))).matrix).val.mulVec (State.denote L s) =
      State.denote (L.rshift x) (Expr.eval (.rshift x) s) := by
  simpa [Expr.eval, Layout.rshift] using (State.denote_reindex L
    (Layout.rightPositions sizes x) s).symm

/-- Reversal likewise changes only the bijective placement. -/
theorem compile_rev_correct (L : Layout sizes) (x : Fin r) (s : State k sizes) :
    ((SymbolicNative.Circuit.realize ([] : SymbolicNative.Circuit (width sizes))).matrix).val.mulVec (State.denote L s) =
      State.denote (L.rev x) (Expr.eval (.rev x) s) := by
  simpa [Expr.eval, Layout.rev] using (State.denote_reindex L
    (Layout.reversePositions sizes x) s).symm

/-- A fresh circuit cannot move amplitude into the other classical-control block. -/
theorem fresh_mulVec_zero {n : Nat} (c : NativeCircuit n) (q : Fin n)
    (hf : c.Fresh q) (ψ : Register n → ℂ) (bit : Bool)
    (hψ : ∀ y, y q ≠ bit → ψ y = 0) (x : Register n) (hx : x q ≠ bit) :
    c.matrix.val.mulVec ψ x = 0 := by
  apply Finset.sum_eq_zero
  intro y _
  change c.matrix.val x y * ψ y = 0
  by_cases hxy : x q = y q
  · rw [hψ y (fun h => hx (hxy.trans h)), mul_zero]
  · rw [NativeCircuit.fresh_matrix_zero c q hf x y hxy, zero_mul]

/-- Coherent native control on a classically fixed input selects the actual body
or the identity, retaining every scalar amplitude. -/
theorem controlAt_fixed {n : Nat} (c : SymbolicNative.Circuit n) (q : Fin n)
    (hf : c.Fresh q) (ψ : Register n → ℂ) (bit : Bool)
    (hψ : ∀ y, y q ≠ bit → ψ y = 0) :
    (c.controlAt q hf).realize.matrix.val.mulVec ψ =
      if bit then c.realize.matrix.val.mulVec ψ else ψ := by
  have hfr := (SymbolicNative.Circuit.fresh_realize q c).mpr hf
  rw [SymbolicNative.Circuit.realize_controlAt]
  funext x
  have hrow : (c.realize.controlAt q hfr).matrix.val.mulVec ψ x =
      if x q then c.realize.matrix.val.mulVec ψ x else ψ x := by
    cases hx : x q <;>
      simp [Matrix.mulVec, dotProduct, NativeCircuit.controlAt_matrix_apply, Matrix.one_apply, hx]
  rw [hrow]
  cases bit <;> cases hx : x q
  · rfl
  · simpa only [Bool.false_eq_true, ↓reduceIte] using
      (fresh_mulVec_zero c.realize q hfr ψ false hψ x (by simp [hx])).trans
        (hψ x (by simp [hx])).symm
  · simpa only [Bool.false_eq_true, ↓reduceIte] using
      (hψ x (by simp [hx])).trans
        (fresh_mulVec_zero c.realize q hfr ψ true hψ x (by simp [hx])).symm
  · rfl

/-- A normal source control has no amplitude in the opposite physical block. -/
theorem State.denote_control_zero (L : Layout sizes) (s : State k sizes)
    (p : Pos sizes) (bit : Bool) (phase : Phase k) (hs : s p = .nor bit phase)
    (x : Register (width sizes)) (hx : x (L p) ≠ bit) : State.denote L s x = 0 := by
  rw [State.denote_split L s p]
  simp [hs, Val.amplitude, hx]

/-- The actual six/fifteen-gate controlled expansion implements the independent
source branch, whenever the body is fresh and returns to its original layout. -/
theorem compile_cu_correct (L : Layout sizes) (p : Pos sizes) (body : Expr sizes)
    (out : Compiled sizes) (s : State k sizes) (bit : Bool) (phase : Phase k)
    (hs : s p = .nor bit phase) (hL : out.layoutOut = L)
    (hf : out.gates.Fresh (L p))
    (hbody : out.gates.realize.matrix.val.mulVec (State.denote L s) =
      State.denote out.layoutOut (body.eval s)) :
    (out.gates.controlAt (L p) hf).realize.matrix.val.mulVec (State.denote L s) =
      State.denote L ((Expr.cu p body).eval s) := by
  rw [controlAt_fixed out.gates (L p) hf (State.denote L s) bit
    (fun x hx => State.denote_control_zero L s p bit phase hs x hx)]
  rw [hL] at hbody
  cases bit <;> simp [Expr.eval, hs, Val.bit, hbody]

/-- Exact physical bridges compose in source order across changing layouts. -/
theorem compile_seq_correct (L : Layout sizes) (first second : Expr sizes)
    (a b : Compiled sizes) (s : State k sizes)
    (ha : a.gates.realize.matrix.val.mulVec (State.denote L s) =
      State.denote a.layoutOut (first.eval s))
    (hb : b.gates.realize.matrix.val.mulVec (State.denote a.layoutOut (first.eval s)) =
      State.denote b.layoutOut (second.eval (first.eval s))) :
    (a.gates ++ b.gates).realize.matrix.val.mulVec (State.denote L s) =
      State.denote b.layoutOut ((Expr.seq first second).eval s) := by
  rw [SymbolicNative.Circuit.realize_append, NativeCircuit.matrix_append,
    Matrix.UnitaryGroup.mul_val, ← Matrix.mulVec_mulVec, ha, hb]
  rfl

end VQO.OQASM
