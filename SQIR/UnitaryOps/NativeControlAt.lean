/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.UnitaryOps.NativeCU

/-! # Native control at an arbitrary existing fresh register coordinate

The selected control wire already belongs to the register and is absent from the body. Every
controlled instruction is synthesized into an actual U3/CNOT list at the same register width.
The matrix contract retains coherent superpositions of the selected control coordinate.
-/

@[expose] public section
namespace SQIR
set_option backward.isDefEq.respectTransparency false

/-- The explicit operands of a native instruction, independent of its real parameters. -/
def NativeGate.support {n : Nat} : NativeGate n → Finset (Fin n)
  | .single q _ _ _ => {q}
  | .cnot c t _ => {c,t}

def NativeGate.Fresh {n : Nat} (q : Fin n) (g : NativeGate n) : Prop := q ∉ g.support

@[simp] theorem NativeGate.fresh_cnot {n : Nat} (q c t : Fin n) (hct : c ≠ t) :
    (NativeGate.cnot c t hct).Fresh q ↔ q ≠ c ∧ q ≠ t := by simp [Fresh,support]

def NativeCircuit.support {n : Nat} (c : NativeCircuit n) : Finset (Fin n) :=
  c.foldr (fun g rest => g.support ∪ rest) ∅

def NativeCircuit.Fresh {n : Nat} (q : Fin n) (c : NativeCircuit n) : Prop :=
  ∀ g ∈ c, g.Fresh q

@[simp] theorem NativeCircuit.fresh_nil {n : Nat} (q : Fin n) :
    Fresh q ([] : NativeCircuit n) := by simp [Fresh]

@[simp] theorem NativeCircuit.fresh_cons {n : Nat} (q : Fin n) (g : NativeGate n)
    (tail : NativeCircuit n) : Fresh q (g :: tail) ↔ g.Fresh q ∧ Fresh q tail := by
  simp [Fresh]

theorem NativeCircuit.fresh_iff_not_mem_support {n : Nat} (q : Fin n) (c : NativeCircuit n) :
    Fresh q c ↔ q ∉ c.support := by
  induction c with
  | nil => simp [Fresh, support]
  | cons g tail ih => simp [fresh_cons, support, NativeGate.Fresh, ih]

/-- A body instruction that does not touch q cannot connect different values of q. -/
theorem NativeGate.fresh_matrix_zero {n : Nat} (g : NativeGate n) (q : Fin n)
    (hq : g.Fresh q) (a b : Register n) (hab : a q ≠ b q) : g.matrix.val a b = 0 := by
  cases g with
  | single t θ φ lam =>
    have hqt : q ≠ t := by simpa [Fresh, support] using hq
    have hrest : (fun j : {j : Fin n // j ≠ t} => a j) ≠
        (fun j : {j : Fin n // j ≠ t} => b j) :=
      fun h => hab (congrFun h ⟨q,hqt⟩)
    simp [matrix, Matrix.unitaryAt_apply, hrest]
  | cnot c t hct =>
    have hqt : q ≠ t := by simpa [Fresh, support] using ((fresh_cnot q c t hct).mp hq).2
    have he : (Register.cnot c t hct).symm a ≠ b := by
      intro h
      have h' := congrFun h q
      apply hab
      simpa [Register.cnot, Function.update_of_ne hqt] using h'
    simp [matrix, Matrix.unitaryPerm_apply, he]

/-- A fresh circuit preserves the two coherent blocks determined by the control coordinate. -/
theorem NativeCircuit.fresh_matrix_zero {n : Nat} (c : NativeCircuit n) (q : Fin n)
    (hq : c.Fresh q) (a b : Register n) (hab : a q ≠ b q) : c.matrix.val a b = 0 := by
  induction c generalizing a b with
  | nil =>
    have hne : a ≠ b := fun h => hab (congrFun h q)
    simp [matrix, hne]
  | cons g tail ih =>
    rw [matrix_cons]
    change ∑ m, (NativeCircuit.matrix tail).val a m * g.matrix.val m b = 0
    apply Finset.sum_eq_zero
    intro m _
    by_cases ham : a q = m q
    · have hmb : m q ≠ b q := fun h => hab (ham.trans h)
      rw [g.fresh_matrix_zero q ((fresh_cons q g tail).mp hq).1 m b hmb, mul_zero]
    · rw [ih ((fresh_cons q g tail).mp hq).2 a m ham, zero_mul]

/-- Local coherent-control insertion has the exact whole-register row contract. -/
theorem Register.unitaryPair_controlled_apply {n : Nat} (q t : Fin n) (hqt : q ≠ t)
    (U : Matrix.unitaryGroup Bool ℂ) (a b : Register n) :
    (Register.unitaryPair q t hqt (Qubit.booleanControllize U)).val a b =
      if a q then (Matrix.unitaryAt t U).val a b else
        (1 : Matrix (Register n) (Register n) ℂ) a b := by
  have hone : Register.unitaryPair q t hqt (Matrix.unitaryTensor 1 1) =
      (1 : Matrix.unitaryGroup (Register n) ℂ) := by
    rw [Register.unitaryPair_target, Matrix.unitaryAt_one]
  rw [← Register.unitaryPair_target q t hqt U]
  change _ = if a q then _ else
    (1 : Matrix.unitaryGroup (Register n) ℂ).val a b
  rw [← hone]
  simp only [Register.unitaryPair, Matrix.unitaryTransport_apply, Matrix.unitaryTensor_apply,
    Register.splitPair, Equiv.coe_fn_mk]
  cases ha : a q <;> cases hb : b q <;>
    simp_all [Matrix.one_apply]

/-- Add an existing, unused control coordinate without adding any register wire. -/
noncomputable def NativeGate.controlAt {n : Nat} (q : Fin n) :
    (g : NativeGate n) → g.Fresh q → NativeCircuit n
  | .single t θ φ lam, hq =>
      nativeCU q t (by simpa [Fresh,support] using hq) θ φ lam
  | .cnot c t hct, hq =>
      (nativeToffoli q c t (by simpa [Fresh,support] using ((fresh_cnot q c t hct).mp hq).1)
        (by simpa [Fresh,support] using ((fresh_cnot q c t hct).mp hq).2) hct).toNative

@[simp] theorem NativeGate.controlAt_length_single {n : Nat} (q t : Fin n)
    (θ φ lam : ℝ) (hq : (NativeGate.single t θ φ lam).Fresh q) :
    (NativeGate.controlAt q (.single t θ φ lam) hq).length = 6 := by rfl

@[simp] theorem NativeGate.controlAt_length_cnot {n : Nat} (q c t : Fin n)
    (hct : c ≠ t) (hq : (NativeGate.cnot c t hct).Fresh q) :
    (NativeGate.controlAt q (.cnot c t hct) hq).length = 15 := by
  simp only [controlAt, Circuit.length_toNative, nativeToffoli_length]

/-- Each actual synthesized primitive is identity on control-false rows and the body on true rows. -/
theorem NativeGate.controlAt_matrix_apply {n : Nat} (q : Fin n) (g : NativeGate n)
    (hq : g.Fresh q) (a b : Register n) :
    (g.controlAt q hq).matrix.val a b =
      if a q then g.matrix.val a b else (1 : Matrix (Register n) (Register n) ℂ) a b := by
  cases g with
  | single t θ φ lam =>
    rw [controlAt,nativeCU_matrix]
    exact Register.unitaryPair_controlled_apply q t _ _ a b
  | cnot c t hct =>
    rw [controlAt,Circuit.matrix_toNative,nativeToffoli_matrix]
    cases ha : a q <;>
      simp [NativeGate.matrix, Matrix.unitaryPerm_apply, Matrix.one_apply,
        Register.toffoli, Register.cnot, ha]

/-- Control every instruction using the same existing fresh coordinate. -/
noncomputable def NativeCircuit.controlAt {n : Nat} (q : Fin n) :
    (c : NativeCircuit n) → c.Fresh q → NativeCircuit n
  | [], _ => []
  | g :: tail, hq =>
      g.controlAt q ((fresh_cons q g tail).mp hq).1 ++ controlAt q tail ((fresh_cons q g tail).mp hq).2

/-- Coherent, same-width control of every native circuit, including entangled spectator inputs. -/
theorem NativeCircuit.controlAt_matrix_apply {n : Nat} (q : Fin n) (c : NativeCircuit n)
    (hq : c.Fresh q) (a b : Register n) :
    (c.controlAt q hq).matrix.val a b =
      if a q then c.matrix.val a b else (1 : Matrix (Register n) (Register n) ℂ) a b := by
  induction c generalizing a b with
  | nil => simp [controlAt]
  | cons g tail ih =>
    simp only [controlAt,matrix_append, Matrix.UnitaryGroup.mul_val,Matrix.mul_apply]
    simp_rw [ih,NativeGate.controlAt_matrix_apply]
    cases ha : a q
    · change (∑ m, (1 : Matrix (Register n) (Register n) ℂ) a m *
          (if m q then g.matrix.val m b else (1 : Matrix (Register n) (Register n) ℂ) m b)) =
        (1 : Matrix (Register n) (Register n) ℂ) a b
      simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_ite_eq]
      simp [ha]
    · change ∑ m, (NativeCircuit.matrix tail).val a m *
        (if m q then g.matrix.val m b else (1 : Matrix (Register n) (Register n) ℂ) m b) =
          ∑ m, (NativeCircuit.matrix tail).val a m * g.matrix.val m b
      apply Finset.sum_congr rfl
      intro m _
      cases hm : m q
      · have hzero := NativeCircuit.fresh_matrix_zero tail q ((fresh_cons q g tail).mp hq).2 a m
          (by simp [ha,hm])
        simp [hzero]
      · simp

/-- Exact native instruction expansion cost: six per U3 gate and fifteen per CNOT. -/
def NativeGate.controlCost {n : Nat} : NativeGate n → Nat
  | .single .. => 6
  | .cnot .. => 15

theorem NativeGate.controlAt_length {n : Nat} (q : Fin n) (g : NativeGate n)
    (hq : g.Fresh q) : (g.controlAt q hq).length = g.controlCost := by
  cases g <;> simp [controlCost]

theorem NativeCircuit.controlAt_length {n : Nat} (q : Fin n) (c : NativeCircuit n)
    (hq : c.Fresh q) : (c.controlAt q hq).length = (c.map NativeGate.controlCost).sum := by
  induction c with
  | nil => rfl
  | cons g tail ih =>
    simp only [controlAt,List.length_append,NativeGate.controlAt_length,List.map_cons,
      List.sum_cons,ih]

@[simp] theorem NativeCircuit.fresh_append {n : Nat} (q : Fin n) (c d : NativeCircuit n) :
    Fresh q (c ++ d) ↔ Fresh q c ∧ Fresh q d := by simp [Fresh,or_imp,forall_and]

/-- Native control synthesis touches only its selected control and the original operands. -/
theorem NativeGate.controlAt_fresh {n : Nat} (q r : Fin n) (g : NativeGate n)
    (hq : g.Fresh q) (hr : g.Fresh r) (hrq : r ≠ q) : (g.controlAt q hq).Fresh r := by
  cases g with
  | single t θ φ lam =>
    have hrt : r ≠ t := by simpa [Fresh,support] using hr
    simp [NativeCircuit.Fresh, controlAt,nativeCU,Fresh,support,hrq,hrt]
  | cnot c t hct =>
    have hrc : r ≠ c := ((fresh_cnot r c t hct).mp hr).1
    have hrt : r ≠ t := ((fresh_cnot r c t hct).mp hr).2
    simp [NativeCircuit.Fresh, controlAt,Circuit.toNative,nativeToffoli,toffoliMiddle,
      nativeGateOfGate,Fresh,support,hrq,hrc,hrt]

/-- Every spectator untouched by the body remains untouched by the actual emitted list. -/
theorem NativeCircuit.controlAt_fresh {n : Nat} (q r : Fin n) (c : NativeCircuit n)
    (hq : c.Fresh q) (hr : c.Fresh r) (hrq : r ≠ q) : (c.controlAt q hq).Fresh r := by
  induction c with
  | nil => exact fresh_nil r
  | cons g tail ih =>
    rw [controlAt,fresh_append]
    exact ⟨g.controlAt_fresh q r ((fresh_cons q g tail).mp hq).1
        ((fresh_cons r g tail).mp hr).1 hrq,
      ih ((fresh_cons q g tail).mp hq).2 ((fresh_cons r g tail).mp hr).2⟩

end SQIR
