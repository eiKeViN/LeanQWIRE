/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.UnitaryOps.ProgramControlAt

/-! # Freshness and compositional operations on structured unitary programs

Freshness describes the actual emitted operands. Inversion preserves that syntactic property,
so source control/inverse/repetition laws can be used without an extra freshness assumption.
-/

@[expose] public section
namespace SQIR
set_option backward.isDefEq.respectTransparency false

@[simp] theorem NativeCircuit.support_nil {n : Nat} :
    support ([] : NativeCircuit n) = ∅ := rfl

@[simp] theorem NativeCircuit.support_cons {n : Nat} (g : NativeGate n) (c : NativeCircuit n) :
    support (g :: c) = g.support ∪ c.support := rfl

@[simp] theorem NativeCircuit.support_append {n : Nat} (a b : NativeCircuit n) :
    support (a ++ b) = a.support ∪ b.support := by
  induction a with
  | nil => simp
  | cons g tail ih => simp only [List.cons_append, support_cons, ih, Finset.union_assoc]

@[simp] theorem NativeGate.support_map {m n : Nat} (f : Fin m ↪ Fin n) (g : NativeGate m) :
    (g.map f).support = g.support.image f := by cases g <;> simp [map,support]

@[simp] theorem NativeCircuit.support_map {m n : Nat} (f : Fin m ↪ Fin n) (c : NativeCircuit m) :
    (map f c).support = c.support.image f := by
  induction c with
  | nil => simp
  | cons g tail ih => simp only [map_cons,support_cons,NativeGate.support_map,ih,Finset.image_union]

/-- Every synthesized control touches exactly its control and the mapped original operands. -/
theorem NativeGate.support_control {n : Nat} (g : NativeGate n) :
    g.control.support = g.support.biUnion (fun q => {(0 : Fin (n+1)),q.succ}) := by
  cases g <;> ext q <;>
    simp [control, nativeCU, nativeToffoli, toffoliMiddle, Circuit.toNative,
      nativeGateOfGate, NativeCircuit.support, support]

theorem NativeCircuit.support_control {n : Nat} (c : NativeCircuit n) :
    c.control.support = c.support.biUnion (fun q => {(0 : Fin (n+1)),q.succ}) := by
  induction c with
  | nil => simp [control]
  | cons g tail ih =>
    change (g.control ++ NativeCircuit.control tail).support = _
    rw [support_append,NativeGate.support_control,ih,support_cons]
    ext q
    simp only [Finset.mem_union,Finset.mem_biUnion,or_and_right,exists_or]

/-- Structural dagger retains precisely the native operand support, even under nested control. -/
theorem UnitaryProgram.support_lower_dagger {n : Nat} (p : UnitaryProgram n) :
    p.dagger.lower.support = p.lower.support := by
  induction p with
  | skip n => rfl
  | single q θ φ lam => rfl
  | cnot c t hct => rfl
  | seq p q ih jh => simp only [dagger,lower,NativeCircuit.support_append,ih,jh,Finset.union_comm]
  | par p q ih jh => simp only [dagger,lower,NativeCircuit.support_append,
      NativeCircuit.support_map,ih,jh]
  | controlled p ih => simp only [dagger,lower,NativeCircuit.support_control,ih]
  | rename e p ih => simp only [dagger,lower,NativeCircuit.support_map,ih]

@[simp] theorem UnitaryProgram.fresh_dagger {n : Nat} (q : Fin n) (p : UnitaryProgram n) :
    p.dagger.Fresh q ↔ p.Fresh q := by
  simp only [Fresh,NativeCircuit.fresh_iff_not_mem_support,support_lower_dagger]

/-- Native same-width control distributes over the actual emitted sequence. -/
theorem NativeCircuit.controlAt_append {n : Nat} (q : Fin n) (a b : NativeCircuit n)
    (h : (a ++ b).Fresh q) :
    NativeCircuit.controlAt q (a ++ b) h =
      NativeCircuit.controlAt q a ((fresh_append q a b).mp h).1 ++
      NativeCircuit.controlAt q b ((fresh_append q a b).mp h).2 := by
  induction a with
  | nil => rfl
  | cons g tail ih =>
    simp only [List.cons_append,controlAt,ih,List.append_assoc]

@[simp] theorem UnitaryProgram.fresh_seq {n : Nat} (q : Fin n) (p r : UnitaryProgram n) :
    (p.seq r).Fresh q ↔ p.Fresh q ∧ r.Fresh q := by
  simp only [Fresh,lower,NativeCircuit.fresh_append]

@[simp] theorem UnitaryProgram.fresh_repeat {n : Nat} (q : Fin n) (p : UnitaryProgram n) (k : Nat) :
    (p.repeat k).Fresh q ↔ k = 0 ∨ p.Fresh q := by
  induction k with
  | zero => simp [UnitaryProgram.repeat,Fresh,lower]
  | succ k ih =>
    simp only [UnitaryProgram.repeat,fresh_seq,ih,Nat.succ_ne_zero,false_or]
    tauto

/-- Same-width coherent control is compositional for arbitrary real-angle programs. -/
theorem UnitaryProgram.controlAt_seq_matrix {n : Nat} (q : Fin n) (p r : UnitaryProgram n)
    (hp : p.Fresh q) (hr : r.Fresh q) :
    ((p.seq r).controlAt q ((fresh_seq q p r).mpr ⟨hp,hr⟩)).matrix =
      (r.controlAt q hr).matrix * (p.controlAt q hp).matrix := by
  simp only [controlAt,NativeCircuit.toProgram_matrix,lower,
    NativeCircuit.controlAt_append,NativeCircuit.matrix_append]

/-- Repeated native control equals controlling the repeated program, including zero copies. -/
theorem UnitaryProgram.controlAt_repeat_matrix {n : Nat} (q : Fin n) (p : UnitaryProgram n)
    (hp : p.Fresh q) (k : Nat) :
    ((p.repeat k).controlAt q ((fresh_repeat q p k).mpr (Or.inr hp))).matrix =
      ((p.controlAt q hp).repeat k).matrix := by
  induction k with
  | zero => simp [UnitaryProgram.repeat,controlAt,lower,NativeCircuit.controlAt,NativeCircuit.toProgram,matrix]
  | succ k ih =>
    change ((p.seq (p.repeat k)).controlAt q _).matrix =
      ((p.controlAt q hp).seq ((p.controlAt q hp).repeat k)).matrix
    rw [controlAt_seq_matrix q p (p.repeat k) hp
      ((fresh_repeat q p k).mpr (Or.inr hp)),ih,matrix]

/-- Inverting a fresh body and its coherent control commute with exact scalar phase. -/
theorem UnitaryProgram.controlAt_dagger_matrix {n : Nat} (q : Fin n) (p : UnitaryProgram n)
    (hp : p.Fresh q) :
    (p.dagger.controlAt q ((fresh_dagger q p).mpr hp)).matrix =
      (p.controlAt q hp).dagger.matrix := by
  rw [matrix_dagger]
  apply Subtype.ext
  ext a b
  change (p.dagger.controlAt q _).matrix.val a b = star ((p.controlAt q hp).matrix.val b a)
  have hinv : p.dagger.matrix.val a b = star (p.matrix.val b a) := by
    rw [matrix_dagger]
    rfl
  rw [controlAt_matrix_apply,controlAt_matrix_apply,hinv]
  by_cases hab : a q = b q
  · cases ha : a q <;> simp [ha,← hab,Matrix.one_apply,eq_comm]
  · have hz : p.matrix.val b a = 0 := by
      simpa only [lower_correct] using NativeCircuit.fresh_matrix_zero p.lower q hp b a (Ne.symm hab)
    have hne : a ≠ b := fun he => hab (congrFun he q)
    simp [hz,hne,Ne.symm hne]

end SQIR
