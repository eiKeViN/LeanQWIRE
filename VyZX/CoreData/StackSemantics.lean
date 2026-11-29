/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VyZX.CoreData.Transport
public import VyZX.CoreData.Proportional

/-! # Repeated juxtaposition and tensor powers

The source's two repeated-stack operations share the same matrix tensor semantics.
Dimension casts are explicit reindexings, including the empty tensor power.
-/

@[expose] public section
namespace VyZX

private theorem cast_diag {n m : Nat} (h : n = m) (d : ZX n n) :
    Eq.mp (congrArg (fun k => ZX k k) h) d = d.cast h h := by
  subst m
  rfl

private theorem cast_pair {n m n' m' : Nat} (hn : n = n') (hm : m = m') (d : ZX n m) :
    Eq.mp (congrArg₂ ZX hn hm) d = d.cast hn hm := by
  subst n'
  subst m'
  rfl

theorem repeatWidth (k n : Nat) : n + k * n = (k + 1) * n := by
  simp only [Nat.succ_mul, Nat.add_comm]

theorem ZX.nStack_succ {n m : Nat} (d : ZX n m) (k : Nat) :
    d.nStack (k + 1) = (d.stack (d.nStack k)).cast (repeatWidth k n) (repeatWidth k m) := by
  simp only [nStack]
  change Eq.mp (congrArg₂ ZX (repeatWidth k n) (repeatWidth k m))
    (d.stack (d.nStack k)) = _
  exact cast_pair _ _ _

theorem ZX.nStack_zero {n m : Nat} (d : ZX n m) :
    d.nStack 0 = ZX.empty.cast (Nat.zero_mul n).symm (Nat.zero_mul m).symm := by
  simp only [nStack]
  change Eq.mp (congrArg₂ ZX (Nat.zero_mul n).symm (Nat.zero_mul m).symm) ZX.empty = _
  exact cast_pair _ _ _

theorem ZX.nStack1_succ (d : ZX 1 1) (k : Nat) :
    d.nStack1 (k + 1) = (d.stack (d.nStack1 k)).cast
      (Nat.add_comm 1 k) (Nat.add_comm 1 k) := by
  simp only [nStack1]
  change Eq.mp (congrArg (fun j => ZX j j) (Nat.add_comm 1 k))
    (d.stack (d.nStack1 k)) = _
  exact cast_diag _ _

noncomputable def tensorPower (A : Operator 1 1) : (n : Nat) → Operator n n
  | 0 => 1
  | n + 1 => (tensor A (tensorPower A n)).submatrix
      (registerCast (Nat.add_comm 1 n)) (registerCast (Nat.add_comm 1 n))

theorem ZX.denote_nStack1 (d : ZX 1 1) (n : Nat) :
    (d.nStack1 n).denote = tensorPower d.denote n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [nStack1_succ, denote_cast, denote_stack, ih]
      rfl

/-- Tensor powers of a rectangular map; every width transport is explicit. -/
noncomputable def tensorPowerRect {n m : Nat} (A : Operator n m) :
    (k : Nat) → Operator (k * n) (k * m)
  | 0 => fun _ _ => 1
  | k + 1 => (tensor A (tensorPowerRect A k)).submatrix
      (registerCast (repeatWidth k m)) (registerCast (repeatWidth k n))

theorem ZX.denote_nStack {n m : Nat} (d : ZX n m) (k : Nat) :
    (d.nStack k).denote = tensorPowerRect d.denote k := by
  induction k with
  | zero =>
      rw [nStack_zero, denote_cast]
      ext y x
      simp only [denote_empty, Matrix.submatrix_apply, Matrix.one_apply, tensorPowerRect]
      rw [ite_eq_left (Subsingleton.elim _ _)]
  | succ k ih =>
      rw [nStack_succ, denote_cast, denote_stack, ih]
      rfl

theorem ZX.nStack1_congr {d e : ZX 1 1} (h : d.denote = e.denote) (n : Nat) :
    (d.nStack1 n).denote = (e.nStack1 n).denote := by
  rw [denote_nStack1, denote_nStack1, h]

theorem ZX.nStack_congr {n m : Nat} {d e : ZX n m}
    (h : d.denote = e.denote) (k : Nat) : (d.nStack k).denote = (e.nStack k).denote := by
  rw [denote_nStack, denote_nStack, h]

open scoped Matrix

theorem tensorPowerRect_transpose {n m : Nat} (A : Operator n m) (k : Nat) :
    tensorPowerRect Aᵀ k = (tensorPowerRect A k)ᵀ := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [tensorPowerRect, Matrix.transpose_submatrix, tensor_transpose, ih]

theorem tensorPowerRect_conjTranspose {n m : Nat} (A : Operator n m) (k : Nat) :
    tensorPowerRect Aᴴ k = (tensorPowerRect A k)ᴴ := by
  induction k with
  | zero =>
      ext y x
      change (1 : ℂ) = star (1 : ℂ)
      simp
  | succ k ih => simp only [tensorPowerRect, Matrix.conjTranspose_submatrix,
      tensor_conjTranspose, ih]

theorem ZX.nStack_transpose {n m : Nat} (d : ZX n m) (k : Nat) :
    (d.transpose.nStack k).denote = (d.nStack k).transpose.denote := by
  rw [denote_nStack, denote_transpose, tensorPowerRect_transpose,
    denote_transpose, denote_nStack]

theorem ZX.nStack_adjoint {n m : Nat} (d : ZX n m) (k : Nat) :
    (d.adjoint.nStack k).denote = (d.nStack k).adjoint.denote := by
  rw [denote_nStack, denote_adjoint, tensorPowerRect_conjTranspose,
    denote_adjoint, denote_nStack]

theorem tensorPowerRect_smul {n m : Nat} (c : ℂ) (A : Operator n m) (k : Nat) :
    tensorPowerRect (c • A) k = c ^ k • tensorPowerRect A k := by
  induction k with
  | zero =>
      ext y x
      change (1 : ℂ) = c ^ 0 * 1
      simp
  | succ k ih =>
      simp only [tensorPowerRect, ih, tensor_smul_left, tensor_smul_right]
      ext y x
      simp [Matrix.submatrix_apply, pow_succ, smul_smul, mul_assoc, mul_comm]

theorem tensorPower_smul (c : ℂ) (A : Operator 1 1) (k : Nat) :
    tensorPower (c • A) k = c ^ k • tensorPower A k := by
  induction k with
  | zero => simp [tensorPower]
  | succ k ih =>
      simp only [tensorPower, ih, tensor_smul_left, tensor_smul_right]
      ext y x
      simp [Matrix.submatrix_apply, pow_succ, smul_smul, mul_assoc, mul_comm]

open ZX in
theorem ZX.ProportionalBy.nStack {n m : Nat} {c : ℂ} {d e : ZX n m}
    (h : ProportionalBy c d e) (k : Nat) :
    ProportionalBy (c ^ k) (d.nStack k) (e.nStack k) := by
  refine ⟨?_, pow_ne_zero k h.2⟩
  rw [ZX.denote_nStack, ZX.denote_nStack, h.1, tensorPowerRect_smul]

open ZX in
theorem ZX.ProportionalBy.nStack1 {c : ℂ} {d e : ZX 1 1}
    (h : ProportionalBy c d e) (k : Nat) :
    ProportionalBy (c ^ k) (d.nStack1 k) (e.nStack1 k) := by
  refine ⟨?_, pow_ne_zero k h.2⟩
  rw [ZX.denote_nStack1, ZX.denote_nStack1, h.1, tensorPower_smul]

open ZX in
theorem ZX.Proportional.nStack {n m : Nat} {d e : ZX n m}
    (h : Proportional d e) (k : Nat) : Proportional (d.nStack k) (e.nStack k) := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c ^ k, hc.nStack k⟩

open ZX in
theorem ZX.Proportional.nStack1 {d e : ZX 1 1}
    (h : Proportional d e) (k : Nat) : Proportional (d.nStack1 k) (e.nStack1 k) := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c ^ k, hc.nStack1 k⟩

theorem hadamards_cast {n m : Nat} (h : n = m) :
    (hadamards n).submatrix (registerCast h) (registerCast h) = hadamards m := by
  subst m
  rfl

@[simp] theorem ZX.denote_nStack1_wire (n : Nat) :
    (ZX.wire.nStack1 n).denote = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [nStack1_succ, denote_cast, denote_stack, denote_wire, ih, tensor_one]
      exact Matrix.submatrix_one_equiv _

@[simp] theorem ZX.denote_nStack1_box (n : Nat) :
    (ZX.box.nStack1 n).denote = hadamards n := by
  induction n with
  | zero => exact hadamards_zero_matrix.symm
  | succ n ih =>
      simp only [nStack1_succ, denote_cast, denote_stack, denote_box, ih,
        ← hadamards_add, hadamards_cast]

end VyZX
