/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.UnitarySem.Native
public import SQIR.Syntax.RegisterSplit
public import SQIR.UnitaryOps.Relabel
public import Mathlib.Data.Fin.Embedding

/-! # Concrete embedding of native instructions into larger registers -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace SQIR

/-- Injectively map every operand of an ordinary U3/CNOT instruction. -/
def NativeGate.map {m n} (f : Fin m ↪ Fin n) : NativeGate m → NativeGate n
  | .single q θ φ lam => .single (f q) θ φ lam
  | .cnot c t hct => .cnot (f c) (f t) (fun h => hct (f.injective h))

/-- Embedding rewrites each concrete operand while retaining instruction order. -/
def NativeCircuit.map {m n} (f : Fin m ↪ Fin n) (c : NativeCircuit m) : NativeCircuit n :=
  List.map (NativeGate.map f) c

@[simp] theorem NativeCircuit.map_nil {m n} (f : Fin m ↪ Fin n) :
    map f ([] : NativeCircuit m) = [] := rfl
@[simp] theorem NativeCircuit.map_cons {m n} (f : Fin m ↪ Fin n) (g : NativeGate m)
    (c : NativeCircuit m) : map f (g :: c) = g.map f :: map f c := rfl
@[simp] theorem NativeCircuit.length_map {m n} (f : Fin m ↪ Fin n) (c : NativeCircuit m) :
    (map f c).length = c.length := List.length_map _

theorem NativeGate.matrix_map_relabel {n} (e : Equiv.Perm (Fin n)) (g : NativeGate n) :
    (g.map e.toEmbedding).matrix = Matrix.unitaryTransport (Register.relabel e).symm g.matrix := by
  cases g with
  | single q θ φ lam => exact (Register.unitaryAt_relabel e q _).symm
  | cnot c t hct => exact (Register.unitaryCnot_relabel e c t hct).symm

theorem NativeCircuit.matrix_map_relabel {n} (e : Equiv.Perm (Fin n)) (c : NativeCircuit n) :
    (map e.toEmbedding c).matrix = Matrix.unitaryTransport (Register.relabel e).symm c.matrix := by
  induction c with
  | nil => simp
  | cons g c ih => simp only [map_cons, matrix_cons, NativeGate.matrix_map_relabel, ih,
      Matrix.unitaryTransport_mul]

@[simp] theorem Register.splitAdd_left (m n : Nat) (x : Register (m + n)) (q : Fin m) :
    ((Register.splitAdd m n) x).1 q = x (q.castAdd n) := rfl

@[simp] theorem Register.splitAdd_right (m n : Nat) (x : Register (m + n)) (q : Fin n) :
    ((Register.splitAdd m n) x).2 q = x (q.natAdd m) := rfl

private theorem left_complement {m n} (q : Fin m) (x y : Register (m + n)) :
    ((fun j : {j : Fin (m+n) // j ≠ q.castAdd n} => x j.val) = fun j => y j.val) ↔
      (((fun j : {j : Fin m // j ≠ q} => x (j.val.castAdd n)) = fun j => y (j.val.castAdd n)) ∧
       ((fun j : Fin n => x (j.natAdd m)) = fun j => y (j.natAdd m))) := by
  constructor
  · intro h
    constructor
    · funext j
      exact congrFun h ⟨j.val.castAdd n, fun he => j.property ((Fin.castAdd_injective m n) he)⟩
    · funext j
      have hj : j.natAdd m ≠ q.castAdd n := by
        intro he
        have hv := congrArg Fin.val he
        simp only [Fin.val_natAdd, Fin.val_castAdd] at hv
        omega
      exact congrFun h ⟨j.natAdd m, hj⟩
  · rintro ⟨hl, hr⟩
    funext j
    rcases j with ⟨j, hj⟩
    revert hj
    refine Fin.addCases ?_ ?_ j
    · intro a ha
      exact congrFun hl ⟨a, fun he => ha (congrArg (Fin.castAdd n) he)⟩
    · intro b _
      exact congrFun hr b

/-- Embedding one local unitary into the left contiguous subregister is a genuine tensor lift. -/
theorem Register.unitaryAt_left {m n} (q : Fin m) (U : Matrix.unitaryGroup Bool ℂ) :
    Matrix.unitaryAt (q.castAdd n) U = Matrix.unitaryTransport (Register.splitAdd m n)
      (Matrix.unitaryTensor (Matrix.unitaryAt q U) 1) := by
  apply Subtype.ext
  ext x y
  simp only [Matrix.unitaryTransport_apply, Matrix.unitaryTensor_apply, Matrix.unitaryAt_apply]
  change U.val (x (q.castAdd n)) (y (q.castAdd n)) *
      (if (fun j : {j : Fin (m+n) // j ≠ q.castAdd n} => x j.val) = (fun j => y j.val) then 1 else 0) =
    (U.val (x (q.castAdd n)) (y (q.castAdd n)) *
      (if (fun j : {j : Fin m // j ≠ q} => x (j.val.castAdd n)) = (fun j => y (j.val.castAdd n)) then 1 else 0)) *
      (if (fun j : Fin n => x (j.natAdd m)) = (fun j => y (j.natAdd m)) then 1 else 0)
  simp only [left_complement]
  split_ifs <;> simp_all

private theorem right_complement {m n} (q : Fin n) (x y : Register (m + n)) :
    ((fun j : {j : Fin (m+n) // j ≠ q.natAdd m} => x j.val) = fun j => y j.val) ↔
      (((fun j : Fin m => x (j.castAdd n)) = fun j => y (j.castAdd n)) ∧
       ((fun j : {j : Fin n // j ≠ q} => x (j.val.natAdd m)) = fun j => y (j.val.natAdd m))) := by
  constructor
  · intro h
    constructor
    · funext j
      have hj : j.castAdd n ≠ q.natAdd m := by
        intro he
        have hv := congrArg Fin.val he
        simp only [Fin.val_natAdd, Fin.val_castAdd] at hv
        omega
      exact congrFun h ⟨j.castAdd n, hj⟩
    · funext j
      exact congrFun h ⟨j.val.natAdd m, fun he => j.property ((Fin.natAddEmb m).injective he)⟩
  · rintro ⟨hl, hr⟩
    funext j
    rcases j with ⟨j, hj⟩
    revert hj
    refine Fin.addCases ?_ ?_ j
    · intro a _
      exact congrFun hl a
    · intro b hb
      exact congrFun hr ⟨b, fun he => hb (congrArg (Fin.natAdd m) he)⟩

/-- Embedding one local unitary into the right contiguous subregister is a tensor lift. -/
theorem Register.unitaryAt_right {m n} (q : Fin n) (U : Matrix.unitaryGroup Bool ℂ) :
    Matrix.unitaryAt (q.natAdd m) U = Matrix.unitaryTransport (Register.splitAdd m n)
      (Matrix.unitaryTensor 1 (Matrix.unitaryAt q U)) := by
  apply Subtype.ext
  ext x y
  simp only [Matrix.unitaryTransport_apply, Matrix.unitaryTensor_apply, Matrix.unitaryAt_apply]
  change U.val (x (q.natAdd m)) (y (q.natAdd m)) *
      (if (fun j : {j : Fin (m+n) // j ≠ q.natAdd m} => x j.val) = (fun j => y j.val) then 1 else 0) =
    (if (fun j : Fin m => x (j.castAdd n)) = (fun j => y (j.castAdd n)) then 1 else 0) *
      (U.val (x (q.natAdd m)) (y (q.natAdd m)) *
        (if (fun j : {j : Fin n // j ≠ q} => x (j.val.natAdd m)) = (fun j => y (j.val.natAdd m)) then 1 else 0))
  simp only [right_complement]
  split_ifs <;> simp_all

private theorem splitAdd_cnot_left {m n} (c t : Fin m) (hct : c ≠ t)
    (x : Register (m+n)) :
    Register.splitAdd m n (Register.cnot (c.castAdd n) (t.castAdd n)
      (fun h => hct ((Fin.castAdd_injective m n) h)) x) =
      (Register.cnot c t hct ((Register.splitAdd m n) x).1, ((Register.splitAdd m n) x).2) := by
  apply Prod.ext
  · funext q
    simp [Register.cnot, Register.splitAdd_left, Function.update_apply]
  · funext q
    have hq : q.natAdd m ≠ t.castAdd n := by
      intro he
      have hv := congrArg Fin.val he
      simp only [Fin.val_natAdd, Fin.val_castAdd] at hv
      omega
    simp [Register.cnot, Register.splitAdd_right, hq]

private theorem splitAdd_cnot_right {m n} (c t : Fin n) (hct : c ≠ t)
    (x : Register (m+n)) :
    Register.splitAdd m n (Register.cnot (c.natAdd m) (t.natAdd m)
      (fun h => hct ((Fin.natAddEmb m).injective h)) x) =
      (((Register.splitAdd m n) x).1, Register.cnot c t hct ((Register.splitAdd m n) x).2) := by
  apply Prod.ext
  · funext q
    have hq : q.castAdd n ≠ t.natAdd m := by
      intro he
      have hv := congrArg Fin.val he
      simp only [Fin.val_natAdd, Fin.val_castAdd] at hv
      omega
    simp [Register.cnot, Register.splitAdd_left, hq]
  · funext q
    simp [Register.cnot, Register.splitAdd_right, Function.update_apply]

theorem Register.unitaryCnot_left {m n} (c t : Fin m) (hct : c ≠ t) :
    Matrix.unitaryPerm (Register.cnot (c.castAdd n) (t.castAdd n)
      (fun h => hct ((Fin.castAdd_injective m n) h))) =
      Matrix.unitaryTransport (Register.splitAdd m n)
        (Matrix.unitaryTensor (Matrix.unitaryPerm (Register.cnot c t hct)) 1) := by
  apply Subtype.ext
  ext x y
  have hp : Register.cnot (c.castAdd n) (t.castAdd n)
      (fun h => hct ((Fin.castAdd_injective m n) h)) x = y ↔
      (Register.cnot c t hct ((Register.splitAdd m n) x).1 = ((Register.splitAdd m n) y).1 ∧
        ((Register.splitAdd m n) x).2 = ((Register.splitAdd m n) y).2) := by
    constructor
    · intro h
      have he := congrArg (Register.splitAdd m n) h
      rw [splitAdd_cnot_left] at he
      have h1 := congrArg (fun p : Register m × Register n => p.1) he
      have h2 := congrArg (fun p : Register m × Register n => p.2) he
      exact ⟨h1, h2⟩
    · rintro ⟨hl, hr⟩
      apply (Register.splitAdd m n).injective
      rw [splitAdd_cnot_left]
      exact Prod.ext hl hr
  simp only [Matrix.unitaryTransport_apply, Matrix.unitaryTensor_apply, Matrix.unitaryPerm_apply]
  change (if Register.cnot (c.castAdd n) (t.castAdd n) (fun h => hct ((Fin.castAdd_injective m n) h)) x = y then (1 : ℂ) else 0) =
    (if Register.cnot c t hct ((Register.splitAdd m n) x).1 = ((Register.splitAdd m n) y).1 then 1 else 0) *
      (if ((Register.splitAdd m n) x).2 = ((Register.splitAdd m n) y).2 then 1 else 0)
  simp only [hp]
  split_ifs <;> simp_all

theorem Register.unitaryCnot_right {m n} (c t : Fin n) (hct : c ≠ t) :
    Matrix.unitaryPerm (Register.cnot (c.natAdd m) (t.natAdd m)
      (fun h => hct ((Fin.natAddEmb m).injective h))) =
      Matrix.unitaryTransport (Register.splitAdd m n)
        (Matrix.unitaryTensor 1 (Matrix.unitaryPerm (Register.cnot c t hct))) := by
  apply Subtype.ext
  ext x y
  have hp : Register.cnot (c.natAdd m) (t.natAdd m)
      (fun h => hct ((Fin.natAddEmb m).injective h)) x = y ↔
      (((Register.splitAdd m n) x).1 = ((Register.splitAdd m n) y).1 ∧
        Register.cnot c t hct ((Register.splitAdd m n) x).2 = ((Register.splitAdd m n) y).2) := by
    constructor
    · intro h
      have he := congrArg (Register.splitAdd m n) h
      rw [splitAdd_cnot_right] at he
      have h1 := congrArg (fun p : Register m × Register n => p.1) he
      have h2 := congrArg (fun p : Register m × Register n => p.2) he
      exact ⟨h1, h2⟩
    · rintro ⟨hl, hr⟩
      apply (Register.splitAdd m n).injective
      rw [splitAdd_cnot_right]
      exact Prod.ext hl hr
  simp only [Matrix.unitaryTransport_apply, Matrix.unitaryTensor_apply, Matrix.unitaryPerm_apply]
  change (if Register.cnot (c.natAdd m) (t.natAdd m) (fun h => hct ((Fin.natAddEmb m).injective h)) x = y then (1 : ℂ) else 0) =
    (if ((Register.splitAdd m n) x).1 = ((Register.splitAdd m n) y).1 then 1 else 0) *
      (if Register.cnot c t hct ((Register.splitAdd m n) x).2 = ((Register.splitAdd m n) y).2 then 1 else 0)
  simp only [hp]
  split_ifs <;> simp_all

theorem NativeGate.matrix_map_left {m} (n : Nat) (g : NativeGate m) :
    (g.map (Fin.castAddEmb n)).matrix = Matrix.unitaryTransport (Register.splitAdd m n)
      (Matrix.unitaryTensor g.matrix 1) := by
  cases g with
  | single q θ φ lam => exact Register.unitaryAt_left q _
  | cnot c t hct => exact Register.unitaryCnot_left c t hct

theorem NativeGate.matrix_map_right (m : Nat) {n} (g : NativeGate n) :
    (g.map (Fin.natAddEmb m)).matrix = Matrix.unitaryTransport (Register.splitAdd m n)
      (Matrix.unitaryTensor 1 g.matrix) := by
  cases g with
  | single q θ φ lam => exact Register.unitaryAt_right q _
  | cnot c t hct => exact Register.unitaryCnot_right c t hct

/-- Concrete operand embedding of an entire gate list preserves the left tensor factor. -/
theorem NativeCircuit.matrix_map_left {m} (n : Nat) (c : NativeCircuit m) :
    (map (Fin.castAddEmb n) c).matrix = Matrix.unitaryTransport (Register.splitAdd m n)
      (Matrix.unitaryTensor c.matrix 1) := by
  induction c with
  | nil => simp [Matrix.unitaryTensor_one]
  | cons g c ih =>
    rw [map_cons, matrix_cons, ih, NativeGate.matrix_map_left,
      ← Matrix.unitaryTransport_mul, ← Matrix.unitaryTensor_mul]
    simp

/-- Concrete operand embedding preserves the right tensor factor, including arbitrary spectators. -/
theorem NativeCircuit.matrix_map_right (m : Nat) {n} (c : NativeCircuit n) :
    (map (Fin.natAddEmb m) c).matrix = Matrix.unitaryTransport (Register.splitAdd m n)
      (Matrix.unitaryTensor 1 c.matrix) := by
  induction c with
  | nil => simp [Matrix.unitaryTensor_one]
  | cons g c ih =>
    rw [map_cons, matrix_cons, ih, NativeGate.matrix_map_right,
      ← Matrix.unitaryTransport_mul, ← Matrix.unitaryTensor_mul]
    simp

end SQIR
