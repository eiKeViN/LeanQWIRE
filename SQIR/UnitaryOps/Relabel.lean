/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.Syntax.Frontend
public import SQIR.UnitarySem.Basic
public import ForMathlib.LinearAlgebra.Matrix.LocalUnitaryRelabel
public import ForMathlib.LinearAlgebra.Matrix.UnitaryTransport

/-! # Executable wire relabeling with exact matrix equivariance

Relabeling rewrites the actual operands of every named gate. Its semantics is reindexing both
matrix coordinates, preserving phase parameters, bounds, CNOT separation and circuit order.
-/

@[expose] public section
namespace SQIR

def Gate.relabel {n} (e : Equiv.Perm (Fin n)) : Gate n → Gate n
  | .h q => .h (e q)
  | .x q => .x (e q)
  | .z q => .z (e q)
  | .phase a q => .phase a (e q)
  | .cx c t hct => .cx (e c) (e t) (fun h => hct (e.injective h))

@[simp] theorem Gate.relabel_one {n} (g : Gate n) : g.relabel 1 = g := by cases g <;> rfl

@[simp] theorem Gate.relabel_mul {n} (e f : Equiv.Perm (Fin n)) (g : Gate n) :
    (g.relabel f).relabel e = g.relabel (e * f) := by cases g <;> rfl

@[simp] theorem Gate.support_relabel {n} (e : Equiv.Perm (Fin n)) (g : Gate n) :
    (g.relabel e).support = g.support.image e := by cases g <;> simp [relabel, support]

/-- Fresh wires remain fresh under the same bijective renaming. -/
theorem Gate.fresh_relabel {n} (e : Equiv.Perm (Fin n)) (g : Gate n) (q : Fin n) :
    e q ∉ (g.relabel e).support ↔ q ∉ g.support := by
  simp [e.injective.eq_iff]

/-- The executable disjointness criterion is invariant under a shared bijective wire rename. -/
theorem Gate.disjoint_relabel {n} (e : Equiv.Perm (Fin n)) (g h : Gate n) :
    Disjoint (g.relabel e).support (h.relabel e).support ↔ Disjoint g.support h.support := by
  rw [support_relabel, support_relabel]
  exact Finset.disjoint_image e.injective

@[simp] theorem Gate.relabel_dagger {n} (e : Equiv.Perm (Fin n)) (g : Gate n) :
    g.dagger.relabel e = (g.relabel e).dagger := by cases g <;> rfl

theorem Register.cnot_relabel {n} (e : Equiv.Perm (Fin n)) (c t : Fin n) (hct : c ≠ t)
    (x : Register n) :
    (Register.relabel e).symm
      (Register.cnot (e c) (e t) (fun h => hct (e.injective h)) x) =
    Register.cnot c t hct ((Register.relabel e).symm x) := by
  funext q
  simp [Register.relabel, Register.cnot, Function.update_apply, e.injective.eq_iff]

/-- Naturality of every local unitary, independently of the named gate alphabet. -/
theorem Register.unitaryAt_relabel {n} (e : Equiv.Perm (Fin n)) (q : Fin n)
    (U : Matrix.unitaryGroup Bool ℂ) :
    Matrix.unitaryTransport (Register.relabel e).symm (Matrix.unitaryAt q U) =
      Matrix.unitaryAt (e q) U := by
  apply Subtype.ext
  ext x y
  exact (Matrix.unitaryAt_relabel_apply e q U x y).symm

/-- Renaming actual gate operands has exactly the expected precomposition matrix semantics. -/
theorem Gate.matrix_relabel {n} (e : Equiv.Perm (Fin n)) (g : Gate n) :
    (g.relabel e).matrix = Matrix.unitaryTransport (Register.relabel e).symm g.matrix := by
  apply Subtype.ext
  ext x y
  cases g with
  | h q | x q | z q | phase a q =>
    exact Matrix.unitaryAt_relabel_apply e q _ x y
  | cx c t hct =>
    simp only [relabel, matrix, Matrix.unitaryTransport_apply, Matrix.unitaryPerm_apply]
    have hp : (Register.cnot (e c) (e t) (fun h => hct (e.injective h))).symm x = y ↔
        (Register.cnot c t hct).symm ((Register.relabel e).symm x) =
          (Register.relabel e).symm y := by
      change Register.cnot (e c) (e t) (fun h => hct (e.injective h)) x = y ↔
        Register.cnot c t hct ((Register.relabel e).symm x) = (Register.relabel e).symm y
      rw [← Register.cnot_relabel]
      exact ((Register.relabel e).symm.injective.eq_iff).symm
    simp only [hp]

/-- The same naturality law for full-register CNOT permutation matrices. -/
theorem Register.unitaryCnot_relabel {n} (e : Equiv.Perm (Fin n)) (c t : Fin n)
    (hct : c ≠ t) :
    Matrix.unitaryTransport (Register.relabel e).symm
      (Matrix.unitaryPerm (Register.cnot c t hct)) =
      Matrix.unitaryPerm (Register.cnot (e c) (e t) (fun h => hct (e.injective h))) :=
  (Gate.matrix_relabel e (.cx c t hct)).symm

/-- Executable renaming of each gate; no wrapper constructor hides unchanged operands. -/
def Circuit.relabel {n} (e : Equiv.Perm (Fin n)) (c : Circuit n) : Circuit n :=
  c.map (Gate.relabel e)

@[simp] theorem Circuit.relabel_nil {n} (e : Equiv.Perm (Fin n)) :
    relabel e ([] : Circuit n) = [] := rfl
@[simp] theorem Circuit.relabel_cons {n} (e : Equiv.Perm (Fin n)) (g : Gate n) (c : Circuit n) :
    relabel e (g :: c) = g.relabel e :: c.relabel e := rfl
@[simp] theorem Circuit.length_relabel {n} (e : Equiv.Perm (Fin n)) (c : Circuit n) :
    (c.relabel e).length = c.length := List.length_map _

@[simp] theorem Circuit.relabel_one {n} (c : Circuit n) : c.relabel 1 = c := by
  induction c with
  | nil => rfl
  | cons g c ih => simp [ih]

@[simp] theorem Circuit.relabel_mul {n} (e f : Equiv.Perm (Fin n)) (c : Circuit n) :
    (c.relabel f).relabel e = c.relabel (e * f) := by
  simp [relabel, List.map_map, Function.comp_def]

@[simp] theorem Circuit.relabel_dagger {n} (e : Equiv.Perm (Fin n)) (c : Circuit n) :
    c.dagger.relabel e = (c.relabel e).dagger := by
  simp [relabel, dagger, List.map_reverse, List.map_map, Function.comp_def]

/-- All positions mentioned by the concrete instruction sequence. -/
def Circuit.support {n} : Circuit n → Finset (Fin n)
  | [] => ∅
  | g :: c => g.support ∪ Circuit.support c

@[simp] theorem Circuit.support_relabel {n} (e : Equiv.Perm (Fin n)) (c : Circuit n) :
    (c.relabel e).support = c.support.image e := by
  induction c with
  | nil => simp [support]
  | cons g c ih => simp [support, ih, Finset.image_union]

theorem Circuit.fresh_relabel {n} (e : Equiv.Perm (Fin n)) (c : Circuit n) (q : Fin n) :
    e q ∉ (c.relabel e).support ↔ q ∉ c.support := by
  simp [e.injective.eq_iff]

@[simp] theorem Circuit.relabel_append {n} (e : Equiv.Perm (Fin n)) (c d : Circuit n) :
    (c ++ d).relabel e = c.relabel e ++ d.relabel e := by simp [relabel]

/-- Every circuit's exact matrix is equivariant under the actual wire renaming operation. -/
theorem Circuit.matrix_relabel {n} (e : Equiv.Perm (Fin n)) (c : Circuit n) :
    (c.relabel e).matrix = Matrix.unitaryTransport (Register.relabel e).symm c.matrix := by
  induction c with
  | nil => simp
  | cons g c ih => simp only [relabel_cons, matrix_cons, Gate.matrix_relabel, ih,
      Matrix.unitaryTransport_mul]

/-- The checker accepts the resulting ordinary instruction list with all phases unchanged. -/
theorem Circuit.check_relabel {n} (e : Equiv.Perm (Fin n)) (c : Circuit n) :
    RawCircuit.check n (c.relabel e).erase = some (c.relabel e) := (c.relabel e).check_erase

end SQIR
