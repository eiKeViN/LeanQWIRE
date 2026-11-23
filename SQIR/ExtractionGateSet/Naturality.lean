/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.UnitaryOps.NativeControlAt
public import SQIR.UnitaryOps.NativeEmbedding

/-! # Exact operand-map naturality of native coherent-control extraction -/

@[expose] public section
namespace SQIR

@[simp] theorem NativeGate.fresh_map {m n : Nat} (f : Fin m ↪ Fin n)
    (q : Fin m) (g : NativeGate m) :
    (g.map f).Fresh (f q) ↔ g.Fresh q := by
  cases g <;> simp [map,Fresh,support,f.injective.eq_iff]

@[simp] theorem NativeCircuit.fresh_map {m n : Nat} (f : Fin m ↪ Fin n)
    (q : Fin m) (c : NativeCircuit m) :
    (NativeCircuit.map f c).Fresh (f q) ↔ c.Fresh q := by
  induction c with
  | nil => simp
  | cons g tail ih => simp only [map_cons,fresh_cons,NativeGate.fresh_map,ih]

/-- Coordinate maps commute with the actual six- and fifteen-gate synthesis lists. -/
theorem NativeGate.controlAt_map {m n : Nat} (f : Fin m ↪ Fin n) (q : Fin m)
    (g : NativeGate m) (hq : g.Fresh q) :
    NativeCircuit.map f (g.controlAt q hq) =
      (g.map f).controlAt (f q) ((fresh_map f q g).mpr hq) := by
  cases g <;> rfl

@[simp] theorem NativeCircuit.map_append {m n : Nat} (f : Fin m ↪ Fin n)
    (a b : NativeCircuit m) : NativeCircuit.map f (a ++ b) =
      NativeCircuit.map f a ++ NativeCircuit.map f b := List.map_append

/-- Whole-program control and arbitrary injective operand mapping commute syntactically. -/
theorem NativeCircuit.controlAt_map {m n : Nat} (f : Fin m ↪ Fin n) (q : Fin m)
    (c : NativeCircuit m) (hq : c.Fresh q) :
    NativeCircuit.map f (c.controlAt q hq) =
      (NativeCircuit.map f c).controlAt (f q) ((fresh_map f q c).mpr hq) := by
  induction c with
  | nil => rfl
  | cons g tail ih =>
    simp only [NativeCircuit.map_cons,controlAt,NativeCircuit.map_append,
      NativeGate.controlAt_map,ih]

end SQIR
