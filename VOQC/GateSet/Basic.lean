/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.ExtractionGateSet.Syntax
public import SQIR.ExtractionGateSet.Naturality
public import Mathlib.Data.List.FinRange

/-! # Arity-indexed gate bases and checked applications

The gate-set laws concern the actual emitted U3/CNOT instructions. Operand checking is shared
with SQIR's extraction frontend: arity, bounds and distinctness are checked before compilation.
-/

@[expose] public section
namespace VOQC
open SQIR

abbrev Operands := SQIR.Extraction.Operands

def Operands.map {m n k} (f : Fin m ↪ Fin n) (qs : Operands m k) : Operands n k where
  values := List.ofFn (fun i => (f (qs.at i)).val)
  length_eq := by simp
  bounded := by
    intro q hq
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hq
    exact (f (qs.at i)).isLt
  distinct := List.nodup_ofFn.mpr (fun i j he => qs.at_injective (f.injective (Fin.ext he)))

@[simp] theorem Operands.map_at {m n k} (f : Fin m ↪ Fin n) (qs : Operands m k) (i : Fin k) :
    (Operands.map f qs).at i = f (qs.at i) := by
  apply Fin.ext
  simp [Extraction.Operands.at,Operands.map]
  rfl

/-- A named application retains its constructor, ordered operands and their checked arity. -/
inductive Application (G : Nat → Type) (n : Nat) where
  | app {arity : Nat} (gate : G arity) (operands : Operands n arity)

abbrev GateList (G : Nat → Type) (n : Nat) := List (Application G n)

/-- An external application may have malformed operands; checking never changes their order. -/
inductive RawApplication (G : Nat → Type) where
  | app {arity : Nat} (gate : G arity) (operands : List Nat)

def RawApplication.WellTyped {G} (n : Nat) : RawApplication G → Prop
  | .app (arity := k) _ qs => qs.length = k ∧ (∀ q ∈ qs,q < n) ∧ qs.Nodup

def RawApplication.check {G} (n : Nat) : RawApplication G → Option (Application G n)
  | .app g qs => (Extraction.checkOperands n _ qs).map (.app g)

@[simp] theorem RawApplication.check_isSome {G} (n : Nat) (a : RawApplication G) :
    (a.check n).isSome = true ↔ a.WellTyped n := by
  cases a
  simp [check,WellTyped]

def Application.erase {G n} : Application G n → RawApplication G
  | .app g qs => .app g qs.values

@[simp] theorem Application.check_erase {G n} (a : Application G n) :
    a.erase.check n = some a := by cases a; simp [erase,RawApplication.check]

def Application.mapQubits {G m n} (f : Fin m ↪ Fin n) : Application G m → Application G n
  | .app g qs => .app g (Operands.map f qs)

def GateList.mapQubits {G m n} (f : Fin m ↪ Fin n) (c : GateList G m) : GateList G n :=
  List.map (Application.mapQubits f) c

def checkList {G} (n : Nat) : List (RawApplication G) → Option (GateList G n)
  | [] => some []
  | a :: tail => do
      let a' ← a.check n
      let tail' ← checkList n tail
      pure (a' :: tail')

def eraseList {G n} (c : GateList G n) : List (RawApplication G) := List.map Application.erase c

@[simp] theorem checkList_erase {G n} (c : GateList G n) : checkList n (eraseList c) = some c := by
  induction c with
  | nil => rfl
  | cons a tail ih =>
    simp only [eraseList] at ih
    simp [eraseList,checkList,Application.check_erase,ih]

theorem checkList_isSome {G} (n : Nat) (c : List (RawApplication G)) :
    (checkList n c).isSome = true ↔ ∀ a ∈ c,a.WellTyped n := by
  induction c with
  | nil => simp [checkList]
  | cons a tail ih =>
    have hi := RawApplication.check_isSome n a
    cases ha : a.check n <;> cases ht : checkList n tail <;>
      simp_all [checkList]

/-- A base translation must use only declared positions, and support sound constructor matching. -/
structure GateSet (G : Nat → Type) where
  lower : {n k : Nat} → G k → Operands n k → NativeCircuit n
  onlyUses : ∀ {n k} (g : G k) (qs : Operands n k) (q : Fin n),
    q.val ∉ qs.values → (lower g qs).Fresh q
  lower_map : ∀ {m n k} (f : Fin m ↪ Fin n) (g : G k) (qs : Operands m k),
    NativeCircuit.map f (lower g qs) = lower g (Operands.map f qs)
  matchGate : {k : Nat} → G k → G k → Bool
  matchGate_refl : ∀ {k} (g : G k),matchGate g g = true
  matchGate_sound : ∀ {n k} {g h : G k} (qs : Operands n k),
    matchGate g h = true → (lower g qs).matrix = (lower h qs).matrix

noncomputable def GateSet.lowerApp {G} (S : GateSet G) {n} :
    Application G n → NativeCircuit n
  | .app g qs => S.lower g qs

noncomputable def GateSet.lowerList {G} (S : GateSet G) {n} (c : GateList G n) :
    NativeCircuit n := c.flatMap S.lowerApp

noncomputable def GateSet.matrix {G} (S : GateSet G) {n} (c : GateList G n) :=
  (S.lowerList c).matrix

@[simp] theorem GateSet.lowerList_append {G} (S : GateSet G) {n}
    (a b : GateList G n) : S.lowerList (a ++ b) = S.lowerList a ++ S.lowerList b :=
  List.flatMap_append

@[simp] theorem GateSet.matrix_append {G} (S : GateSet G) {n}
    (a b : GateList G n) : S.matrix (a ++ b) = S.matrix b * S.matrix a := by
  simp only [matrix,lowerList_append,NativeCircuit.matrix_append]

theorem GateSet.lowerList_map {G} (S : GateSet G) {m n} (f : Fin m ↪ Fin n)
    (c : GateList G m) :
    NativeCircuit.map f (S.lowerList c) = S.lowerList (GateList.mapQubits f c) := by
  induction c with
  | nil => rfl
  | cons a tail ih =>
    cases a with
    | app g qs =>
      change NativeCircuit.map f (S.lower g qs ++ S.lowerList tail) =
        S.lower g (Operands.map f qs) ++ S.lowerList (GateList.mapQubits f tail)
      rw [NativeCircuit.map_append,S.lower_map,ih]

end VOQC
