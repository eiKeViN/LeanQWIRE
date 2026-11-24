/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VQO.OQIMP.Syntax

/-! # Finite OQIMP environments and history stores

The source's ordered finite maps are represented by finite association lists.
`add` removes old bindings, and lookup absence remains observable. No missing
binding is interpreted as zero. A history's head is the current value.
-/

@[expose] public section
namespace VQO.OQIMP

abbrev FMap (κ α : Type) := List (κ × α)

namespace FMap

def empty : FMap κ α := []

def find [DecidableEq κ] (key : κ) : FMap κ α → Option α
  | [] => none
  | (k, v) :: xs => if key = k then some v else find key xs

def erase [DecidableEq κ] (key : κ) : FMap κ α → FMap κ α
  | [] => []
  | (k, v) :: xs => if key = k then erase key xs else (k, v) :: erase key xs

def add [DecidableEq κ] (key : κ) (value : α) (map : FMap κ α) : FMap κ α :=
  (key, value) :: erase key map

@[simp] theorem find_empty [DecidableEq κ] (key : κ) :
    find key (empty : FMap κ α) = none := rfl

@[simp] theorem find_add [DecidableEq κ] (key : κ) (value : α) (map : FMap κ α) :
    find key (add key value map) = some value := by simp [add, find]

@[simp] theorem find_erase_self [DecidableEq κ] (key : κ) (map : FMap κ α) :
    find key (erase key map) = none := by
  induction map with
  | nil => rfl
  | cons entry xs ih =>
      rcases entry with ⟨k, v⟩
      by_cases h : key = k
      · subst k; simpa [erase, find] using ih
      · simp [erase, find, h, ih]

@[simp] theorem find_erase_of_ne [DecidableEq κ] (key other : κ) (map : FMap κ α)
    (h : key ≠ other) : find key (erase other map) = find key map := by
  induction map with
  | nil => rfl
  | cons entry xs ih =>
      rcases entry with ⟨k, v⟩
      by_cases ho : other = k
      · subst k; simp [erase, find, h, ih]
      · by_cases hk : key = k <;> simp [erase, find, ho, hk, ih]

@[simp] theorem find_add_of_ne [DecidableEq κ] (key other : κ) (value : α)
    (map : FMap κ α) (h : key ≠ other) :
    find key (add other value map) = find key map := by simp [add, find, h]

end FMap

abbrev BEnv := FMap QVar Ty
abbrev Store := FMap (QVar × Nat) (List Bits)
abbrev CStore := FMap (QVar × Nat) Bits

structure FunctionInfo where
  args : List (AType × BType × Nat)
  locals : List (Ty × Nat)
  body : QExp
  env : BEnv
  result : CFac

abbrev FEnv := FMap Nat FunctionInfo

def qupdate {α : Type} (f : QVar → α) (key : QVar) (value : α) : QVar → α :=
  fun other => if other = key then value else f other

@[simp] theorem qupdate_same {α : Type} (f : QVar → α) (key : QVar) (v : α) :
    qupdate f key v key = v := by simp [qupdate]

@[simp] theorem qupdate_other {α : Type} (f : QVar → α) (key other : QVar) (v : α)
    (h : other ≠ key) : qupdate f key v other = f other := by simp [qupdate, h]

def getTypeNum : Ty → Nat
  | .array _ _ n => n
  | .nor _ _ => 1

def getSize (size : Nat) (base : BType) : Nat := if base = .bl then 1 else size

def isQ : Ty → Bool
  | .array .q _ _ | .nor .q _ => true
  | _ => false

def isC : Ty → Bool
  | .array .c _ _ | .nor .c _ => true
  | _ => false

def getVar : CFac → Option QVar
  | .index x _ | .nor (.var x) => some x
  | .nor (.num _ _) => none

def getIndex : CFac → Option Factor
  | .index _ i => some i
  | .nor _ => none

def getCT : Ty → BType
  | .array _ b _ | .nor _ b => b

def initStoreN (store : Store) (x : QVar) : Nat → Store
  | 0 => store
  | n + 1 => FMap.add (x, n) [fun _ => false] (initStoreN store x n)

/-- Like the source, extra actual arguments are ignored after formals are exhausted. -/
def initStoreArgs (store : Store) : List (AType × BType × Nat) → List Bits → Option Store
  | [], _ => some store
  | (_, _, x) :: xs, v :: vs => initStoreArgs (FMap.add (.l x, 0) [v] store) xs vs
  | _ :: _, [] => none

def initStore (store : Store) : List (Ty × Nat) → Option Store
  | [] => some store
  | (t, x) :: xs =>
      if getTypeNum t = 0 then none else do
        let store' ← initStore store xs
        return initStoreN store' (.l x) (getTypeNum t)

def genSMapArgs : List (AType × BType × Nat) → (QVar → Nat) → (QVar → Nat)
  | [], smap => smap
  | (_, _, x) :: xs, smap => qupdate (genSMapArgs xs smap) (.l x) 1

def genSMapL : List (Ty × Nat) → (QVar → Nat) → (QVar → Nat)
  | [], smap => smap
  | (t, x) :: xs, smap => qupdate (genSMapL xs smap) (.l x) (getTypeNum t)

/-- Every declared array slot receives a real, nonempty history. -/
theorem initStoreN_find (store : Store) (x : QVar) (n i : Nat) (hi : i < n) :
    FMap.find (x, i) (initStoreN store x n) = some [fun _ => false] := by
  induction n with
  | zero => omega
  | succ n ih =>
      by_cases h : i = n
      · subst i; simp [initStoreN]
      · simp only [initStoreN]
        rw [FMap.find_add_of_ne _ _ _ _ (by simp [h])]
        exact ih (by omega)

theorem initStoreN_find_other (store : Store) (x y : QVar) (n i : Nat) (h : x ≠ y) :
    FMap.find (x, i) (initStoreN store y n) = FMap.find (x, i) store := by
  induction n with
  | zero => rfl
  | succ n ih => simp [initStoreN, FMap.find_add_of_ne, h, ih]

end VQO.OQIMP
