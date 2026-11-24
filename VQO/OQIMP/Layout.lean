/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VQO.OQIMP.Arithmetic
public import VQO.OQASM.Layout

/-! # OQIMP allocation and initialization

The literal allocation helpers retain the source's two different global starts:
`genVMapG` starts at register 2, while `genVMapGL` starts at 3. The separately
named executable allocation starts both at 3 and reserves all three scratch
registers. Finite bounds and mode acceptance are checked by `Native`.
-/

@[expose] public section
namespace VQO.OQIMP

abbrev WireMap := (QVar × Nat) → Nat
abbrev Allocations := List ((QVar × Nat) × Nat)

def qdupdate {α : Type} (f : (QVar × Nat) → α) (key : QVar × Nat) (value : α) :
    (QVar × Nat) → α := fun other => if other = key then value else f other

@[simp] theorem qdupdate_same {α : Type} (f : (QVar × Nat) → α) (key) (value : α) :
    qdupdate f key value key = value := by simp [qdupdate]

@[simp] theorem qdupdate_other {α : Type} (f : (QVar × Nat) → α) (key other)
    (value : α) (h : other ≠ key) : qdupdate f key value other = f other := by
  simp [qdupdate, h]

def genVMapN (vmap : WireMap) (x : QVar) (start : Nat) : Nat → WireMap
  | 0 => vmap
  | n + 1 => qdupdate (genVMapN vmap x start n) (x, n) (start + n)

/-- Every generated array element receives its own register in the interval. -/
theorem genVMapN_at (vmap : WireMap) (x : QVar) (start n j : Nat) (h : j < n) :
    genVMapN vmap x start n (x, j) = start + j := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hj : j = n
    · subst j; simp [genVMapN]
    · simp [genVMapN, qdupdate, hj, ih (by omega)]

theorem genVMapN_injective (vmap : WireMap) (x : QVar) (start n : Nat)
    (j k : Fin n) (h : genVMapN vmap x start n (x, j) =
      genVMapN vmap x start n (x, k)) : j = k := by
  apply Fin.ext
  simpa only [genVMapN_at vmap x start n _ j.isLt,
    genVMapN_at vmap x start n _ k.isLt, Nat.add_left_cancel_iff] using h

theorem genVMapN_bounds (vmap : WireMap) (x : QVar) (start n j : Nat) (h : j < n) :
    start ≤ genVMapN vmap x start n (x, j) ∧
      genVMapN vmap x start n (x, j) < start + n := by
  rw [genVMapN_at vmap x start n j h]
  omega

def genVMapL : List (Ty × Nat) → WireMap → Nat → WireMap
  | [], vmap, _ => vmap
  | (t, x) :: rest, vmap, start =>
    if isQ t then genVMapL rest (genVMapN vmap (.l x) start (getTypeNum t))
      (start + getTypeNum t) else genVMapL rest vmap start

def genVMapNL (allocations : Allocations) (x : QVar) (start : Nat) : Nat → Allocations
  | 0 => allocations
  | n + 1 => ((x, n), start + n) :: genVMapNL allocations x start n

@[simp] theorem genVMapNL_length (allocations : Allocations) (x : QVar) (start n : Nat) :
    (genVMapNL allocations x start n).length = n + allocations.length := by
  induction n with
  | zero => simp [genVMapNL]
  | succ n ih => simp [genVMapNL, ih, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

def genVMapLL : List (Ty × Nat) → Allocations → Nat → Allocations × Nat
  | [], allocations, start => (allocations, start)
  | (t, x) :: rest, allocations, start =>
    if isQ t then genVMapLL rest (genVMapNL allocations (.l x) start (getTypeNum t))
      (start + getTypeNum t) else genVMapLL rest allocations start

def initCStoreN (store : CStore) (x : QVar) : Nat → CStore
  | 0 => store
  | n + 1 => FMap.add (x, n) (fun _ => false) (initCStoreN store x n)

theorem initCStoreN_find (store : CStore) (x : QVar) (n j : Nat) (hj : j < n) :
    FMap.find (x, j) (initCStoreN store x n) = some (fun _ => false) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : j = n
    · subst j; simp [initCStoreN]
    · simp only [initCStoreN]
      rw [FMap.find_add_of_ne _ _ _ _ (by simp [h])]
      exact ih (by omega)

def initCStore : CStore → List (Ty × Nat) → CStore
  | store, [] => store
  | store, (t, x) :: rest => initCStore (initCStoreN store (.l x) (getTypeNum t)) rest

def initEStoreN (store : EStore) (x : QVar) : Nat → EStore
  | 0 => store
  | n + 1 => FMap.add (x, n) [] (initEStoreN store x n)

theorem initEStoreN_find (store : EStore) (x : QVar) (n j : Nat) (hj : j < n) :
    FMap.find (x, j) (initEStoreN store x n) = some [] := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : j = n
    · subst j; simp [initEStoreN]
    · simp only [initEStoreN]
      rw [FMap.find_add_of_ne _ _ _ _ (by simp [h])]
      exact ih (by omega)

def initEStore : EStore → List (Ty × Nat) → EStore
  | store, [] => store
  | store, (t, x) :: rest => initEStore (initEStoreN store (.l x) (getTypeNum t)) rest

def genVMapGAux : List (Ty × Nat) → WireMap → Nat → WireMap × Nat
  | [], vmap, start => (vmap, start)
  | (t, x) :: rest, vmap, start =>
    genVMapGAux rest (genVMapN vmap (.g x) start (getTypeNum t)) (start + getTypeNum t)

def genVMapG (globals : List (Ty × Nat)) : WireMap × Nat :=
  genVMapGAux globals (fun _ => 0) 2

def temp : Nat := 0
def temp1 : Nat := 1
def stack : Nat := 2

def genVMapGLAux : List (Ty × Nat) → Allocations → Nat → Allocations
  | [], allocations, _ => allocations
  | (t, x) :: rest, allocations, start =>
    genVMapGLAux rest (genVMapNL allocations (.g x) start (getTypeNum t))
      (start + getTypeNum t)

def genVMapGL (globals : List (Ty × Nat)) : Allocations := genVMapGLAux globals [] 3

def initEStoreG : List (Ty × Nat) → EStore
  | [] => []
  | (t, x) :: rest => initEStoreN (initEStoreG rest) (.g x) (getTypeNum t)

/-- Consistent global allocation for the explicitly refined executable route. -/
def genVMapGExecutable (globals : List (Ty × Nat)) : WireMap × Nat :=
  genVMapGAux globals (fun _ => 0) 3

theorem executable_array_avoids_scratch (vmap : WireMap) (x : QVar)
    (start n j : Nat) (fresh : 3 ≤ start) (hj : j < n) :
    temp < genVMapN vmap x start n (x, j) ∧
    temp1 < genVMapN vmap x start n (x, j) ∧
    stack < genVMapN vmap x start n (x, j) := by
  rw [genVMapN_at vmap x start n j hj]
  simp only [temp, temp1, stack]
  omega

/-- Source extraction metadata: the two permutations are the identity. -/
structure SourceSlot where
  offset : Nat
  width : Nat
  deriving DecidableEq, Repr

abbrev SourceVars := Nat → SourceSlot

def genVarsVMapAux : Allocations → Nat → Nat → SourceVars × Nat
  | [], _, offset => (fun _ => ⟨0, 0⟩, offset)
  | (_, reg) :: rest, size, offset =>
    let (vars, next) := genVarsVMapAux rest size offset
    ((fun other => if other = reg then ⟨next, size⟩ else vars other), next + size)

/-- Literal source metadata; in particular it does not allocate `temp1`. -/
def genVarsVMap (allocations : Allocations) (size sn : Nat) : SourceVars × Nat :=
  let (vars, offset) := genVarsVMapAux allocations size 0
  ((fun reg => if reg = stack then ⟨offset + size, sn + 1⟩
      else if reg = temp then ⟨offset, size⟩ else vars reg), offset + size + (sn + 1))

def avsGen (size length : Nat) : Nat → Nat × Nat := fun x =>
  (x / size, if x / size < length + 1 then x % size else x - (x / size * (length + 1)))

/-- A finite schema reserves all three scratch registers and every named register.
Unoccupied names are retained as spectator registers; no gate operands are clamped. -/
def allocationRegisterCount (allocations : Allocations) : Nat :=
  allocations.foldl (fun count allocation => max count (allocation.2 + 1)) 3

private theorem allocationFold_ge (allocations : Allocations) (start : Nat) :
    start ≤ allocations.foldl (fun count allocation => max count (allocation.2 + 1)) start := by
  induction allocations generalizing start with
  | nil => exact Nat.le_refl _
  | cons entry rest ih =>
    exact (Nat.le_max_left _ _).trans (ih _)

theorem allocationRegisterCount_reserved (allocations : Allocations) :
    3 ≤ allocationRegisterCount allocations := allocationFold_ge allocations 3

private theorem allocationFold_member (allocations : Allocations) (entry : (QVar × Nat) × Nat)
    (h : entry ∈ allocations) (start : Nat) :
    entry.2 < allocations.foldl (fun count allocation => max count (allocation.2 + 1)) start := by
  induction allocations generalizing start with
  | nil => simp at h
  | cons head rest ih =>
    rcases List.mem_cons.mp h with h | h
    · subst head
      have hb := allocationFold_ge rest (max start (entry.2 + 1))
      have hm := Nat.le_max_right start (entry.2 + 1)
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (hm.trans hb)
    · exact ih h _

/-- Every allocation entry names a register within the actual finite schema. -/
theorem allocationRegisterCount_bound (allocations : Allocations) (entry : (QVar × Nat) × Nat)
    (h : entry ∈ allocations) : entry.2 < allocationRegisterCount allocations :=
  allocationFold_member allocations entry h 3

def allocationSizes (allocations : Allocations) (size sn : Nat) :
    Fin (allocationRegisterCount allocations) → Nat := fun reg =>
  if reg.val = stack then sn + 1 else size

end VQO.OQIMP
