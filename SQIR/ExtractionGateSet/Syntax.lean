/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.UnitaryOps.NativeControlAt
public import Mathlib.Data.List.Nodup
public import Mathlib.Data.List.OfFn

/-! # Arity-indexed extraction IR and lossless operand-list checking

Every constructor from the pinned ExtractionGateSet is retained. Source well-formedness concerns
operand-list arity only; register checking separately requires bounds and no repeated operands.
Real angle parameters are exact mathematical values, not a floating-point execution format.
-/

@[expose] public section
namespace SQIR.Extraction

inductive Gate : Nat → Type where
  | x : Gate 1
  | h : Gate 1
  | u1 (angle : ℝ) : Gate 1
  | u2 (phi lam : ℝ) : Gate 1
  | u3 (theta phi lam : ℝ) : Gate 1
  | cx : Gate 2
  | cu1 (angle : ℝ) : Gate 2
  | ch : Gate 2
  | swap : Gate 2
  | ccx : Gate 3
  | ccu1 (angle : ℝ) : Gate 3
  | cswap : Gate 3
  | c3x : Gate 4
  | c4x : Gate 5

inductive Source where
  | skip
  | seq (first second : Source)
  | app {arity : Nat} (gate : Gate arity) (operands : List Nat)

structure Operands (n arity : Nat) where
  values : List Nat
  length_eq : values.length = arity
  bounded : ∀ q ∈ values, q < n
  distinct : values.Nodup

/-- The original operand order, indexed by the gate's declared arity. -/
def Operands.at {n arity : Nat} (qs : Operands n arity) (i : Fin arity) : Fin n :=
  ⟨qs.values.get (Fin.cast qs.length_eq.symm i),
    qs.bounded _ (List.get_mem _ _)⟩

theorem Operands.at_injective {n arity : Nat} (qs : Operands n arity) :
    Function.Injective qs.at := by
  intro i j h
  have hi := qs.distinct.get_inj_iff.mp (congrArg Fin.val h)
  apply Fin.ext
  exact congrArg (fun z : Fin qs.values.length => z.val) hi

def Operands.embedding {n arity : Nat} (qs : Operands n arity) : Fin arity ↪ Fin n :=
  ⟨qs.at,qs.at_injective⟩

/-- Checking preserves the operand list literally, including the order of controls and targets. -/
def checkOperands (n arity : Nat) (qs : List Nat) : Option (Operands n arity) :=
  if hl : qs.length = arity then
    if hb : ∀ q ∈ qs, q < n then
      if hd : qs.Nodup then some ⟨qs,hl,hb,hd⟩ else none
    else none
  else none

@[simp] theorem checkOperands_isSome (n arity : Nat) (qs : List Nat) :
    (checkOperands n arity qs).isSome = true ↔
      qs.length = arity ∧ (∀ q ∈ qs, q < n) ∧ qs.Nodup := by
  simp only [checkOperands]
  split_ifs <;> simp_all

@[simp] theorem Operands.check_values {n arity : Nat} (qs : Operands n arity) :
    checkOperands n arity qs.values = some qs := by
  unfold checkOperands
  rw [dite_eq_left qs.length_eq,dite_eq_left qs.bounded,dite_eq_left qs.distinct]

theorem values_of_checkOperands {n arity : Nat} {raw : List Nat} {qs : Operands n arity}
    (h : checkOperands n arity raw = some qs) : qs.values = raw := by
  simp only [checkOperands] at h
  split at h
  next =>
    split at h
    next =>
      split at h
      next => cases h; rfl
      next => cases h
    next => cases h
  next => cases h

inductive Checked (n : Nat) where
  | skip
  | seq (first second : Checked n)
  | app {arity : Nat} (gate : Gate arity) (operands : Operands n arity)

def Source.WellFormed : Source → Prop
  | .skip => True
  | .seq first second => WellFormed first ∧ WellFormed second
  | .app (arity := k) _ qs => qs.length = k

def Source.WellTyped (n : Nat) : Source → Prop
  | .skip => True
  | .seq first second => WellTyped n first ∧ WellTyped n second
  | .app (arity := k) _ qs => qs.length = k ∧ (∀ q ∈ qs,q < n) ∧ qs.Nodup

@[instance_reducible] def Source.decWellFormed : (s : Source) → Decidable s.WellFormed
  | .skip => isTrue trivial
  | .seq a b =>
    letI := a.decWellFormed
    letI := b.decWellFormed
    inferInstanceAs (Decidable (a.WellFormed ∧ b.WellFormed))
  | .app (arity := k) _ qs => inferInstanceAs (Decidable (qs.length = k))
attribute [instance] Source.decWellFormed

@[instance_reducible] def Source.decWellTyped (n : Nat) : (s : Source) → Decidable (s.WellTyped n)
  | .skip => isTrue trivial
  | .seq a b =>
    letI := decWellTyped n a
    letI := decWellTyped n b
    inferInstanceAs (Decidable (a.WellTyped n ∧ b.WellTyped n))
  | .app (arity := k) _ qs =>
    inferInstanceAs (Decidable (qs.length = k ∧ (∀ q ∈ qs,q < n) ∧ qs.Nodup))
attribute [instance] Source.decWellTyped

theorem Source.wellFormed_of_wellTyped {n : Nat} {s : Source} (h : s.WellTyped n) :
    s.WellFormed := by
  induction s with
  | skip => trivial
  | seq _ _ ih jh => exact ⟨ih h.1,jh h.2⟩
  | app => exact h.1

def Source.check (n : Nat) : Source → Option (Checked n)
  | .skip => some .skip
  | .seq first second => do
      let first' ← first.check n
      let second' ← second.check n
      pure (.seq first' second')
  | .app gate qs => (checkOperands n _ qs).map (.app gate)

def Checked.erase {n : Nat} : Checked n → Source
  | .skip => .skip
  | .seq first second => .seq first.erase second.erase
  | .app gate qs => .app gate qs.values

@[simp] theorem Checked.check_erase {n : Nat} (c : Checked n) :
    c.erase.check n = some c := by
  induction c with
  | skip => rfl
  | seq first second ih jh => simp [erase,Source.check,ih,jh]
  | app gate qs => simp [erase,Source.check]

@[simp] theorem Source.check_isSome_iff (n : Nat) (s : Source) :
    (s.check n).isSome = true ↔ s.WellTyped n := by
  induction s with
  | skip => simp [check,WellTyped]
  | seq first second ih jh =>
    cases hf : first.check n <;> cases hs : second.check n <;>
      simp_all [check,WellTyped]
  | app gate qs => simp [check,WellTyped]

theorem Source.erase_of_check {n : Nat} {s : Source} {c : Checked n}
    (h : s.check n = some c) : c.erase = s := by
  induction s generalizing c with
  | skip =>
    simp only [check,Option.some.injEq] at h
    subst c
    rfl
  | seq first second ih jh =>
    cases hf : first.check n <;> cases hs : second.check n <;>
      simp [check,hf,hs] at h
    next first' second' =>
      subst c
      simp only [Checked.erase,ih hf,jh hs]
  | @app k gate raw =>
    cases ho : checkOperands n k raw with
    | none => simp [check,ho] at h
    | some qs =>
      simp [check,ho] at h
      subst c
      simp only [Checked.erase,values_of_checkOperands ho]

theorem Checked.erase_wellTyped {n : Nat} (c : Checked n) : c.erase.WellTyped n :=
  (Source.check_isSome_iff n c.erase).mp (by simp)

theorem Source.check_eq_some_iff {n : Nat} {s : Source} {c : Checked n} :
    s.check n = some c ↔ c.erase = s := by
  constructor
  · exact erase_of_check
  · intro h; rw [←h]; exact c.check_erase

/-- Unbounded source renaming preserves arity even when it aliases positions; checking detects that. -/
def Source.mapQubits (f : Nat → Nat) : Source → Source
  | .skip => .skip
  | .seq a b => .seq (a.mapQubits f) (b.mapQubits f)
  | .app gate qs => .app gate (qs.map f)

theorem Source.mapQubits_wellFormed (f : Nat → Nat) (s : Source) (h : s.WellFormed) :
    (s.mapQubits f).WellFormed := by
  induction s with
  | skip => trivial
  | seq _ _ ih jh => exact ⟨ih h.1,jh h.2⟩
  | app => simpa [mapQubits,WellFormed] using h

@[simp] theorem Source.mapQubits_id (s : Source) : s.mapQubits id = s := by
  induction s with
  | skip => rfl
  | seq _ _ ih jh => simp only [mapQubits,ih,jh]
  | app => simp [mapQubits]

theorem Source.mapQubits_comp (f g : Nat → Nat) (s : Source) :
    (s.mapQubits f).mapQubits g = s.mapQubits (g ∘ f) := by
  induction s with
  | skip => rfl
  | seq _ _ ih jh => simp only [mapQubits,ih,jh]
  | app => simp [mapQubits,List.map_map]

/-- Width extension preserves accepted operands without reinterpreting any instruction. -/
theorem Source.wellTyped_mono {m n : Nat} (s : Source) (hmn : m ≤ n)
    (h : s.WellTyped m) : s.WellTyped n := by
  induction s with
  | skip => trivial
  | seq _ _ ih jh => exact ⟨ih h.1,jh h.2⟩
  | app gate qs => exact ⟨h.1,fun q hq => lt_of_lt_of_le (h.2.1 q hq) hmn,h.2.2⟩

/-- Injective in-range coordinate maps preserve all checked-input obligations. -/
theorem Source.mapQubits_wellTyped {m n : Nat} (f : Nat → Nat)
    (hf : ∀ q < m,f q < n) (hi : Function.Injective f) (s : Source)
    (h : s.WellTyped m) : (s.mapQubits f).WellTyped n := by
  induction s with
  | skip => trivial
  | seq _ _ ih jh => exact ⟨ih h.1,jh h.2⟩
  | app gate qs =>
    refine ⟨by simpa [mapQubits,WellTyped] using h.1,?_,?_⟩
    · intro q hq
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
      exact hf r (h.2.1 r hr)
    · exact h.2.2.map hi

/-- Raw source freshness is membership of operand lists, not an equality test on real angles. -/
def Source.Fresh (q : Nat) : Source → Prop
  | .skip => True
  | .seq a b => a.Fresh q ∧ b.Fresh q
  | .app _ qs => q ∉ qs

theorem Source.mapQubits_fresh (f : Nat → Nat) (hi : Function.Injective f)
    (q : Nat) (s : Source) : (s.mapQubits f).Fresh (f q) ↔ s.Fresh q := by
  induction s with
  | skip => rfl
  | seq _ _ ih jh => simp only [mapQubits,Fresh,ih,jh]
  | app gate qs => simp [mapQubits,Fresh,hi.eq_iff]

end SQIR.Extraction
