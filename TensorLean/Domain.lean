/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Selected finite summation domains

A `Domain A` enumerates selected values of an arbitrary carrier `A`. It need not enumerate
all of `A`, and its raw sum retains multiplicities. `WellFormed` is the additional
no-duplicates condition used by delta elimination. Domain choices are explicit data.
-/

@[expose] public section

open scoped BigOperators

namespace TensorLean

/-- A selected finite enumeration; its sum counts repeated entries repeatedly. -/
structure Domain (A : Type*) where
  /-- The values included in a sum, with their multiplicities. -/
  elements : List A

namespace Domain

variable {A B R : Type*}

/-- An enumeration without multiplicities. Completeness in the carrier is not required. -/
def WellFormed (d : Domain A) : Prop := d.elements.Nodup

/-- Values belonging to a selected domain. -/
def Supported (d : Domain A) (a : A) : Prop := a ∈ d.elements

/-- Sum over the selected enumeration, retaining its multiplicities. -/
def sum [AddMonoid R] (d : Domain A) (f : A → R) : R := (d.elements.map f).sum

/-- The underlying finite support, forgetting multiplicities. -/
def support [DecidableEq A] (d : Domain A) : Finset A := d.elements.toFinset

@[simp] theorem mem_support [DecidableEq A] (d : Domain A) (a : A) :
    a ∈ d.support ↔ d.Supported a := List.mem_toFinset

/-- Extensionality of a sum only requires agreement on its selected values. -/
theorem sum_congr [AddMonoid R] (d : Domain A) {f g : A → R}
    (h : ∀ a, d.Supported a → f a = g a) : d.sum f = d.sum g := by
  exact congrArg List.sum (List.map_congr_left h)

@[simp] theorem sum_zero [AddMonoid R] (d : Domain A) : d.sum (fun _ => (0 : R)) = 0 := by
  simp [sum]

theorem sum_add [AddCommMonoid R] (d : Domain A) (f g : A → R) :
    d.sum (fun a => f a + g a) = d.sum f + d.sum g := List.sum_map_add

theorem sum_mul [NonUnitalNonAssocSemiring R] (d : Domain A) (f : A → R) (r : R) :
    d.sum (fun a => f a * r) = d.sum f * r := List.sum_map_mul_right _ _ _

theorem mul_sum [NonUnitalNonAssocSemiring R] (d : Domain A) (r : R) (f : A → R) :
    d.sum (fun a => r * f a) = r * d.sum f := List.sum_map_mul_left _ _ _

/-- Finite sums commute even for raw enumerations with repeated values. -/
theorem sum_comm [AddCommMonoid R] (d : Domain A) (e : Domain B) (f : A → B → R) :
    d.sum (fun a => e.sum (f a)) = e.sum (fun b => d.sum (fun a => f a b)) := by
  rcases d with ⟨l⟩
  induction l with
  | nil => simp [sum]
  | cons a l ih =>
    change e.sum (f a) + (Domain.mk l).sum (fun a => e.sum (f a)) = _
    rw [ih, ← sum_add]
    rfl

/-- A well-formed raw sum agrees with the native finite-set sum. -/
theorem sum_eq_sum_support [DecidableEq A] [AddCommMonoid R] (d : Domain A)
    (h : d.WellFormed) (f : A → R) : d.sum f = ∑ a ∈ d.support, f a := by
  exact (List.sum_toFinset f h).symm

/-- Delta elimination needs both no duplicates and membership in the selected domain. -/
theorem sum_ite_eq [DecidableEq A] [AddCommMonoid R] (d : Domain A)
    (h : d.WellFormed) (a : A) (ha : d.Supported a) (f : A → R) :
    d.sum (fun b => if b = a then f b else 0) = f a := by
  rw [sum_eq_sum_support d h]
  have ha' : a ∈ d.support := (mem_support d a).mpr ha
  simp [ha']

/-- A constant summand is counted once per enumeration entry. -/
theorem sum_const [AddMonoid R] (d : Domain A) (r : R) :
    d.sum (fun _ => r) = d.elements.length • r := by
  simp [sum]

/-- The selected support is finite even when the carrier is infinite. -/
instance fintypeSupported [DecidableEq A] (d : Domain A) : Fintype {a // d.Supported a} :=
  Fintype.ofFinset (p := {a | d.Supported a}) d.support (fun a => d.mem_support a)

/-- A no-duplicates sum is the native sum over the finite supported subtype. -/
theorem sum_eq_sum_subtype [DecidableEq A] [AddCommMonoid R] (d : Domain A)
    (h : d.WellFormed) (f : A → R) :
    d.sum f = ∑ a : {a // d.Supported a}, f a := by
  rw [sum_eq_sum_support d h]
  exact Finset.sum_subtype d.support (fun a => d.mem_support a) f

/-- Finite boundary assignments, enumerated in coordinate order; raw multiplicities remain. -/
def power (d : Domain A) : (n : ℕ) → Domain (Fin n → A)
  | 0 => ⟨[Fin.elim0]⟩
  | n + 1 => ⟨d.elements.flatMap fun a => ((d.power n).elements.map (Fin.cons a))⟩

@[simp] theorem supported_power (d : Domain A) (n : ℕ) (v : Fin n → A) :
    (d.power n).Supported v ↔ ∀ i, d.Supported (v i) := by
  induction n with
  | zero => simp [power, Supported, Subsingleton.elim v Fin.elim0]
  | succ n ih =>
    constructor
    · intro hv
      obtain ⟨a, ha, hv⟩ := List.mem_flatMap.mp hv
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
      intro i
      refine Fin.cases ha (fun j => ?_) i
      exact (ih w).mp hw j
    · intro hv
      apply List.mem_flatMap.mpr
      refine ⟨v 0, hv 0, List.mem_map.mpr ?_⟩
      exact ⟨Fin.tail v, (ih _).mpr (fun i => hv i.succ), Fin.cons_self_tail v⟩

/-- No-duplicates is preserved by forming finite boundary assignments. -/
theorem wellFormed_power (d : Domain A) (h : d.WellFormed) (n : ℕ) :
    (d.power n).WellFormed := by
  induction n with
  | zero => simp [WellFormed, power]
  | succ n ih =>
    apply List.nodup_flatMap.mpr
    constructor
    · intro a _
      exact ih.map (fun v w hvw => (Fin.cons_inj.mp hvw).2)
    · apply List.Pairwise.imp (R := Ne) _ h
      intro a b hab
      apply List.disjoint_left.mpr
      intro v hv hw
      obtain ⟨x, _, hx⟩ := List.mem_map.mp hv
      obtain ⟨y, _, hy⟩ := List.mem_map.mp hw
      exact hab (Fin.cons_inj.mp (hx.trans hy.symm)).1

end Domain
end TensorLean
