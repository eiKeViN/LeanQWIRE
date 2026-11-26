/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Finset.Basic
public import Mathlib.Logic.Function.Basic

/-! # Classical stores and predicates for measured Heisenberg programs

Stores expose partial Boolean lookup, represented as a total function into `Option Bool`.
Both `reg i true` and `reg i false` are false when register `i` is absent, as in the source.
No finite-support invariant is needed by these clients; writes still affect one register only.
-/

@[expose] public section

namespace HeisenbergLogic.Measurement

/-- The observable partial lookup interface of a classical register store. -/
abbrev Store := Nat → Option Bool

namespace Store

/-- The store in which no register has been written. -/
def empty : Store := fun _ => none

/-- Writing a measurement result makes that register present. -/
def write (s : Store) (i : Nat) (b : Bool) : Store := Function.update s i (some b)

@[simp] theorem empty_apply (i : Nat) : empty i = none := rfl

@[simp] theorem write_self (s : Store) (i : Nat) (b : Bool) :
    write s i b i = some b := by simp [write]

@[simp] theorem write_apply_ne (s : Store) (i j : Nat) (b : Bool) (h : j ≠ i) :
    write s i b j = s j := by simp [write, h]

@[simp] theorem write_write (s : Store) (i : Nat) (a b : Bool) :
    write (write s i a) i b = write s i b := by simp [write]

end Store

/-- Source-style finite Boolean conditions over partial register lookup. -/
inductive ClassicalPred where
  | truth
  | falsity
  | reg (i : Nat) (value : Bool)
  | conj (left right : ClassicalPred)
  | disj (left right : ClassicalPred)
  | neg (body : ClassicalPred)
  deriving DecidableEq, Repr

namespace ClassicalPred

/-- Evaluate a condition; a register equality is false when that register is absent. -/
def eval : ClassicalPred → Store → Bool
  | .truth, _ => true
  | .falsity, _ => false
  | .reg i b, s => match s i with | none => false | some v => decide (v = b)
  | .conj a b, s => a.eval s && b.eval s
  | .disj a b, s => a.eval s || b.eval s
  | .neg a, s => !(a.eval s)

/-- The finite register support on which a condition can depend. -/
def support : ClassicalPred → Finset Nat
  | .truth | .falsity => ∅
  | .reg i _ => {i}
  | .conj a b | .disj a b => a.support ∪ b.support
  | .neg a => a.support

@[simp] theorem eval_truth (s : Store) : truth.eval s = true := rfl
@[simp] theorem eval_falsity (s : Store) : falsity.eval s = false := rfl
@[simp] theorem eval_conj (a b : ClassicalPred) (s : Store) :
    (conj a b).eval s = (a.eval s && b.eval s) := rfl
@[simp] theorem eval_disj (a b : ClassicalPred) (s : Store) :
    (disj a b).eval s = (a.eval s || b.eval s) := rfl
@[simp] theorem eval_neg (a : ClassicalPred) (s : Store) :
    (neg a).eval s = !(a.eval s) := rfl

@[simp] theorem eval_reg_absent (s : Store) (i : Nat) (b : Bool) (h : s i = none) :
    (reg i b).eval s = false := by simp [eval, h]

@[simp] theorem eval_reg_write (s : Store) (i : Nat) (a b : Bool) :
    (reg i a).eval (s.write i b) = decide (b = a) := by simp [eval]

/-- Agreement on a condition's actual support suffices for equal evaluation. -/
theorem eval_eq_of_agree (p : ClassicalPred) (s t : Store)
    (h : ∀ i ∈ p.support, s i = t i) : p.eval s = p.eval t := by
  induction p with
  | truth => rfl
  | falsity => rfl
  | reg i b => simp only [support, Finset.mem_singleton] at h; simp [eval, h i rfl]
  | conj a b iha ihb =>
      rw [eval_conj, eval_conj,
        iha (fun i hi => h i (Finset.mem_union_left _ hi)),
        ihb (fun i hi => h i (Finset.mem_union_right _ hi))]
  | disj a b iha ihb =>
      rw [eval_disj, eval_disj,
        iha (fun i hi => h i (Finset.mem_union_left _ hi)),
        ihb (fun i hi => h i (Finset.mem_union_right _ hi))]
  | neg a iha => rw [eval_neg, eval_neg, iha h]

/-- Writing outside a condition's support preserves its evaluation exactly. -/
theorem eval_write_of_not_mem (p : ClassicalPred) (s : Store) (i : Nat) (b : Bool)
    (h : i ∉ p.support) : p.eval (s.write i b) = p.eval s := by
  apply eval_eq_of_agree
  intro j hj
  exact Store.write_apply_ne s i j b (fun hji => h (hji ▸ hj))

end ClassicalPred
end HeisenbergLogic.Measurement
