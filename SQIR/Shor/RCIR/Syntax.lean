/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.Syntax.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Data.Finset.Image

/-! # Finite-wire reversible Boolean circuits

Source correspondence: `examples/shor/RCIR.v`. Bounds are intrinsic in `Fin n`;
the separate validity proposition enforces the source's fresh-control condition.
No arbitrary Boolean permutation is an instruction.
-/

@[expose] public section
namespace SQIR.Shor.Reversible

/-- Classical reversible syntax with existing-wire coherent controls. -/
inductive Circuit (n : Nat) where
  | skip
  | x (q : Fin n)
  | swap (a b : Fin n)
  | controlled (q : Fin n) (body : Circuit n)
  | seq (first second : Circuit n)
  deriving DecidableEq, Repr

namespace Circuit

/-- All read or written coordinates, including an untouched control wire. -/
def support {n : Nat} : Circuit n → Finset (Fin n)
  | .skip => ∅
  | .x q => {q}
  | .swap a b => {a,b}
  | .controlled q p => insert q p.support
  | .seq p q => p.support ∪ q.support

/-- Only fresh controls are admissible; duplicate swap operands simply denote identity. -/
def Valid {n : Nat} : Circuit n → Prop
  | .skip | .x _ | .swap _ _ => True
  | .controlled q p => q ∉ p.support ∧ p.Valid
  | .seq p q => p.Valid ∧ q.Valid

def decidableValid {n : Nat} : (p : Circuit n) → Decidable p.Valid
  | .skip | .x _ | .swap _ _ => isTrue trivial
  | .controlled _q p => @instDecidableAnd _ _ (inferInstance) (decidableValid p)
  | .seq p q => @instDecidableAnd _ _ (decidableValid p) (decidableValid q)

instance {n : Nat} (p : Circuit n) : Decidable p.Valid := decidableValid p

/-- Executable Boolean semantics, in left-to-right execution order. -/
def eval {n : Nat} : Circuit n → Register n → Register n
  | .skip, input => input
  | .x q, input => Function.update input q (!(input q))
  | .swap a b, input => fun q => if q=a then input b else if q=b then input a else input q
  | .controlled q p, input => if input q then p.eval input else input
  | .seq p q, input => q.eval (p.eval input)

@[simp] theorem eval_swap_same {n : Nat} (a : Fin n) (input : Register n) :
    (Circuit.swap a a).eval input = input := by
  funext q
  by_cases hq : q=a <;> simp [eval, hq]

/-- Source CNOT and Toffoli are syntax abbreviations, not new semantic primitives. -/
def cnot {n : Nat} (c t : Fin n) : Circuit n := .controlled c (.x t)
def toffoli {n : Nat} (a b t : Fin n) : Circuit n := .controlled a (cnot b t)

@[simp] theorem valid_cnot {n : Nat} (c t : Fin n) :
    (cnot c t).Valid ↔ c ≠ t := by simp [cnot, Valid, support]

@[simp] theorem valid_toffoli {n : Nat} (a b t : Fin n) :
    (toffoli a b t).Valid ↔ a ≠ b ∧ a ≠ t ∧ b ≠ t := by
  simp [toffoli, cnot, Valid, support, and_assoc]

/-- An untouched coordinate retains its actual Boolean value. -/
theorem eval_fresh {n : Nat} (p : Circuit n) (x : Register n) (q : Fin n)
    (hq : q ∉ p.support) : p.eval x q = x q := by
  induction p generalizing x with
  | skip => rfl
  | x t => simp only [eval, Function.update_of_ne (by simpa [support] using hq)]
  | swap a b =>
    simp only [support, Finset.mem_insert, Finset.mem_singleton, not_or] at hq
    simp [eval, hq.1, hq.2]
  | controlled c p ih =>
    have hp : q ∉ p.support := fun h => hq (Finset.mem_insert_of_mem h)
    cases hc : x c <;> simp [eval, hc, ih x hp]
  | seq p r ihp ihr =>
    simp only [support, Finset.mem_union, not_or] at hq
    exact (ihr (p.eval x) hq.2).trans (ihp x hq.1)

theorem eval_cnot {n : Nat} (c t : Fin n) (_hct : c ≠ t) (x : Register n) :
    (cnot c t).eval x = Function.update x t (x t ^^ x c) := by
  cases hc : x c <;> simp [cnot, eval, hc]

/-- Untouched coordinates can be changed before or after execution. This is the
frame rule needed for compute-copy-uncompute with a separate output flag. -/
theorem eval_update_fresh {n : Nat} (p : Circuit n) (x : Register n) (q : Fin n)
    (b : Bool) (hq : q ∉ p.support) :
    p.eval (Function.update x q b) = Function.update (p.eval x) q b := by
  induction p generalizing x with
  | skip => rfl
  | x t =>
    have hqt : q ≠ t := by simpa [support] using hq
    simp only [eval, Function.update_of_ne hqt.symm]
    exact (Function.update_comm hqt.symm (!(x t)) b x).symm
  | swap a c =>
    have hqa : q ≠ a := fun h => hq (by simp [support, h])
    have hqc : q ≠ c := fun h => hq (by simp [support, h])
    funext t
    by_cases hta : t=a <;> by_cases htc : t=c <;> by_cases htq : t=q <;>
      simp_all [eval, Function.update_apply, hqa.symm, hqc.symm]
  | controlled c p ih =>
    have hqc : q ≠ c := fun h => hq (by simp [support, h])
    have hp : q ∉ p.support := fun h => hq (Finset.mem_insert_of_mem h)
    cases hc : x c <;> simp [eval, hc, Function.update_of_ne hqc.symm, ih x hp]
  | seq p r ihp ihr =>
    have hs : q ∉ p.support ∧ q ∉ r.support := by simpa [support] using hq
    simp only [eval, ihp x hs.1, ihr (p.eval x) hs.2]

/-- Structural inverse reverses execution and retains local gates. -/
def inverse {n : Nat} : Circuit n → Circuit n
  | .skip => .skip
  | .x q => .x q
  | .swap a b => .swap a b
  | .controlled q p => .controlled q p.inverse
  | .seq p q => .seq q.inverse p.inverse

@[simp] theorem inverse_inverse {n : Nat} (p : Circuit n) : p.inverse.inverse = p := by
  induction p <;> simp [inverse, *]

@[simp] theorem support_inverse {n : Nat} (p : Circuit n) : p.inverse.support = p.support := by
  induction p <;> simp [inverse, support, *, Finset.union_comm]

@[simp] theorem valid_inverse {n : Nat} (p : Circuit n) : p.inverse.Valid ↔ p.Valid := by
  induction p <;> simp [inverse, Valid, *, and_comm]

/-- Exact compute/uncompute on every input, including dirty spectator coordinates. -/
theorem eval_inverse {n : Nat} (p : Circuit n) (hp : p.Valid) (x : Register n) :
    p.inverse.eval (p.eval x) = x := by
  induction p generalizing x with
  | skip => rfl
  | x t =>
    funext q
    by_cases hq : q=t
    · subst q; simp [eval, inverse]
    · simp [eval, inverse, Function.update_of_ne hq]
  | swap a b =>
    funext q
    by_cases ha : q=a <;> by_cases hb : q=b <;> simp_all [eval, inverse]
  | controlled c p ih =>
    have hc := eval_fresh p x c hp.1
    cases hx : x c <;> simp [eval, inverse, hx, hc, ih hp.2 x]
  | seq p q ihp ihq =>
    exact (congrArg p.inverse.eval (ihq hp.2 (p.eval x))).trans (ihp hp.1 x)

theorem inverse_eval {n : Nat} (p : Circuit n) (hp : p.Valid) (x : Register n) :
    p.eval (p.inverse.eval x) = x := by
  simpa only [inverse_inverse] using eval_inverse p.inverse ((valid_inverse p).mpr hp) x

/-- Copy one computed bit to a separate flag and uncompute every temporary bit. -/
theorem compute_copy_uncompute {n : Nat} (p : Circuit n) (hp : p.Valid)
    (source flag : Fin n) (hflag : flag ∉ p.support) (hsf : source ≠ flag)
    (x : Register n) :
    (Circuit.seq p (.seq (cnot source flag) p.inverse)).eval x =
      Function.update x flag (x flag ^^ p.eval x source) := by
  simp only [eval, eval_cnot source flag hsf]
  rw [eval_update_fresh p.inverse _ flag _ (by simpa using hflag),
    eval_inverse p hp x, eval_fresh p x flag hflag]

/-- The permutation is derived from the syntactic circuit and its structural inverse. -/
def equiv {n : Nat} (p : Circuit n) (hp : p.Valid) : Equiv.Perm (Register n) where
  toFun := p.eval
  invFun := p.inverse.eval
  left_inv := eval_inverse p hp
  right_inv := inverse_eval p hp

/-- Apply an explicit wire map, retaining the source's gate structure. -/
def map {n m : Nat} (f : Fin n → Fin m) : Circuit n → Circuit m
  | .skip => .skip
  | .x q => .x (f q)
  | .swap a b => .swap (f a) (f b)
  | .controlled q p => .controlled (f q) (p.map f)
  | .seq p q => .seq (p.map f) (q.map f)

@[simp] theorem support_map {n m : Nat} (f : Fin n → Fin m) (p : Circuit n) :
    (p.map f).support = p.support.image f := by
  induction p <;> simp [map, support, *, Finset.image_union]

theorem valid_map {n m : Nat} (f : Fin n → Fin m) (hf : Function.Injective f)
    (p : Circuit n) (hp : p.Valid) : (p.map f).Valid := by
  induction p with
  | skip => trivial
  | x => trivial
  | swap => trivial
  | controlled c p ih =>
    refine ⟨?_, ih hp.2⟩
    simpa only [support_map, Finset.mem_image, hf.eq_iff, exists_eq_right] using hp.1
  | seq p q ihp ihq => exact ⟨ihp hp.1, ihq hp.2⟩

/-- Restricting mapped execution to its actual wire image recovers the original execution. -/
theorem eval_map {n m : Nat} (f : Fin n → Fin m) (hf : Function.Injective f)
    (p : Circuit n) (x : Register m) :
    (p.map f).eval x ∘ f = p.eval (x ∘ f) := by
  induction p generalizing x with
  | skip => rfl
  | x t => funext q; simp [map, eval, Function.comp_apply, Function.update_apply, hf.eq_iff]
  | swap a b => funext q; simp [map, eval, Function.comp_apply, hf.eq_iff]
  | controlled c p ih =>
    cases hx : x (f c) <;> simp [map, eval, Function.comp_apply, hx, ih]
  | seq p q ihp ihq =>
    change (q.map f).eval ((p.map f).eval x) ∘ f = q.eval (p.eval (x ∘ f))
    rw [ihq, ihp]

/-- Every coordinate outside the mapped support is an untouched spectator. -/
theorem eval_map_fresh {n m : Nat} (f : Fin n → Fin m) (p : Circuit n)
    (x : Register m) (q : Fin m) (hq : q ∉ p.support.image f) :
    (p.map f).eval x q = x q :=
  eval_fresh (p.map f) x q (by simpa only [support_map] using hq)

end Circuit
end SQIR.Shor.Reversible
