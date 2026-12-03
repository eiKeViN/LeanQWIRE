/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TensorLean.Expr.Normalize
public import TensorLean.Expr.Delta
public import TensorLean.Tensor.Basic

/-!
# From symbolic expressions to tensors

Free variables are tagged input/output ports. This connects symbolic preservation theorems
to the supported tensor relation without requiring every value of the carrier to be selected.
-/

@[expose] public section

namespace TensorLean.Expr

variable {A R G : Type*} [DecidableEq A] [CommSemiring R] {n m p q : ℕ}

/-- Interpret tagged free ports as the corresponding ordered boundary values. -/
def boundaryValuation (v : Boundary A n) (w : Boundary A m) :
    Var (Fin n ⊕ Fin m) 0 → A
  | .free (.inl i) => v i
  | .free (.inr j) => w j
  | .bound i => Fin.elim0 i

/-- A closed-in-bound-variables expression denotes a tensor on its free boundary ports. -/
def toTensor (d : Domain A) (I : G → List A → List A → R)
    (e : Expr G (Fin n ⊕ Fin m) 0) : Tensor A R n m :=
  fun v w => e.eval d I (boundaryValuation v w)

/-- A universal expression equivalence specializes to pointwise tensor equality. -/
theorem toTensor_congr (d : Domain A) (I : G → List A → List A → R)
    {e f : Expr G (Fin n ⊕ Fin m) 0} (h : Equivalent d I e f) :
    toTensor d I e = toTensor d I f := by
  funext v w
  exact h _

/-- Flattening sums/products preserves the complete boundary tensor, including loop scalars. -/
theorem toTensor_normalize (d : Domain A) (I : G → List A → List A → R)
    (e : Expr G (Fin n ⊕ Fin m) 0) :
    toTensor d I e.normalize.toExpr = toTensor d I e :=
  toTensor_congr d I (normalize_correct d I e)

/-- Supported semantic preservation suffices for the tensor relation used by composition. -/
theorem toTensor_eqOn (d : Domain A) (I : G → List A → List A → R)
    {e f : Expr G (Fin n ⊕ Fin m) 0}
    (h : ∀ ρ, (∀ x, d.Supported (ρ x)) → e.eval d I ρ = f.eval d I ρ) :
    Tensor.EqOn d (toTensor d I e) (toTensor d I f) := by
  intro v w hv hw
  apply h
  intro x
  cases x with
  | free x =>
    cases x with
    | inl i => exact (d.supported_power n v).mp hv i
    | inr j => exact (d.supported_power m w).mp hw j
  | bound i => exact Fin.elim0 i

/-- Recursive delta/unit cleanup preserves a tensor even on raw domains with duplicates. -/
theorem toTensor_simplify (d : Domain A) (I : G → List A → List A → R)
    (e : Expr G (Fin n ⊕ Fin m) 0) :
    toTensor d I e.simplify = toTensor d I e := by
  apply toTensor_congr
  intro ρ
  exact eval_simplify d I e ρ

/-- Automatic constrained-binder elimination preserves supported tensor semantics. -/
theorem toTensor_simplifySupported (d : Domain A) (hd : d.WellFormed)
    (I : G → List A → List A → R) (e : Expr G (Fin n ⊕ Fin m) 0) :
    Tensor.EqOn d (toTensor d I e.simplifySupported) (toTensor d I e) :=
  toTensor_eqOn d I (fun ρ hρ => eval_simplifySupported d hd I e ρ hρ)

/-- Renaming tagged ports is simultaneous precomposition of the boundary valuations. -/
theorem toTensor_renameFree (d : Domain A) (I : G → List A → List A → R)
    (e : Expr G (Fin p ⊕ Fin q) 0) (f : Fin p → Fin n) (g : Fin q → Fin m) :
    toTensor d I (e.renameFree (Sum.map f g)) =
      fun v w => toTensor d I e (v ∘ f) (w ∘ g) := by
  funext v w
  unfold toTensor renameFree
  rw [eval_rename]
  congr 1
  funext x
  cases x with
  | free x => cases x <;> rfl
  | bound i => exact Fin.elim0 i

@[simp] theorem toTensor_mul (d : Domain A) (I : G → List A → List A → R)
    (e f : Expr G (Fin n ⊕ Fin m) 0) (v : Boundary A n) (w : Boundary A m) :
    toTensor d I (.mul e f) v w = toTensor d I e v w * toTensor d I f v w := rfl

@[simp] theorem toTensor_delta (d : Domain A) (I : G → List A → List A → R)
    (i : Fin n) (j : Fin m) (v : Boundary A n) (w : Boundary A m) :
    toTensor d I (.delta (.free (.inl i)) (.free (.inr j))) v w =
      if v i = w j then 1 else 0 := rfl

end TensorLean.Expr
