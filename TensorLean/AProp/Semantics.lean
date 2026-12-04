/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TensorLean.AProp.Syntax
public import TensorLean.Tensor.Basic
public import Mathlib.Data.List.OfFn

/-!
# Direct APROP tensor interpretation

Sequential syntax uses selected-domain tensor contraction in written left-to-right order.
Its raw enumeration multiplicities are retained. Generator interpretations receive ordered
port values and may choose different values at different arities of the same label.
-/

@[expose] public section

namespace TensorLean.AProp

variable {G H A R : Type*} {n m : ℕ} [DecidableEq A] [Semiring R]

/-- Interpret each typed constructor using the native selected-domain tensor operations. -/
def eval (d : Domain A) (I : G → List A → List A → R) :
    {n m : ℕ} → AProp G n m → Tensor A R n m
  | _, _, .identity n => Tensor.identity n
  | _, _, .swap n m => Tensor.swap n m
  | _, _, .cup n => Tensor.cup n
  | _, _, .cap n => Tensor.cap n
  | _, _, .compose t s => Tensor.compose d (eval d I t) (eval d I s)
  | _, _, .stack t s => Tensor.stack (eval d I t) (eval d I s)
  | _, _, .generator g _ _ => fun v w => I g (List.ofFn v) (List.ofFn w)
  | _, _, .permutation ports => Tensor.permutation ports

@[simp] theorem eval_identity (d : Domain A) (I : G → List A → List A → R) (n : ℕ) :
    eval d I (.identity n) = Tensor.identity n := rfl

@[simp] theorem eval_swap (d : Domain A) (I : G → List A → List A → R) (n m : ℕ) :
    eval d I (.swap n m) = Tensor.swap n m := rfl

@[simp] theorem eval_cup (d : Domain A) (I : G → List A → List A → R) (n : ℕ) :
    eval d I (.cup n) = Tensor.cup n := rfl

@[simp] theorem eval_cap (d : Domain A) (I : G → List A → List A → R) (n : ℕ) :
    eval d I (.cap n) = Tensor.cap n := rfl

@[simp] theorem eval_compose (d : Domain A) (I : G → List A → List A → R)
    {k : ℕ} (t : AProp G n m) (s : AProp G m k) :
    eval d I (.compose t s) = Tensor.compose d (eval d I t) (eval d I s) := rfl

@[simp] theorem eval_stack (d : Domain A) (I : G → List A → List A → R)
    {p q : ℕ} (t : AProp G n m) (s : AProp G p q) :
    eval d I (.stack t s) = Tensor.stack (eval d I t) (eval d I s) := rfl

@[simp] theorem eval_generator (d : Domain A) (I : G → List A → List A → R)
    (g : G) (n m : ℕ) :
    eval d I (.generator g n m) = fun v w => I g (List.ofFn v) (List.ofFn w) := rfl

@[simp] theorem eval_permutation (d : Domain A) (I : G → List A → List A → R)
    (ports : Fin n ≃ Fin m) : eval d I (.permutation ports) = Tensor.permutation ports := rfl

/-- Relabelling syntax precomposes its interpretation, on every raw boundary assignment. -/
@[simp] theorem eval_mapLabels (d : Domain A) (I : H → List A → List A → R)
    (f : G → H) (t : AProp G n m) :
    eval d I (t.mapLabels f) = eval d (fun g => I (f g)) t := by
  induction t <;> simp_all [mapLabels, eval]; rfl

/-- Arity transport reindexes the external boundary arguments by the same equalities. -/
theorem eval_cast (d : Domain A) (I : G → List A → List A → R)
    {n' m' : ℕ} (t : AProp G n m) (hn : n = n') (hm : m = m') :
    eval d I (t.cast hn hm) =
      fun v w => eval d I t (v ∘ Fin.cast hn) (w ∘ Fin.cast hm) := by
  subst n'; subst m'; rfl

/-- Equality observed on selected external boundary values. -/
def SemanticEq (d : Domain A) (I : G → List A → List A → R)
    (t s : AProp G n m) : Prop := Tensor.EqOn d (eval d I t) (eval d I s)

theorem SemanticEq.refl (d : Domain A) (I : G → List A → List A → R) (t : AProp G n m) :
    SemanticEq d I t t := Tensor.EqOn.refl d _

theorem SemanticEq.symm {d : Domain A} {I : G → List A → List A → R}
    {t s : AProp G n m} (h : SemanticEq d I t s) : SemanticEq d I s t :=
  Tensor.EqOn.symm h

theorem SemanticEq.trans {d : Domain A} {I : G → List A → List A → R}
    {t s u : AProp G n m} (hts : SemanticEq d I t s) (hsu : SemanticEq d I s u) :
    SemanticEq d I t u := Tensor.EqOn.trans hts hsu

/-- Direct semantic equations compose without a duplicate-free selected domain. -/
theorem SemanticEq.compose {d : Domain A} {I : G → List A → List A → R}
    {k : ℕ} {t t' : AProp G n m} {s s' : AProp G m k}
    (ht : SemanticEq d I t t') (hs : SemanticEq d I s s') :
    SemanticEq d I (.compose t s) (.compose t' s') := Tensor.compose_congr ht hs

/-- Parallel semantic congruence preserves ordered boundary blocks. -/
theorem SemanticEq.stack {d : Domain A} {I : G → List A → List A → R}
    {p q : ℕ} {t t' : AProp G n m} {s s' : AProp G p q}
    (ht : SemanticEq d I t t') (hs : SemanticEq d I s s') :
    SemanticEq d I (.stack t s) (.stack t' s') := Tensor.stack_congr ht hs

/-- Structural congruence is sound whenever related generators agree on supported lists.
No duplicate-free or completeness premise is required for this direct interpretation. -/
theorem Related.eval_eqOn {r : G → H → Prop} {t : AProp G n m} {s : AProp H n m}
    (h : Related r t s) (d : Domain A)
    (I : G → List A → List A → R) (J : H → List A → List A → R)
    (hI : ∀ g h, r g h → ∀ xs ys,
      (∀ x ∈ xs, d.Supported x) → (∀ y ∈ ys, d.Supported y) → I g xs ys = J h xs ys) :
    Tensor.EqOn d (eval d I t) (eval d J s) := by
  induction h with
  | identity n => exact Tensor.EqOn.refl d _
  | swap n m => exact Tensor.EqOn.refl d _
  | cup n => exact Tensor.EqOn.refl d _
  | cap n => exact Tensor.EqOn.refl d _
  | compose _ _ ht hs => exact Tensor.compose_congr ht hs
  | stack _ _ ht hs => exact Tensor.stack_congr ht hs
  | generator n m hr =>
      intro v w hv hw
      apply hI _ _ hr
      · intro a ha
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
        exact (d.supported_power n v).mp hv i
      · intro a ha
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
        exact (d.supported_power m w).mp hw i
  | permutation ports => exact Tensor.EqOn.refl d _

end TensorLean.AProp
