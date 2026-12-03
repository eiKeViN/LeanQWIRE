/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TensorLean.Domain
public import Mathlib.Data.Matrix.Mul

/-!
# Tensors over a selected domain

Inputs index rows and outputs index columns, so diagram composition is matrix multiplication
in the written left-to-right order. Raw composition retains enumeration multiplicities.
The semantic relation `Tensor.EqOn` only compares supported boundary assignments.
-/

@[expose] public section

namespace TensorLean

/-- Ordered boundary values for a register of size `n`. -/
abbrev Boundary (A : Type*) (n : ℕ) := Fin n → A

/-- A tensor with ordered input and output boundaries. -/
abbrev Tensor (A R : Type*) (n m : ℕ) := Matrix (Boundary A n) (Boundary A m) R

namespace Tensor

variable {A R : Type*} {n m k p q : ℕ}

/-- Pointwise equality on the selected boundary values. -/
def EqOn (d : Domain A) (f g : Tensor A R n m) : Prop :=
  ∀ v w, (d.power n).Supported v → (d.power m).Supported w → f v w = g v w

theorem EqOn.refl (d : Domain A) (f : Tensor A R n m) : EqOn d f f := fun _ _ _ _ => rfl

theorem EqOn.symm {d : Domain A} {f g : Tensor A R n m} (h : EqOn d f g) : EqOn d g f :=
  fun v w hv hw => (h v w hv hw).symm

theorem EqOn.trans {d : Domain A} {f g h : Tensor A R n m}
    (hfg : EqOn d f g) (hgh : EqOn d g h) : EqOn d f h :=
  fun v w hv hw => (hfg v w hv hw).trans (hgh v w hv hw)

/-- Finite contraction along the shared boundary, with the domain's raw multiplicities. -/
def compose [Semiring R] (d : Domain A) (f : Tensor A R n m) (g : Tensor A R m k) :
    Tensor A R n k := fun v w => (d.power m).sum (fun u => f v u * g u w)

/-- Kronecker delta on ordered boundaries. -/
def identity [DecidableEq A] [Zero R] [One R] (n : ℕ) : Tensor A R n n :=
  fun v w => if v = w then 1 else 0

/-- Left block of a concatenated boundary. -/
def left (v : Boundary A (n + m)) : Boundary A n := fun i => v (Fin.castAdd m i)

/-- Right block of a concatenated boundary. -/
def right (v : Boundary A (n + m)) : Boundary A m := fun i => v (Fin.natAdd n i)

/-- Concatenation of two ordered boundaries. -/
def append (v : Boundary A n) (w : Boundary A m) : Boundary A (n + m) := Fin.append v w

@[simp] theorem left_append (v : Boundary A n) (w : Boundary A m) :
    left (append v w) = v := by funext i; simp [left, append]

@[simp] theorem right_append (v : Boundary A n) (w : Boundary A m) :
    right (append v w) = w := by funext i; simp [right, append]

@[simp] theorem append_left_right (v : Boundary A (n + m)) :
    append (left v) (right v) = v := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [append, left, right]

/-- Parallel composition with the left register preceding the right register. -/
def stack [Mul R] (f : Tensor A R n m) (g : Tensor A R p q) : Tensor A R (n + p) (m + q) :=
  fun v w => f (left v) (left w) * g (right v) (right w)

/-- A cup creates two equal ordered boundaries. -/
def cup [DecidableEq A] [Zero R] [One R] (n : ℕ) : Tensor A R 0 (n + n) :=
  fun _ w => identity n (left w) (right w)

/-- A cap tests equality of two ordered boundaries. -/
def cap [DecidableEq A] [Zero R] [One R] (n : ℕ) : Tensor A R (n + n) 0 :=
  fun v _ => identity n (left v) (right v)

/-- Wire permutation specified by a bijection of ordered ports. -/
def permutation [DecidableEq A] [Zero R] [One R] (e : Fin n ≃ Fin m) : Tensor A R n m :=
  fun v w => if v = w ∘ e then 1 else 0

/-- Swap the two boundary blocks. -/
def swap [DecidableEq A] [Zero R] [One R] (n m : ℕ) : Tensor A R (n + m) (m + n) :=
  fun v w => if v = append (right w) (left w) then 1 else 0

/-- Contract a final block of input and output wires. -/
def contract [Semiring R] (d : Domain A) (f : Tensor A R (n + k) (m + k)) : Tensor A R n m :=
  fun v w => (d.power k).sum (fun u => f (append v u) (append w u))

/-- Sequential composition is associative without a no-duplicates premise. -/
theorem compose_assoc [Semiring R] (d : Domain A) (f : Tensor A R n m)
    (g : Tensor A R m k) (h : Tensor A R k p) :
    compose d (compose d f g) h = compose d f (compose d g h) := by
  funext v w
  simp only [compose, ← Domain.sum_mul, ← Domain.mul_sum]
  rw [Domain.sum_comm]
  apply Domain.sum_congr
  intro u _
  apply Domain.sum_congr
  intro t _
  exact mul_assoc _ _ _

/-- Composition respects the relation on supported boundaries. -/
theorem compose_congr [Semiring R] {d : Domain A} {f f' : Tensor A R n m}
    {g g' : Tensor A R m k} (hf : EqOn d f f') (hg : EqOn d g g') :
    EqOn d (compose d f g) (compose d f' g') := by
  intro v w hv hw
  apply Domain.sum_congr
  intro u hu
  rw [hf v u hv hu, hg u w hu hw]

/-- Left identity holds on supported boundaries when enumeration has no duplicates. -/
theorem identity_comp [DecidableEq A] [Semiring R] (d : Domain A) (hd : d.WellFormed)
    (f : Tensor A R n m) : EqOn d (compose d (identity n) f) f := by
  intro v w hv _
  change (d.power n).sum (fun u => (if v = u then 1 else 0) * f u w) = f v w
  convert Domain.sum_ite_eq (d.power n) (d.wellFormed_power hd n) v hv (fun u => f u w) using 1
  apply Domain.sum_congr
  intro u _
  by_cases h : v = u <;> simp [h, eq_comm]

/-- Right identity has the same support and no-duplicates conditions. -/
theorem comp_identity [DecidableEq A] [Semiring R] (d : Domain A) (hd : d.WellFormed)
    (f : Tensor A R n m) : EqOn d (compose d f (identity m)) f := by
  intro v w _ hw
  change (d.power m).sum (fun u => f v u * (if u = w then 1 else 0)) = f v w
  convert Domain.sum_ite_eq (d.power m) (d.wellFormed_power hd m) w hw (fun u => f v u) using 1
  apply Domain.sum_congr
  intro u _
  by_cases h : u = w <;> simp [h]

/-- Parallel composition respects the selected boundary relation. -/
theorem stack_congr [Mul R] {d : Domain A} {f f' : Tensor A R n m}
    {g g' : Tensor A R p q} (hf : EqOn d f f') (hg : EqOn d g g') :
    EqOn d (stack f g) (stack f' g') := by
  intro v w hv hw
  have hv' := (d.supported_power _ _).mp hv
  have hw' := (d.supported_power _ _).mp hw
  change f _ _ * g _ _ = f' _ _ * g' _ _
  exact congrArg₂ (· * ·)
    (hf (left v) (left w) ((d.supported_power _ _).mpr (fun i => hv' (Fin.castAdd p i)))
      ((d.supported_power _ _).mpr (fun i => hw' (Fin.castAdd q i))))
    (hg (right v) (right w) ((d.supported_power _ _).mpr (fun i => hv' (Fin.natAdd n i)))
      ((d.supported_power _ _).mpr (fun i => hw' (Fin.natAdd m i))))

end Tensor
end TensorLean
