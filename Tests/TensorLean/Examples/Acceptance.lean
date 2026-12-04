/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import TensorLean.Adapter.VyZX
import TensorLean.Examples.VyZX

/-!
# Independent source-convention acceptance consumers

Rectangular matrices and asymmetric Boolean bit patterns distinguish an actual source
orientation bridge from square-matrix examples that accidentally hide a transpose or
bit-endianness error. Off-arity generator consumers preserve the source's bent Hadamards
and constant scalar labels. Raw-gadget and teleportation consumers distinguish exact
reflection from projective scalar forgetting and retain natural-valued outcome labels.
-/

namespace TensorLean.Tests.Examples.Acceptance

open TensorLean TensorLean.VyZXAdapter

/-- Source coordinate zero is the most significant bit, not the least significant bit. -/
example : basisEquiv 2 ![true, false] = (2 : Fin 4) := by decide +kernel

example : basisEquiv 2 ![false, true] = (1 : Fin 4) := by decide +kernel

example : basisEquiv 2 ![true, false] ≠ (1 : Fin 4) := by decide +kernel

example : basisEquiv 0 (Fin.elim0 : Boundary Bool 0) = (0 : Fin 1) := by decide +kernel

private def rectangular : Tensor Bool ℂ 1 2 := fun input output =>
  if input 0 then (if output 0 then 11 else 7) else (if output 1 then 5 else 2)

/-- Two output bits index four rows; the single input bit indexes two columns. -/
example : (numericMatrix rectangular : Matrix (Fin 4) (Fin 2) ℂ) 2 1 = 11 := by rfl

example : (numericMatrix rectangular : Matrix (Fin 4) (Fin 2) ℂ) 1 1 = 7 := by rfl

example : (numericMatrix rectangular : Matrix (Fin 4) (Fin 2) ℂ) 1 0 = 5 := by rfl

/-- Left-to-right diagram composition reverses the order of output-first matrices. -/
example (f : Tensor Bool ℂ 1 2) (g : Tensor Bool ℂ 2 3) :
    numericMatrix (Tensor.compose boolDomain f g) =
      (numericMatrix g * numericMatrix f : Matrix (Fin 8) (Fin 2) ℂ) :=
  numericMatrix_compose f g

/-- The source's untyped H label includes both bends, not only its gate arity. -/
example (output : Boundary Bool 2) :
    generatorTensor .hadamard 0 2 Fin.elim0 output =
      _root_.VyZX.hadamard (output 0) (output 1) := by rfl

example (input : Boundary Bool 2) :
    generatorTensor .hadamard 2 0 input Fin.elim0 =
      _root_.VyZX.hadamard (input 0) (input 1) := by rfl

example : generatorTensor .hadamard 1 2 = 0 :=
  hadamardTensor_of_ne (by decide)

/-- Scalar labels retain their source meaning even at non-nullary arities. -/
example (c : ℂ) (n m : ℕ) (input : Boundary Bool n) (output : Boundary Bool m) :
    generatorTensor (.scalar c) n m input output = c := rfl

example (c : ℂ) : interpretation (.scalar c) [true, false] [false] = c := rfl

/-- Off-arity labels also denote actual native graphs with the same amplitudes. -/
example (output : Boundary Bool 2) :
    (generator .hadamard 0 2).denote output Fin.elim0 =
      _root_.VyZX.hadamard (output 0) (output 1) := by
  rw [generator_denote]
  rfl

example (input : Boundary Bool 2) :
    (generator .hadamard 2 0).denote Fin.elim0 input =
      _root_.VyZX.hadamard (input 0) (input 1) := by
  rw [generator_denote]
  rfl

example (c : ℂ) (n m : ℕ) (input : Boundary Bool n) (output : Boundary Bool m) :
    (primitives.generator (.scalar c) n m).denote output input = c := by
  change (generator (.scalar c) n m).denote output input = c
  rw [generator_denote]
  rfl

example : adapter.Quote interpretation (primitives.generator .hadamard 0 2)
    (.generator .hadamard 0 2) := quote_generator .hadamard 0 2

/-- Exact native equivalence is reflected in both directions, including rectangular maps. -/
example (d e : _root_.VyZX.ZX 1 2) :
    adapter.Rel d e ↔ Tensor.EqOn boolDomain (semantics d) (semantics e) :=
  exact_iff_semanticEq d e

/-- The source raw double-CNOT cannot be used as an exact identity rewrite. -/
example : ¬ adapter.Rel
    (_root_.VyZX.ZX.cnotRRaw.compose _root_.VyZX.ZX.cnotRaw) (_root_.VyZX.ZX.wires 2) := by
  intro h
  have hfactor := TensorLean.Examples.VyZX.cnot_involutive
  have hone := (_root_.VyZX.ZX.exact_iff_by_one _ _).mp h
  have nonzero : (_root_.VyZX.ZX.wires 2).denote ≠ 0 := by
    rw [_root_.VyZX.ZX.denote_wires]
    exact one_ne_zero
  have impossible := hfactor.factor_unique hone nonzero
  norm_num at impossible

/-- The concrete proof transfers to TensorLean tensors for every natural outcome label. -/
example (a b : ℕ) : Tensor.EqOn boolDomain
    (semantics (TensorLean.Examples.VyZX.teleportation_2 a b)) (Tensor.identity 1) := by
  have h := (exact_iff_semanticEq _ _).mp
    (TensorLean.Examples.VyZX.teleportation_2_correct a b)
  exact h.trans quote_wire.correct

end TensorLean.Tests.Examples.Acceptance
