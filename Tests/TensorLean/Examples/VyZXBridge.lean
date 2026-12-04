/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import TensorLean.Adapter.VyZX
import TensorLean.Tactic

/-!
# Concrete VyZX bridge consumers

These consumers retain arbitrary phases and complex amplitudes, exercise the exact native
relation, and use the public primitive compiler at source arities outside native gate arities.
The numeric bridge is deliberately tested on rectangular matrices and the empty register.
-/

namespace Tests.TensorLean.Examples.VyZXBridge

open _root_.TensorLean _root_.TensorLean.VyZXAdapter
open _root_.VyZX

example {n m : ℕ} (M : Matrix (Fin (2 ^ m)) (Fin (2 ^ n)) ℂ) :
    numericMatrix (tensorOfNumeric M) = M := by simp

example {n m : ℕ} (t : Tensor Bool ℂ n m) :
    tensorOfNumeric (numericMatrix t) = t := by simp

example (v : Boundary Bool 0) : (basisEquiv 0).symm (basisEquiv 0 v) = v := by simp

example (n : ℕ) (i : Fin (2 ^ n)) (q : Fin n) :
    (basisEquiv n).symm i q = i.val.testBit (n - 1 - q.val) := basisEquiv_symm_apply n i q

/-- A rectangular transpose exchanges the number of source rows and columns. -/
example (t : Tensor Bool ℂ 1 2) :
    numericMatrix t.transpose = (numericMatrix t).transpose := numericMatrix_transpose t

example (d : ZX 1 2) (e : ZX 2 3) :
    matrixOfTensor (semantics (d.compose e)) = e.denote * d.denote := by
  rw [semantics_compose, matrixOfTensor_compose, matrix_semantics, matrix_semantics]

example (d : ZX 0 2) : semantics d.transpose = (semantics d).transpose :=
  semantics_transpose d

/-- Reflection retains the source's specified scalar one. -/
example {n m : ℕ} (d e : ZX n m) :
    adapter.Rel d e ↔ ZX.ProportionalBy 1 d e := ZX.exact_iff_by_one d e

example : ZX.ProportionalBy 2 (ZX.ofConst 2) (ZX.ofConst 1) := by
  constructor
  · ext w v; simp
  · norm_num

/-- The same pair is projectively related but is rejected by exact reflection. -/
example : ¬ adapter.Rel (ZX.ofConst 2) (ZX.ofConst 1) := by
  intro h
  change (ZX.ofConst 2).denote = (ZX.ofConst 1).denote at h
  have wrong := congrFun (congrFun h Fin.elim0) Fin.elim0
  norm_num at wrong

example (α : ℝ) (k : ℤ) (n m : ℕ) :
    generatorTensor (.z (α + (k : ℝ) * (2 * Real.pi))) n m =
      generatorTensor (.z α) n m := by
  apply generatorTensor_congr
  change some (Sum.inl (false, _root_.VyZX.phase _)) = some (Sum.inl (false, _root_.VyZX.phase _))
  rw [_root_.VyZX.phase_int_two_pi]

/-- Native synthesis covers the source Hadamard as a state and as an effect. -/
example (w : Boundary Bool 2) :
    semantics (generator .hadamard 0 2) Fin.elim0 w =
      _root_.VyZX.hadamard (w 0) (w 1) := by
  rw [generator_semantics]
  rfl

example (v : Boundary Bool 2) :
    semantics (generator .hadamard 2 0) v Fin.elim0 =
      _root_.VyZX.hadamard (v 0) (v 1) := by
  rw [generator_semantics]
  rfl

example (c : ℂ) (n m : ℕ) (v : Boundary Bool n) (w : Boundary Bool m) :
    semantics (generator (.scalar c) n m) v w = c := by
  rw [generator_semantics]
  rfl

/-- Symbolic scaling quotes without deciding equality of arbitrary complex labels. -/
example (c : ℂ) (α : ℝ) :
    adapter.Quote interpretation (ZX.scale c (ZX.zSpider 1 2 α))
      ((AProp.stack (.generator (.scalar c) 0 0) (.generator (.z α) 1 2)).cast
        (Nat.zero_add 1) (Nat.zero_add 2)) :=
  quote_scale c (quote_zSpider 1 2 α)

example (c : ℂ) (d : ZX 2 0) : semantics (ZX.scale c d) = c • semantics d :=
  semantics_scale c d

/-- Complete primitive denotation includes permutations and noncanonical label arities. -/
example (c : ℂ) :
    semantics (primitives.denote
      (.compose (.stack (.generator .hadamard 0 2) (.generator (.scalar c) 0 1))
        (.stack (.permutation (Equiv.refl (Fin 2))) (.identity 1)))) =
      AProp.eval boolDomain interpretation
        (.compose (.stack (.generator .hadamard 0 2) (.generator (.scalar c) 0 1))
          (.stack (.permutation (Equiv.refl (Fin 2))) (.identity 1))) :=
  semantics_denote _

/-- A native graph of any arity survives quotation and independent denotation exactly. -/
example {n m : ℕ} (d : ZX n m) : ZX.Exact (primitives.denote (reify d)) d :=
  denote_reify_exact d

/-- The generic checked graph tactic closes a concrete native client goal with real labels. -/
example (α β : ℝ) :
    ZX.Exact (((ZX.zSpider 1 1 α).compose ZX.box).compose (ZX.xSpider 1 1 β))
      ((ZX.zSpider 1 1 α).compose (ZX.box.compose (ZX.xSpider 1 1 β))) := by
  have hd := boolDomain_wellFormed
  tensor_quote using
    (((quote_zSpider 1 1 α).compose quote_box).compose (quote_xSpider 1 1 β)),
    ((quote_zSpider 1 1 α).compose (quote_box.compose (quote_xSpider 1 1 β)))
  tensor_smc

end Tests.TensorLean.Examples.VyZXBridge
