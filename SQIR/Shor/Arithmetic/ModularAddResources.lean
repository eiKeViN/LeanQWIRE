/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.Shor.Arithmetic.ModularAdd
public import SQIR.Shor.Arithmetic.RippleResources

/-! # Native resource bounds for the actual clean modular adder

The generic compiler's conservative bound is exactly linear in the two word
widths. Both comparison/uncomputation and the extra coherent subtraction control
are counted; there is no width-dependent hidden control nesting.
-/

@[expose] public section
namespace SQIR.Shor.Arithmetic.WordOps

@[simp] theorem nativeBound_flips {n : Nat} (qs : List (Fin n)) :
    (flips qs).nativeBound = qs.length := by
  induction qs with
  | nil => rfl
  | cons q qs ih => simp only [flips, Reversible.Circuit.nativeBound, ih, List.length_cons]; omega

end SQIR.Shor.Arithmetic.WordOps

namespace SQIR.Shor.Arithmetic.Compare
open Ripple WordOps

@[simp] theorem nativeBound_negations {n : Nat} (c : Fin n) (as : List (Fin n)) :
    (negations c as).nativeBound = 1+as.length := by
  simp only [negations, Reversible.Circuit.nativeBound, nativeBound_flips]

@[simp] theorem nativeBound_comparator {n : Nat} (c flag : Fin n)
    (ps : List (Fin n×Fin n)) :
    (comparator c flag ps).nativeBound = 512*ps.length+17 := by
  simp only [comparator, Reversible.Circuit.nativeBound,
    Reversible.Circuit.nativeBound_inverse, nativeBound_negations,
    nativeBound_carryOracle, List.length_map]
  omega

@[simp] theorem nativeBound_subtractor {n : Nat} (c : Fin n)
    (ps : List (Fin n×Fin n)) :
    (subtractor c ps).nativeBound = 512*ps.length+2 := by
  simp only [subtractor, Reversible.Circuit.nativeBound,
    Reversible.Circuit.nativeBound_inverse, nativeBound_negations,
    nativeBound_adder, List.length_map]
  omega

end SQIR.Shor.Arithmetic.Compare

namespace SQIR.Shor.Arithmetic.ModularAdd
open Ripple Compare

/-- Exact conservative native cost of the complete modular adder syntax. -/
@[simp] theorem nativeBound_circuit {n : Nat} (c flag : Fin n)
    (ps pm : List (Fin n×Fin n)) :
    (circuit c flag ps pm).nativeBound = 1022*ps.length+8192*pm.length+65 := by
  simp only [circuit, Reversible.Circuit.nativeBound, nativeBound_adder,
    nativeBound_comparator, nativeBound_subtractor]
  omega

/-- Equal-width arithmetic is linear in its actual word width. -/
theorem nativeBound_circuit_of_length_eq {n : Nat} (c flag : Fin n)
    (ps pm : List (Fin n×Fin n)) (hlen : pm.length=ps.length) :
    (circuit c flag ps pm).nativeBound = 9214*ps.length+65 := by
  rw [nativeBound_circuit, hlen]
  omega

/-- The executable symbolic native instruction list satisfies the same bound. -/
theorem symbolic_emitted_length {n : Nat} (c flag : Fin n)
    (ps pm : List (Fin n×Fin n)) (hp : (circuit c flag ps pm).Valid) :
    ((circuit c flag ps pm).compileSymbolic hp).length ≤
      1022*ps.length+8192*pm.length+65 := by
  simpa only [nativeBound_circuit] using
    Reversible.Circuit.compileSymbolic_length_le (circuit c flag ps pm) hp

/-- The mathematical native lowering and the executable symbolic output have the same cost. -/
theorem emitted_length {n : Nat} (c flag : Fin n)
    (ps pm : List (Fin n×Fin n)) (hp : (circuit c flag ps pm).Valid) :
    ((circuit c flag ps pm).compile hp).length ≤ 1022*ps.length+8192*pm.length+65 := by
  simpa only [nativeBound_circuit] using
    Reversible.Circuit.compile_length_le (circuit c flag ps pm) hp

end SQIR.Shor.Arithmetic.ModularAdd
