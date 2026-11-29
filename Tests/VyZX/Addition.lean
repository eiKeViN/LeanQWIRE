/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VyZX.CoreRules.AdditionRules

/-! # Scalar-sensitive graph addition at arbitrary rectangular boundaries -/
@[expose] public section
namespace VyZXTests
open VyZX
open scoped BigOperators

theorem addition_arbitrary_rectangles {n m : Nat} (d e : ZX n m) :
    (ZX.add d e).denote = d.denote + e.denote := ZX.denote_add d e

theorem addition_zero_left_all_boundaries {n m : Nat} (d : ZX n m) :
    ZX.Exact (ZX.add (ZX.zero n m) d) d := ZX.add_zero_left d

theorem addition_complex_cancellation {n m : Nat} (d : ZX n m) :
    ZX.Exact (ZX.add d (ZX.scale (-1) d)) (ZX.zero n m) := by
  simp [ZX.Exact, ZX.denote_add, ZX.denote_scale]

theorem addition_all_complex_coefficients {n m : Nat} (c c' : ℂ) (d : ZX n m) :
    ZX.Exact (ZX.scale (c + c') d) (ZX.add (ZX.scale c d) (ZX.scale c' d)) :=
  ZX.add_scale c c' d

theorem addition_in_rectangular_context {n m k p q : Nat}
    (d e : ZX n m) (f : ZX m k) (spectator : ZX p q) :
    ZX.Exact (((ZX.add d e).compose f).stack spectator).adjoint
      ((ZX.add (d.compose f) (e.compose f)).stack spectator).adjoint :=
  ((ZX.add_compose d e f).stack (ZX.Exact.refl spectator)).adjoint

theorem addition_tensor_distribution {n m p q : Nat} (d : ZX n m) (e f : ZX p q) :
    ZX.Exact (d.stack (ZX.add e f)) (ZX.add (d.stack e) (d.stack f)) :=
  ZX.stack_add d e f

theorem sum_empty_syntax {n m : Nat} (f : Nat → ZX n m) : ZX.sum f 0 = ZX.zero n m := rfl
theorem sum_singleton_syntax {n m : Nat} (f : Nat → ZX n m) : ZX.sum f 1 = f 0 := rfl

theorem prefix_sum_all_lengths {n m : Nat} (f : Nat → ZX n m) (k : Nat) :
    (ZX.sum f k).denote = ∑ i ∈ Finset.range k, (f i).denote := ZX.denote_sum f k

theorem prefix_sum_congruence_only_used_indices {n m : Nat} (f g : Nat → ZX n m)
    (k : Nat) (h : ∀ i < k, ZX.Exact (f i) (g i)) :
    ZX.Exact (ZX.sum f k) (ZX.sum g k) := ZX.sum_congr f g k h

end VyZXTests
