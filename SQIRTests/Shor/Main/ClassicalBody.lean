/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import SQIR.Shor.Main.ClassicalBody
public meta import SQIR.Shor.Main.ClassicalBody

/-! # Computed widths, typed bases and the actual gcd precheck -/
namespace SQIRTests.ShorClassicalBody
open SQIR SQIR.Shor
set_option backward.isDefEq.respectTransparency false

#guard arithmeticWidth 0 == 0
#guard arithmeticWidth 15 == 4
#guard arithmeticWidth 16 == 5
#guard estimatorWidth 15 == 8
#guard estimatorWidth 21 == 9

example {N : Nat} (hN : 0 < N) :
    N < 2^(arithmeticWidth N) ∧ N^2 < 2^(estimatorWidth N) :=
  ⟨(arithmeticWidth_bounds hN).1, (estimatorWidth_bounds hN).1⟩

example (i : Fin 14) : 0 < baseValue (N := 15) i ∧ baseValue (N := 15) i < 15 :=
  ⟨baseValue_pos (N := 15) i, baseValue_lt (N := 15) i⟩

example : baseValue (N := 15) ⟨0, by decide⟩ = 1 := rfl
example : baseValue (N := 15) ⟨13, by decide⟩ = 14 := rfl

/-- The nonunit branch is independent of every quantum measurement and precision. -/
example (m sample : Nat) : processBase 3 15 m sample = some 3 := by
  exact (processBase_of_not_coprime (a := 3) (N := 15) (m := m)
    (sample := sample) (by decide))

example (m sample d : Nat) (h : processBase 3 15 m sample = some d) : ProperFactor 15 d :=
  processBase_sound (by decide) (by decide) h

example : (coprimePhases 0).card = 0 := by simp
example : (coprimePhases 1).card = 1 := by simp
example : (coprimePhases 6).card = 2 := by rw [card_coprimePhases]; decide

#guard processBase 3 15 8 0 == some 3
#guard processBase 5 15 8 128 == some 5
#guard processBase 2 15 8 64 == some 3
#guard processBase 2 15 8 128 == none

example (a N m y : Nat) (ha : 0 < a) (hN : 0 < N) (hodd : Odd N) :
    postprocess a N m y =
      factor a N ((ContinuedFraction.recoverOrder y m a N).getD 0) :=
  postprocess_eq_factor_default ha hN hodd

/- The zero-default equivalence intentionally requires odd moduli. -/
#guard factor 5 6 0 == some 2
#guard postprocess 5 6 0 0 == none

/-- A real sampler feeds the proved phase count and the actual postprocessor.
Uniform measurement is used only to exercise this probability boundary. -/
example : (1/128 : ℝ) ≤
    ((((ProbDistribution.uniform : ProbDistribution (Fin (2^8))).toPMF).map
      (fun y => postprocess 2 15 8 y.val)).toOuterMeasure {o | o.isSome}).toReal := by
  have ho : orderOf (2 : ZMod 15) = 4 := by
    apply (ZMod.orderOf_natCast_eq_iff (by decide : 1 < 15) (by decide : 0 < 4)).mpr
    constructor
    · norm_num
    · intro k hk hp
      by_contra hh
      have hk4 : k < 4 := by omega
      interval_cases k <;> norm_num at *
  have h := postprocess_success_of_grid_mass (a := 2) (N := 15) (m := 8)
    (by decide) (by decide) (by decide)
    (by norm_num [Nat.cast_ofNat, ho])
    (by simpa only [Nat.cast_ofNat, ho] using (by decide : Even 4))
    (by norm_num [Nat.cast_ofNat, ho])
    ((ProbDistribution.uniform : ProbDistribution (Fin (2^8))).toPMF) (1/256)
    (by intro j _; simp [ProbDistribution.uniform_def])
  have hphi : Nat.totient 4 = 2 := by decide
  simpa only [Nat.cast_ofNat, ho, hphi,
    show (2 : ℝ)*(1/256) = 1/128 by norm_num] using h

end SQIRTests.ShorClassicalBody
