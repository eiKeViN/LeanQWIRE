/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VyZX.Examples.Bell
public import VyZX.Examples.Teleportation
public import VyZX.Examples.ThreeCNOTs

/-! # Source applications retain their unnormalized linear amplitudes -/

@[expose] public section
namespace VyZXTests
open VyZX

theorem bell_preparation_is_unnormalized_cup : ZX.Exact ZX.bellStatePrep ZX.cup :=
  ZX.bellStatePrep_correct

theorem first_teleportation_all_integer_labels (a b : Nat) :
    ZX.Exact (ZX.teleportation a b) ZX.wire :=
  ZX.teleportation_correct a b

theorem second_teleportation_source_boolean_labels (a b : Bool) :
    ZX.Exact (ZX.teleportation2 a.toNat b.toNat) ZX.wire :=
  ZX.teleportation2_bool_correct a b

theorem second_teleportation_additional_integer_labels :
    ZX.Exact (ZX.teleportation2 2 3) ZX.wire :=
  ZX.teleportation2_correct 2 3

theorem raw_three_cnot_factor :
    ZX.ProportionalBy (1 / (2 * (Real.sqrt 2 : ℂ))) ZX.threeCnotRaw ZX.swap :=
  ZX.threeCnotRaw_proportionalBy

theorem normalized_three_cnots_are_swap : ZX.Exact ZX.threeCnotNormalized ZX.swap :=
  ZX.threeCnotNormalized_correct

end VyZXTests
