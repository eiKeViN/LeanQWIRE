/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VOQC.RotationMerging.Basic
public import VOQC.RotationMerging.Factorization

/-! # Phase-polynomial rotation merging regressions

The source's four large fixtures exercise repeated multiwire parities and both traversal
orientations. These are actual optimizer output checks, alongside arbitrary-width theorem use.
-/
@[expose] public section
namespace VOQCTests.RotationMerging
open SQIR VOQC
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

def swapParity : Circuit 2 := [.phase (1/4) 0,.cx 0 1 (by decide),.cx 1 0 (by decide),.cx 0 1 (by decide),.phase (-(1/4)) 1]
def inactiveH : Circuit 2 := [.phase (1/4) 0,.h 1,.cx 1 0 (by decide),.cx 1 0 (by decide),.phase (-(1/4)) 0]
def activeH : Circuit 2 := [.phase (1/4) 0,.h 0,.phase (-(1/4)) 0]
def xRestore : Circuit 2 := [.phase (1/4) 0,.x 0,.cx 0 1 (by decide),.x 0,.phase (-(1/4)) 0]
def xComplement : Circuit 1 := [.phase (1/4) 0,.x 0,.phase (-(1/4)) 0]
def test3 : Circuit 4 := [.phase (1/4) 3,.cx 0 3 (by decide),.phase (1/2) 0,.cx 1 2 (by decide),.cx 0 1 (by decide),.phase (-(1/4)) 2,.phase (1/4) 0,.cx 1 2 (by decide),.cx 2 1 (by decide),.phase (-(1/4)) 1,.cx 3 0 (by decide),.cx 0 3 (by decide),.phase (1/4) 0,.phase (1/4) 3]
def test4 : Circuit 2 := [.phase (1/4) 1,.cx 0 1 (by decide),.z 1,.cx 0 1 (by decide),.z 0,.phase (1/4) 1,.cx 1 0 (by decide)]
def test5 : Circuit 4 := [.cx 2 3 (by decide),.phase (1/4) 0,.phase (1/4) 3,.cx 0 1 (by decide),.cx 2 3 (by decide),.cx 1 2 (by decide),.cx 1 0 (by decide),.cx 3 2 (by decide),.cx 1 2 (by decide),.cx 0 1 (by decide),.phase (1/4) 2,.phase (-(1/4)) 1]
def test6 : Circuit 3 := [.phase (1/4) 1,.phase (1/4) 2,.cx 0 1 (by decide),.cx 1 2 (by decide),.cx 1 0 (by decide),.phase (1/4) 0,.cx 2 1 (by decide),.phase (-(1/4)) 1]

theorem equal_parity_on_different_wire : mergeRotations swapParity =
    [.cx 0 1 (by decide),.cx 1 0 (by decide),.cx 0 1 (by decide)] := by decide +kernel

/-- An unrelated H preceding the introduction of its wire is skipped by the adaptive cone. -/
theorem inactive_H_before_activation : mergeRotations inactiveH =
    [.h 1,.cx 1 0 (by decide),.cx 1 0 (by decide)] := by decide +kernel

theorem active_H_blocks : mergeRotations activeH =
    [.phase (1/4) 0,.h 0,.phase (7/4) 0] := by decide +kernel

theorem two_X_offsets_restore_parity : mergeRotations xRestore =
    [.x 0,.cx 0 1 (by decide),.x 0] := by decide +kernel

/-- Complementary affine parities must not be merged using an exact, global-phase contract. -/
theorem complement_not_equal_parity : mergeRotations xComplement =
    [.phase (1/4) 0,.x 0,.phase (7/4) 0] := by decide +kernel

theorem source_test3 : mergeRotations test3 =
    [.phase (1/2) 3,.cx 1 2 (by decide),.phase (3/2) 2,.cx 0 3 (by decide),
      .phase 1 0,.cx 0 1 (by decide),.cx 3 0 (by decide),.cx 0 3 (by decide),
      .cx 1 2 (by decide),.cx 2 1 (by decide)] := by decide +kernel

theorem source_test4 : mergeRotations test4 =
    [.phase (1/2) 1,.cx 0 1 (by decide),.phase 1 1,.cx 0 1 (by decide),
      .phase 1 0,.cx 1 0 (by decide)] := by decide +kernel

theorem source_test5 : mergeRotations test5 =
    [.cx 2 3 (by decide),.phase (1/2) 3,.cx 0 1 (by decide),.cx 2 3 (by decide),
      .cx 1 2 (by decide),.cx 1 0 (by decide),.cx 3 2 (by decide),
      .cx 1 2 (by decide),.cx 0 1 (by decide)] := by decide +kernel

theorem source_test6 : mergeRotations test6 =
    [.phase (1/2) 1,.cx 0 1 (by decide),.cx 1 2 (by decide),
      .cx 1 0 (by decide),.cx 2 1 (by decide)] := by decide +kernel

theorem source_improvements :
    (mergeRotations test3).length = 10 ∧ (mergeRotations test4).length = 6 ∧
    (mergeRotations test5).length = 9 ∧ (mergeRotations test6).length = 5 := by decide +kernel

theorem earliest_endpoint : mergeRotationsAtBeginning swapParity =
    [.cx 0 1 (by decide),.cx 1 0 (by decide),.cx 0 1 (by decide)] := by decide +kernel

def positiveSwap : Circuit 2 :=
  [.phase (1/4) 0,.cx 0 1 (by decide),.cx 1 0 (by decide),
    .cx 0 1 (by decide),.phase (1/4) 1]

theorem earliest_nonzero_endpoint : mergeRotationsAtBeginning positiveSwap =
    [.phase (1/2) 0,.cx 0 1 (by decide),.cx 1 0 (by decide),
      .cx 0 1 (by decide)] := by decide +kernel

theorem latest_nonzero_endpoint : mergeRotationsAtEnd positiveSwap =
    [.cx 0 1 (by decide),.cx 1 0 (by decide),.cx 0 1 (by decide),
      .phase (1/2) 1] := by decide +kernel

theorem negative_modulo_and_legacyZ :
    mergeRotations ([.phase (-(9/4)) 0,.z 0,.phase (1/4) 0] : Circuit 1) =
      [.phase 1 0] := by decide +kernel

theorem raw_invalid_identity : mergeRotationsRaw 0 [.phase 0 0] = none := by decide +kernel
theorem raw_invalid_later_identity :
    mergeRotationsRaw 1 [.phase (1/4) 0,.phase 0 1] = none := by decide +kernel
theorem raw_aliased_cnot : mergeRotationsRaw 2 [.cx 1 1] = none := by decide +kernel
theorem empty_width : mergeRotations ([] : Circuit 0) = [] := rfl

/-- The semantic contracts hold for every width, without finite matrix simulation. -/
example {n : Nat} (c : Circuit n) : (mergeRotations c).matrix = c.matrix := mergeRotations_matrix c
example {n : Nat} (c : Circuit n) : (mergeRotations c).channel = c.channel := mergeRotations_channel c
example {n : Nat} (c : Circuit n) : (mergeRotations c).length ≤ c.length := mergeRotations_length_le c
example {n : Nat} (c : Circuit n) (edge : Fin n → Fin n → Prop) (h : Respects edge c) :
    Respects edge (mergeRotations c) := mergeRotations_respects c edge h

open PhasePolynomial

theorem independent_boolean_skeleton :
    (factor (initial 2) swapParity).map (fun r => r.skeleton) =
      some [.cx 0 1 (by decide),.cx 1 0 (by decide),.cx 0 1 (by decide)] := by decide +kernel

theorem independent_input_polynomial :
    (factor (initial 2) swapParity).map (fun r => r.terms.eval (fun _ => true)) = some 0 := by decide +kernel

theorem independent_H_rejection : (factor (initial 2) inactiveH).isSome = false := by decide +kernel

example {n : Nat} (c : Circuit n) (h : HFree c) :
    (factor (initial n) c).isSome = true := factor_success c _ (total_initial n) h

example {n : Nat} {c : Circuit n} (r : Factor (initial n) c) :
    c.matrix.val = r.skeleton.matrix.val * r.terms.diagonal := r.matrix

end VOQCTests.RotationMerging
