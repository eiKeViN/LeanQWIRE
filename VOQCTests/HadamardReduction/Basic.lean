/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import VOQC.HadamardReduction.Basic

/-! # All source Hadamard rules, gapped matching and mapping boundaries -/

namespace VOQCTests.HadamardReduction
open SQIR
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

def first : Circuit 4 := [.h 1,.phase (1/2) 1,.h 1]
def second : Circuit 4 := [.h 1,.phase (3/2) 1,.h 1]
def third : Circuit 4 := [.h 1,.phase (1/2) 1,.cx 0 1 (by decide),.phase (3/2) 1,.h 1]
def fourth : Circuit 4 := [.h 1,.phase (3/2) 1,.cx 0 1 (by decide),.phase (1/2) 1,.h 1]

example : VOQC.hadamardReduction first = [.phase (3/2) 1,.h 1,.phase (3/2) 1] := by decide +kernel
example : VOQC.hadamardReduction second = [.phase (1/2) 1,.h 1,.phase (1/2) 1] := by decide +kernel
example : VOQC.hadamardReduction third = [.phase (3/2) 1,.cx 0 1 (by decide),.phase (1/2) 1] := by decide +kernel
example : VOQC.hadamardReduction fourth = [.phase (1/2) 1,.cx 0 1 (by decide),.phase (3/2) 1] := by decide +kernel

-- Prefix matching accepts independent instructions before and between every unary gate.
example : VOQC.hadamardReduction ([.h 1,.x 0,.phase (1/2) 1,.h 2,.h 1] : Circuit 4) =
    [.phase (3/2) 1,.h 1,.phase (3/2) 1,.x 0,.h 2] := by decide +kernel

-- Rule 3 permits a middle gap on the CNOT control; trailing gaps stay after the replacement.
example : VOQC.hadamardReduction
    ([.h 1,.phase (1/2) 1,.h 0,.cx 0 1 (by decide),.x 2,.phase (3/2) 1,.h 1] : Circuit 4) =
      [.h 0,.phase (3/2) 1,.cx 0 1 (by decide),.phase (1/2) 1,.x 2] := by decide +kernel

example : VOQC.hadamardReduction
    ([.h 1,.phase (3/2) 1,.cx 2 3 (by decide),.cx 0 1 (by decide),
      .phase (1/2) 1,.h 2,.h 1] : Circuit 4) =
      [.cx 2 3 (by decide),.phase (1/2) 1,.cx 0 1 (by decide),.phase (3/2) 1,.h 2] := by decide +kernel

-- Wrong phase, wrong CNOT endpoint and a touching blocker are rejected by actual matchers.
example : (VOQC.Hadamard.rule1 (1 : Fin 4) [.h 1,.phase (1/4) 1,.h 1]).isSome = false := by decide +kernel
example : (VOQC.Hadamard.rule3 (0 : Fin 4)
    [.h 0,.phase (1/2) 0,.cx 0 1 (by decide),.phase (3/2) 0,.h 0]).isSome = false := by decide +kernel
example : (VOQC.Hadamard.rule3 (1 : Fin 4)
    [.h 1,.phase (1/2) 1,.x 1,.cx 0 1 (by decide),.phase (3/2) 1,.h 1]).isSome = false := by decide +kernel

def reversal : Circuit 4 := [.h 0,.h 1,.cx 0 1 (by decide),.h 0,.h 1]
example : VOQC.hadamardReduction reversal = reversal := by decide +kernel
example : VOQC.hadamardReductionDnpm reversal = [.cx 1 0 (by decide)] := by decide +kernel

-- The source accepts either initial endpoint orientation and a last-H search in the prefix.
example : VOQC.hadamardReductionDnpm
    ([.x 1,.h 0,.h 1,.h 3,.cx 0 1 (by decide),.h 1,.x 2,.h 0] : Circuit 4) =
      [.x 1,.h 3,.cx 1 0 (by decide),.x 2] := by decide +kernel
example : VOQC.hadamardReductionDnpm
    ([.h 1,.h 0,.cx 0 1 (by decide),.h 1,.h 0] : Circuit 4) =
      [.cx 1 0 (by decide)] := by decide +kernel
example : (VOQC.Hadamard.dnpm (0 : Fin 4)
    [.h 0,.h 1,.x 1,.cx 0 1 (by decide),.h 0,.h 1]).isSome = false := by decide +kernel

-- Literal pinned hr_test5 exercises repeated rewrites and both driver priorities.
def sourceExample : Circuit 4 :=
  [.h 2,.h 3,.x 0,.h 1,.cx 2 1 (by decide),.phase (1/2) 3,.h 0,.h 2,
    .phase (1/2) 0,.cx 3 2 (by decide),.h 3,.phase (1/2) 3,.cx 2 3 (by decide),
    .h 0,.x 0,.phase (3/2) 3,.h 1,.h 3]

def hCount {n : Nat} (c : Circuit n) : Nat := c.countP (fun g => match g with | .h _ => true | _ => false)

example : hCount (VOQC.hadamardReduction sourceExample) = 6 := by decide +kernel
example : hCount (VOQC.hadamardReductionDnpm sourceExample) = 2 := by decide +kernel

example : VOQC.Respects (fun c t : Fin 4 => c < t) (VOQC.hadamardReduction third) := by
  apply VOQC.hadamardReduction_respects
  simp [third,VOQC.Respects,VOQC.GateAllowed]

example : ¬VOQC.Respects (fun c t : Fin 4 => c < t) (VOQC.hadamardReductionDnpm reversal) := by
  have he : VOQC.hadamardReductionDnpm reversal = [.cx 1 0 (by decide)] := by decide +kernel
  rw [he]
  simp [VOQC.Respects,VOQC.GateAllowed]

example : (VOQC.hadamardReduction first).channel = first.channel := VOQC.hadamardReduction_channel first
example : (VOQC.hadamardReductionDnpm sourceExample).channel = sourceExample.channel :=
  VOQC.hadamardReductionDnpm_channel sourceExample

example : VOQC.hadamardReductionRaw 2 [.h 1,.phase (1/2) 1,.h 1] =
    some [.phase (3/2) 1,.h 1,.phase (3/2) 1] := by decide +kernel
example : VOQC.hadamardReductionRaw 2 [.phase 0 2] = none := by decide +kernel
example : VOQC.hadamardReductionDnpmRaw 2 [.cx 1 1] = none := by decide +kernel

end VOQCTests.HadamardReduction
