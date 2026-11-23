/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import SQIR.Shor.QPEGeneral.Grid

/-! # Exact finite-grid regressions in order-finding form -/
namespace SQIRTests.ShorSamplingGrid
open SQIR.Shor.SamplingGrid

example : nearest 256 6 1 = 43 := by norm_num [nearest, round_eq]
example : nearest 256 6 3 = 128 := by norm_num [nearest, round_eq]
example : nearest 3 2 1 = 2 := by norm_num [nearest, round_eq]
example : nearest 1 1 0 = 0 := by norm_num [nearest, round_eq]

/-- Every order-six eigenphase has a distinct eight-bit sample. -/
example : Function.Injective (sample (Q := 256) (r := 6) (by decide) (by decide)) :=
  sample_injective (by decide) (by decide)

/-- A concrete sampled rational feeds the exact strict Legendre premise. -/
example : |(nearest 256 6 1 : ℝ)/256 - (1 : ℝ)/6| < 1/(2*(6 : ℝ)^2) :=
  by simpa using legendre_approximation (Q := 256) (r := 6) (j := 1) (by decide) (by decide)

end SQIRTests.ShorSamplingGrid
