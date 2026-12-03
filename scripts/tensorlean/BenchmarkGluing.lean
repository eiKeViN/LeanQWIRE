/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TensorLean

/-!
# Finite vertex-identification benchmark

Run `lake env lean --run scripts/tensorlean/BenchmarkGluing.lean` from the repository root.
Both paths enumerate the same native quotient of a chain of vertex identifications.
The baseline uses the recursive relation decision directly. The cached path builds finite
relation tables and shares the final table throughout quotient enumeration. Each run checks
that exactly one vertex class remains, then prints elapsed execution time in milliseconds.
These are execution measurements with existing imports, not cold-build or memory measurements.
-/

namespace TensorLean.Benchmarks.Gluing

open Setoid.FiniteGenerated

/-- A connected chain with `n` pairs and `n + 1` distinct initial vertices. -/
def chain (n : ℕ) : List (Fin (n + 1) × Fin (n + 1)) :=
  List.ofFn (fun i : Fin n => (i.castSucc, i.succ))

/-- Explicitly select the original recursively evaluated generated-relation decision. -/
def baselineCard (n : ℕ) : ℕ :=
  @Fintype.card (Carrier (chain n))
    (@Quotient.fintype (Fin (n + 1)) inferInstance (setoid (chain n))
      (setoidDecidable (chain n)))

/-- Select finite-table decisions with one table shared by the complete enumeration. -/
def cachedCard (n : ℕ) : ℕ :=
  @Fintype.card (Carrier (chain n)) (finiteCarrierFintype (chain n))

/-- Time the actual quotient enumeration, checking its expected class count first. -/
def measure (mode : String) (count : ℕ → ℕ) (n : ℕ) : IO Unit := do
  let started ← IO.monoMsNow
  let actual := count n
  unless actual = 1 do
    throw (IO.userError s!"{mode}: chain of {n} pairs has {actual} classes; expected 1")
  let elapsed := (← IO.monoMsNow) - started
  IO.println s!"{mode},{n},{n + 1},{actual},{elapsed}"

end TensorLean.Benchmarks.Gluing

def main : IO Unit := do
  IO.println "mode,pairs,vertices,classes,elapsed_ms"
  for n in [4, 8, 12] do
    TensorLean.Benchmarks.Gluing.measure "baseline" TensorLean.Benchmarks.Gluing.baselineCard n
  for n in [4, 8, 12, 20, 32] do
    TensorLean.Benchmarks.Gluing.measure "cached" TensorLean.Benchmarks.Gluing.cachedCard n
