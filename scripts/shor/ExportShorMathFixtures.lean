import SQIR.Shor.ContFrac.RegisterRecovery
import Lean.Data.Json.Basic

/-! Export actual executable math APIs for an independent exact-arithmetic checker. -/
open Lean SQIR SQIR.Shor

def fixture (a N r m j : Nat) : Json :=
  let sample := SamplingGrid.nearest (2^m) r j
  Json.mkObj [("base", toJson a), ("modulus", toJson N), ("phaseDenominator",toJson r),
    ("precision",toJson m), ("phaseNumerator",toJson j), ("sample",toJson sample),
    ("registerValue",toJson (Examples.QFT.value (Register.ofNatBE m sample))),
    ("denominators",toJson (ContinuedFraction.candidatesAtPrecision sample m)),
    ("recovered",toJson (ContinuedFraction.recoverOrder sample m a N)),
    ("factor",toJson (postprocess a N m sample))]

def main (args : List String) : IO Unit := do
  let path ← match args with
    | [path] => pure path
    | _ => throw (IO.userError "Usage: lake env lean --run scripts/shor/ExportShorMathFixtures.lean OUTPUT.json")
  let mut rows : Array Json := #[]
  for m in List.range 9 do
    for r in List.range' 1 20 do
      if r ≤ 2^m then
        for j in List.range r do
          rows := rows.push (fixture 2 21 r m j)
  for N in [15,21,33,35] do
    for a in List.range' 1 (N-1) do
      if Nat.gcd a N == 1 then
        let r := ((List.range' 1 N).find? (fun r => Nat.powMod a r N == 1)).getD 0
        if r == 0 then throw (IO.userError "Fixture generation failed to find order")
        let m := 2*Nat.log2 N+2
        for j in List.range r do
          rows := rows.push (fixture a N r m j)
  IO.FS.writeFile path (Json.arr rows).compress
  IO.println s!"Exported {rows.size} actual Shor math fixtures"
