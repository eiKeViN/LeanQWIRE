/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.Shor.Registers

/-! # Shor register conventions and modular-arithmetic acceptance examples -/

@[expose] public section
namespace SQIRTests.ShorRegisters
open SQIR

/-- The QFT sample 13 has most-significant-first physical coordinates 1101. -/
example : Register.ofNatBE 4 13 = ![true,true,false,true] := by decide

/-- Arithmetic's least-significant-first representation is kept explicit. -/
example : Register.ofNatLE 4 13 = ![true,false,true,true] := by decide

/-- Width truncation is modulo 2^n, not modulo the algorithm's modulus. -/
example : Examples.QFT.value (Register.ofNatBE 4 35) = 3 := by decide

/-- The empty register is a genuine singleton representation. -/
example : Register.ofNatBE 0 37 = (fun _ : Fin 0 => false) := by decide

/-- The register adapter exposes the precise residue computed by a future multiplier circuit. -/
example : Examples.QFT.value
    (Register.mulModBE 15 2 (Register.ofNatBE 4 7)) = 14 := by decide

/-- Residue inputs below N remain exact when embedded in a wider 2^n basis. -/
example (x : Fin 15) : Examples.QFT.value (Register.ofFinBE 4 (by decide) x) = x.val :=
  Register.value_ofFinBE 4 (by decide) x

/-- Valid modular basis labels are exactly an injective finite subspace, not all 2^n strings. -/
example (x : Register 4) :
    x ∈ Set.range (Register.ofFinBE 4 (by decide : 15 ≤ 2^4)) ↔ Examples.QFT.value x < 15 :=
  Register.mem_range_ofFinBE 4 (by decide) x

/-- The CNOT action has a directly consumable numerical contract on actual register positions. -/
example (x : Register 4) :
    Examples.QFT.value (Register.cnot 0 3 (by decide) x) + (if x 3 then 1 else 0) =
      Examples.QFT.value x + (if x 3 ^^ x 0 then 1 else 0) := by
  simpa [Register.weightBE] using Register.value_cnot_balance (0 : Fin 4) 3 (by decide) x

/-- Existing equivalence transport suffices to move probability sums to finite integers. -/
example (f : Fin (2^4) → ℝ) :
    (∑ x : Register 4, f (Register.toFinBE 4 x)) = ∑ k, f k :=
  (Register.toFinBE 4).sum_comp f

end SQIRTests.ShorRegisters
