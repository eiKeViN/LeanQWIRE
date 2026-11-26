module

public import HeisenbergLogic.Symbolic.Field
public meta import HeisenbergLogic.Symbolic.Field

/-! # Exact division in the Clifford+T coefficient field -/

@[expose] public section
namespace HeisenbergLogicTests.Field
open HeisenbergLogic.Symbolic

/-- Inversion retains the imaginary sign. -/
theorem inverse_i : Coeff.inverse Coeff.i = -Coeff.i := by decide +kernel

/-- Inverting the irrational coefficient is exact in the same four-coordinate field. -/
theorem inverse_invSqrt2 : Coeff.inverse Coeff.invSqrt2 = Coeff.ofParts 0 1 0 0 := by
  decide +kernel

/-- Both quadratic extensions participate in a general complex denominator. -/
theorem mixed_division :
    Coeff.divide (Coeff.ofParts 1 2 3 4) (Coeff.ofParts 1 2 3 4) = 1 := by
  decide +kernel

/-- The inherited field convention at a zero denominator is explicit. -/
theorem division_zero : Coeff.divide Coeff.i 0 = 0 := by decide +kernel

/-- info: true -/
#guard_msgs in
#eval decide (Coeff.inverse Coeff.i = -Coeff.i)

end HeisenbergLogicTests.Field
