/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.Shor.Arithmetic.Ripple
public import SQIR.Shor.ReversibleSymbolic

/-! # Native resource and physical-output contracts for the ripple circuits

The generic native compiler gives a conservative constant for controlled gates.
The resulting bound is linear in word width and applies to the executable
symbolic U3/CNOT instruction list, rather than to an abstract arithmetic oracle.
-/

@[expose] public section
namespace SQIR.Shor.Arithmetic.Ripple
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096

@[simp] theorem nativeBound_maj {m : Nat} (c b a : Fin m) :
    (maj c b a).nativeBound=255 := rfl
@[simp] theorem nativeBound_uma {m : Nat} (c b a : Fin m) :
    (uma c b a).nativeBound=255 := rfl

@[simp] theorem nativeBound_adder {m : Nat} (c : Fin m) (ps : List (Fin m×Fin m)) :
    (adder c ps).nativeBound=510*ps.length := by
  induction ps generalizing c with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨a,b⟩
    simp only [adder,Reversible.Circuit.nativeBound,nativeBound_maj,nativeBound_uma,ih,List.length_cons]
    omega

@[simp] theorem nativeBound_majorities {m : Nat} (c : Fin m) (ps : List (Fin m×Fin m)) :
    (majorities c ps).nativeBound=255*ps.length := by
  induction ps generalizing c with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨a,b⟩
    simp only [majorities,Reversible.Circuit.nativeBound,nativeBound_maj,ih,List.length_cons]
    omega

@[simp] theorem nativeBound_carryOracle {m : Nat} (c flag : Fin m) (ps : List (Fin m×Fin m)) :
    (carryOracle c flag ps).nativeBound=510*ps.length+15 := by
  simp only [carryOracle,Reversible.Circuit.nativeBound,nativeBound_majorities,
    Reversible.Circuit.nativeBound_inverse,Reversible.Circuit.cnot]
  omega

/-- Linear bound on the actual executable emitted adder instructions. -/
theorem adder_emitted_length {m : Nat} (c : Fin m) (ps : List (Fin m×Fin m))
    (h : (c::wires ps).Nodup) :
    ((adder c ps).compileSymbolic (valid_adder c ps h)).length≤510*ps.length := by
  simpa only [nativeBound_adder] using
    Reversible.Circuit.compileSymbolic_length_le (adder c ps) (valid_adder c ps h)

/-- Linear bound includes both carry computation and actual uncomputation. -/
theorem carryOracle_emitted_length {m : Nat} (c flag : Fin m) (ps : List (Fin m×Fin m))
    (h : (flag::c::wires ps).Nodup) :
    ((carryOracle c flag ps).compileSymbolic (valid_carryOracle c flag ps h)).length≤
      510*ps.length+15 := by
  simpa only [nativeBound_carryOracle] using
    Reversible.Circuit.compileSymbolic_length_le (carryOracle c flag ps) (valid_carryOracle c flag ps h)

/-- Full actual native state, its arithmetic target value and all restored spectators. -/
theorem adder_native_contract {m : Nat} (c : Fin m) (ps : List (Fin m×Fin m))
    (h : (c::wires ps).Nodup) (x : Register m) :
    ∃ y : Register m,
      ((adder c ps).compileSymbolic (valid_adder c ps h)).realize.matrix.val.mulVec (Pi.single x 1)=
        Pi.single y 1 ∧
      (∀q,q∉ps.map Prod.snd→y q=x q) ∧
      value (ps.map Prod.snd) y=
        (value (ps.map Prod.fst) x+value (ps.map Prod.snd) x+(x c).toNat)%2^ps.length := by
  exact ⟨(adder c ps).eval x,
    Reversible.Circuit.compileSymbolic_basis _ _ x,
    adder_frame c ps h x,adder_value c ps h x⟩

/-- Carry extraction has the exact clean native action, including every global phase. -/
theorem carryOracle_native_contract {m : Nat} (c flag : Fin m) (ps : List (Fin m×Fin m))
    (h : (flag::c::wires ps).Nodup) (x : Register m) :
    ((carryOracle c flag ps).compileSymbolic (valid_carryOracle c flag ps h)).realize.matrix.val.mulVec
      (Pi.single x 1)=Pi.single (Function.update x flag (x flag^^carryOut (x c) ps x)) 1 := by
  rw [Reversible.Circuit.compileSymbolic_basis,carryOracle_eval c flag ps h x]

end SQIR.Shor.Arithmetic.Ripple
