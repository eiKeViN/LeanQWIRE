/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QWIRE.Composition.Combinators
public import QWIRE.Contexts.Gates.Basic
public import QWIRE.Ancilla.Prepare
public import QWIRE.Denotation.Classical

/-! # The parameterized Deutsch–Jozsa circuit interface

The source HOAS examples give well-typed networks with the extra oracle target either first or
last. Both interfaces are present here. The oracle is supplied as a typed circuit, with no
constant/balanced promise built into its type. The results establish the actual circuit's
composition, resource interface, classical output and ancilla contracts; they do not assert the
Deutsch–Jozsa decision theorem for an arbitrary supplied oracle.
-/

@[expose] public section

set_option maxRecDepth 4096

namespace QWIRE.Examples

abbrev djInputRegister (n : Nat) := Wire.qubit.tensorPow n
abbrev djOutputRegister (n : Nat) := Wire.bit.tensorPow n

/-- The initial all-zero computational-basis input register. -/
def djZero : (n : Nat) → (djInputRegister n).Basis
  | 0 => ()
  | n + 1 => (false, djZero n)

theorem prepareBasis_assertionFree (w : Wire) (hw : w.IsQuantum) (b : w.Basis) :
    (Circuit.prepareBasis w hw b).AssertionFree := by
  induction w with
  | unit => trivial
  | bit => exact hw.elim
  | qubit => trivial
  | tensor a d iha ihb => exact ⟨trivial, iha hw.1 b.1, ihb hw.2 b.2⟩

/-- Prepare `|+⟩^n ⊗ |-⟩` with the extra oracle target last. -/
noncomputable def deutschJozsaPreparation (n : Nat) :
    Circuit .unit (.tensor (djInputRegister n) .qubit) :=
  (Circuit.relabel (WireIso.unitLeft .unit).symm).seq
    (((Circuit.prepareBasis (djInputRegister n) (Wire.tensorPow_isQuantum (w := .qubit) trivial n) (djZero n)).par
      (.gate (.init true))).seq
      (((Gates.circuit Gates.H).inParMany n).par (Gates.circuit Gates.H)))

/-- Interfere and measure the input register, and discard the extra target after measurement. -/
noncomputable def deutschJozsaReadout (n : Nat) :
    Circuit (.tensor (djInputRegister n) .qubit) (djOutputRegister n) :=
  (((Gates.circuit Gates.H).inParMany n).par (.id .qubit)).seq
    ((((Circuit.gate .measure).inParMany n).par
      ((Circuit.gate .measure).seq (.gate .discard))).seq
      (.relabel (.unitRight (djOutputRegister n))))

/-- Deutsch–Jozsa network with the input register followed by the extra oracle target. -/
noncomputable def deutschJozsa (n : Nat)
    (oracle : Circuit (.tensor (djInputRegister n) .qubit)
      (.tensor (djInputRegister n) .qubit)) : Circuit .unit (djOutputRegister n) :=
  (deutschJozsaPreparation n).seq (oracle.seq (deutschJozsaReadout n))

/-- The alternative source interface puts the extra oracle target first. -/
noncomputable def deutschJozsaLeading (n : Nat)
    (oracle : Circuit (.tensor .qubit (djInputRegister n))
      (.tensor .qubit (djInputRegister n))) : Circuit .unit (djOutputRegister n) :=
  deutschJozsa n ((Circuit.relabel (.swap (djInputRegister n) .qubit)).seq
    (oracle.seq (.relabel (.swap .qubit (djInputRegister n)))))

theorem deutschJozsaPreparation_assertionFree (n : Nat) :
    (deutschJozsaPreparation n).AssertionFree := by
  exact ⟨trivial, ⟨prepareBasis_assertionFree _ _ _, trivial⟩,
    ⟨Circuit.inParMany_assertionFree (by trivial) n, trivial⟩⟩

theorem deutschJozsaReadout_assertionFree (n : Nat) :
    (deutschJozsaReadout n).AssertionFree := by
  exact ⟨⟨Circuit.inParMany_assertionFree (by trivial) n, trivial⟩,
    ⟨⟨Circuit.inParMany_assertionFree (by trivial) n, trivial, trivial⟩, trivial⟩⟩

theorem deutschJozsa_assertionFree (n : Nat)
    (oracle : Circuit (.tensor (djInputRegister n) .qubit)
      (.tensor (djInputRegister n) .qubit)) (h : oracle.AssertionFree) :
    (deutschJozsa n oracle).AssertionFree :=
  ⟨deutschJozsaPreparation_assertionFree n, h, deutschJozsaReadout_assertionFree n⟩

/-- Valid oracle cleanup composes with the algorithm's assertion-free preparation and readout. -/
theorem deutschJozsa_valid (n : Nat)
    (oracle : Circuit (.tensor (djInputRegister n) .qubit)
      (.tensor (djInputRegister n) .qubit)) (h : oracle.ValidAncilla) :
    (deutschJozsa n oracle).ValidAncilla :=
  (Circuit.validAncilla_of_assertionFree _ (deutschJozsaPreparation_assertionFree n)).seq
    (h.seq (Circuit.validAncilla_of_assertionFree _ (deutschJozsaReadout_assertionFree n)))

theorem deutschJozsa_outputClassical (n : Nat)
    (oracle : Circuit (.tensor (djInputRegister n) .qubit)
      (.tensor (djInputRegister n) .qubit)) (mode : Mode) (ρ : Matrix Unit Unit ℂ) :
    (djOutputRegister n).IsClassical ((deutschJozsa n oracle).denote mode ρ) :=
  Circuit.denote_isClassical _ _ (Wire.isClassical_of_isQuantum (w := .unit) trivial ρ)

/-- The supplied oracle is invoked exactly once between the preparation and readout maps. -/
theorem deutschJozsa_denote (n : Nat)
    (oracle : Circuit (.tensor (djInputRegister n) .qubit)
      (.tensor (djInputRegister n) .qubit)) (mode : Mode) :
    (deutschJozsa n oracle).denote mode =
      ((deutschJozsaReadout n).denote mode).comp
        ((oracle.denote mode).comp ((deutschJozsaPreparation n).denote mode)) := rfl

end QWIRE.Examples
