/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HeisenbergLogic.Automation.Check
public import HeisenbergLogic.Automation.Predicate
public import HeisenbergLogic.Measurement.Examples
public meta import HeisenbergLogic.Automation.Classical
public meta import HeisenbergLogic.Automation.Generators
public meta import HeisenbergLogic.Automation.Check
public meta import HeisenbergLogic.Automation.Predicate
public meta import HeisenbergLogic.Symbolic.Equality
public meta import HeisenbergLogic.Measurement.Examples

/-! # Certified measured-program automation regressions

The actual public verifier is exercised on unknown input states, overwritten classical
registers, impossible outcomes, unsupported transport, and empty-disjunction boundaries.
-/

@[expose] public section

namespace HeisenbergLogicTests.Automation

open HeisenbergLogic HeisenbergLogic.Measurement HeisenbergLogic.Stabilizer
open HeisenbergLogic.Automation

/-- Partial-register equality literals are incompatible. -/
theorem opposite_literals_exclusive :
    classicalEq (.conj (.reg 0 true) (.reg 0 false)) .falsity = true := by decide +kernel

/-- Their disjunction is not a tautology: an absent register satisfies neither literal. -/
theorem assigned_literals_not_exhaustive :
    classicalEq (.disj (.reg 0 true) (.reg 0 false)) .truth = false := by decide +kernel

/-- Boolean De Morgan equivalence retains the absent-store valuations too. -/
theorem demorgan_partial_store :
    classicalEq (.neg (.conj (.reg 0 true) (.reg 2 false)))
      (.disj (.neg (.reg 0 true)) (.neg (.reg 2 false))) = true := by decide +kernel

/-- Positive/negative lookup values are both considered by existential forgetting. -/
theorem forget_old_false : classicalEq (forget 0 (.reg 0 false)) .truth = true := by
  decide +kernel

/-- Forgetting one variable retains every other observed register requirement. -/
theorem forget_preserves_other_register :
    classicalEq (forget 0 (.conj (.reg 0 false) (.reg 2 true))) (.reg 2 true) = true := by
  decide +kernel

/-- A false individual assertion still needs an output witness for its zero vector. -/
theorem dead_branch_cannot_entail_empty_post :
    postCheck ([deadBranch] : List (GeneratorBranch 1)) [] = false := by decide +kernel

/-- A canonical zero assertion can entail any supplied nonempty disjunction. -/
theorem dead_branch_has_witness :
    postCheck ([deadBranch] : List (GeneratorBranch 1)) [⟨.truth, [PhasedPauli.atom 0 .x]⟩] =
      true := by decide +kernel

/-- Empty input assertions make the Hoare judgment vacuous without inventing a witness. -/
theorem empty_input_check :
    check (Program.measure (0 : Fin 1) 0) [] [] = true := by decide +kernel

/-- The actual measure-and-feedback reset accepts arbitrary quantum input. -/
theorem reset_certificate :
    finalize (Examples.reset (0 : Fin 1) 0) [⟨.truth, []⟩] [PhasedPauli.atom 0 .z] = true := by
  decide +kernel

/-- The closed certificate discharges the complete actual-program semantic judgment. -/
theorem reset_verified :
    MTriple (Examples.reset (0 : Fin 1) 0) (denote [⟨.truth, []⟩])
      (denote [⟨.truth, [PhasedPauli.atom 0 .z]⟩]) := finalize_sound reset_certificate

/-- A false reset postcondition is rejected for nonzero arbitrary inputs. -/
theorem wrong_reset_post_rejected :
    finalize (Examples.reset (0 : Fin 1) 0) [⟨.truth, []⟩] [PhasedPauli.atom 0 .x] = false := by
  decide +kernel

/-- Repeated writes are supported even when the overwritten bit occurs in the old condition. -/
theorem overwrite_certificate :
    finalize (Program.measure (0 : Fin 1) 0) [⟨.reg 0 false, [PhasedPauli.atom 0 .z]⟩]
      [PhasedPauli.atom 0 .z] = true := by decide +kernel

/-- The whole-program Clifford path remains directly reducible by the kernel. -/
theorem clifford_h_certificate :
    finalize (.unitary [SQIR.Gate.h (0 : Fin 1)])
      [⟨.truth, [PhasedPauli.atom 0 .z]⟩] [PhasedPauli.atom 0 .x] = true := by
  decide +kernel

/-- Unsupported rational phases fail on satisfiable generator assertions. -/
theorem unsupported_unitary_rejected :
    forward (.unitary [.phase (1/3) (0 : Fin 1)]) [⟨.truth, [PhasedPauli.atom 0 .x]⟩] = none := by
  decide +kernel

/-- Genuine additive T(X) cannot cross the monomial generator boundary. -/
theorem t_sum_generator_rejected :
    forward (.unitary [SQIR.Gate.T (0 : Fin 1)]) [⟨.truth, [PhasedPauli.atom 0 .x]⟩] = none := by
  simp only [forward, mapBranches, forwardBranch, unitaryBranch, forwardRowsClifford,
    forwardRows, Symbolic.forward_eq_reference]
  decide +kernel

/-- Repeated T collapses before row decoding, so valid phase rows are accepted. -/
theorem t_squared_generator_accepted :
    finalize (.unitary [SQIR.Gate.T (0 : Fin 1), SQIR.Gate.T 0])
      [⟨.truth, [PhasedPauli.atom 0 .x]⟩] [PhasedPauli.atom 0 .y] = true := by
  simp only [finalize, check, forward, mapBranches, forwardBranch, unitaryBranch,
    forwardRowsClifford, forwardRows, Symbolic.forward_eq_reference]
  decide +kernel

/-- Exact signed contradictions are retained as a canonical zero assertion, not erased. -/
theorem contradictory_input_preserves_witness :
    finalize (.measure (0 : Fin 1) 0)
      [⟨.truth, [⟨2, PauliString.identity 1⟩]⟩] [PhasedPauli.atom 0 .x] = true := by decide +kernel

/-- The exact same contradiction cannot certify an empty postcondition. -/
theorem contradiction_does_not_certify_empty :
    check (.measure (0 : Fin 1) 0) [⟨.truth, [⟨2, PauliString.identity 1⟩]⟩] [] = false := by
  decide +kernel

/-- General additive predicates accept the genuine two-term T(X) output. -/
theorem additive_t_predicate_accepted :
    QPredicate.check [SQIR.Gate.T (0 : Fin 1)] (.atom (Symbolic.Assertion.atom 0 .x))
      (.atom [(Symbolic.Coeff.invSqrt2, fun _ => .x),
        (Symbolic.Coeff.invSqrt2, fun _ => .y)]) = true := by
  rw [QPredicate.check_eq_reference]
  decide +kernel

/-- An incorrect T-output sign fails exact comparison. -/
theorem additive_t_wrong_sign_rejected :
    QPredicate.check [SQIR.Gate.T (0 : Fin 1)] (.atom (Symbolic.Assertion.atom 0 .x))
      (.atom [(Symbolic.Coeff.invSqrt2, fun _ => .x),
        (-Symbolic.Coeff.invSqrt2, fun _ => .y)]) = false := by
  rw [QPredicate.check_eq_reference]
  decide +kernel

/-- Intersection comparisons may reorder exact constraints. -/
theorem cap_reordering_accepted :
    QPredicate.check ([] : SQIR.Circuit 1)
      (.cap [Symbolic.Assertion.atom 0 .x, Symbolic.Assertion.atom 0 .z])
      (.cap [Symbolic.Assertion.atom 0 .z, Symbolic.Assertion.atom 0 .x]) = true := by
  rw [QPredicate.check_eq_reference]
  decide +kernel

/-- Disjunctive predicates propagate each arm through the actual circuit. -/
theorem cup_propagation_accepted :
    QPredicate.check [SQIR.Gate.h (0 : Fin 1)]
      (.cup (.atom (Symbolic.Assertion.atom 0 .x)) (.atom (Symbolic.Assertion.atom 0 .z)))
      (.cup (.atom (Symbolic.Assertion.atom 0 .z)) (.atom (Symbolic.Assertion.atom 0 .x))) = true := by
  rw [QPredicate.check_eq_reference]
  decide +kernel

/-- The computed additive predicate certificate yields the common semantic Hoare judgment. -/
theorem additive_t_predicate_verified :
    Predicate.Triple [SQIR.Gate.T (0 : Fin 1)]
      (QPredicate.atom (Symbolic.Assertion.atom 0 .x)).denote
      (QPredicate.atom [(Symbolic.Coeff.invSqrt2, fun _ => .x),
        (Symbolic.Coeff.invSqrt2, fun _ => .y)]).denote :=
  QPredicate.check_sound additive_t_predicate_accepted

/-- info: true -/
#guard_msgs in
#eval finalize (Examples.reset (0 : Fin 1) 0) [⟨.truth, []⟩] [PhasedPauli.atom 0 .z]

/-- info: false -/
#guard_msgs in
#eval classicalEq (.disj (.reg 0 true) (.reg 0 false)) .truth

end HeisenbergLogicTests.Automation
