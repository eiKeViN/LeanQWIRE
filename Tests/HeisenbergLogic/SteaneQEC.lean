/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HeisenbergLogic.Applications.SteaneQEC
public meta import HeisenbergLogic.Applications.EncodingCircuits
public meta import HeisenbergLogic.Applications.SteaneQEC.Definitions

/-! # Source measured Steane QEC regressions

The eight imported closed theorems concern actual complete programs and every retained
measurement branch. Small metadata and sign tests separately pin the source's error choices,
complemented syndrome convention, absent-store behavior, ancilla reset and branch multiplicity.
-/

@[expose] public section

namespace HeisenbergLogicTests.SteaneQEC

open HeisenbergLogic HeisenbergLogic.Measurement HeisenbergLogic.Stabilizer
open HeisenbergLogic.Applications.SteaneQEC

/-- Exactly the eight source basis/error selections are implemented. -/
theorem source_case_count : cases.length = 8 := by decide +kernel

/-- The source Y realization retains four actual gates, rather than one phase-quotiented row. -/
theorem source_error_lengths : cases.map (fun (b, e) => (b, e.length)) =
    [(false, 0), (false, 1), (false, 1), (false, 4),
      (true, 1), (true, 1), (true, 4), (true, 4)] := by decide +kernel

/-- Three X-syndrome and three Z-syndrome bits are actually extracted. -/
theorem syndrome_count : syndromeBlocks.length = 6 := by decide +kernel

set_option maxRecDepth 100000 in
/-- The source's complete feedback program retains all 64 operational measurement paths. -/
theorem retained_path_count : ((program []).trace (fun _ => none)).length = 64 := by
  decide +kernel

/-- A three-bit complementary sign store identifying one data position. -/
def positionStore (p : Fin 7) : Store :=
  fun i => if i < 3 then some (!(p.val + 1).testBit i) else none

/-- Syndrome decoding chooses exactly the indicated data wire, including bit order. -/
theorem syndrome_decoding (p q : Fin 7) :
    (syndromeCondition 0 q).eval (positionStore p) = decide (p = q) := by
  fin_cases p <;> fin_cases q <;> decide +kernel

/-- An absent classical register cannot accidentally select a correction. -/
theorem absent_syndrome (q : Fin 7) :
    (syndromeCondition 0 q).eval (fun _ => none) = false := by
  fin_cases q <;> decide +kernel

/-- All positive syndrome signs select no data correction. -/
theorem no_error_syndrome (q : Fin 7) :
    (syndromeCondition 0 q).eval (fun _ => some true) = false := by
  fin_cases q <;> decide +kernel

/-- Both logical targets require the eighth ancilla to return to its positive Z eigenspace. -/
theorem target_ancilla_reset (b : Bool) :
    ((target b).getLast (by cases b <;> decide)).code =
      (0, [.i, .i, .i, .i, .i, .i, .i, .z]) := by
  cases b <;> decide +kernel

/-- The input constraints keep seven zero ancillas while changing only the logical coordinate. -/
theorem input_logical_coordinate :
    (initial false).map PhasedPauli.code =
      (HeisenbergLogic.Applications.initialRows 8 false).map PhasedPauli.code ∧
    (initial true).map PhasedPauli.code =
      (HeisenbergLogic.Applications.initialRows 8 true).map PhasedPauli.code := by
  decide +kernel

/-- The eight source results are closed kernel certificates, without certificate hypotheses. -/
theorem every_source_certificate : cases.all (fun (b, e) => certificate b e) = true :=
  source_cases_checked

theorem actual_z_identity : MTriple (program []) (Automation.denote (precondition false))
    (Automation.denote [⟨.truth, target false⟩]) := z_id

theorem actual_z_z0 : MTriple (program [.z 0]) (Automation.denote (precondition false))
    (Automation.denote [⟨.truth, target false⟩]) := z_z0

theorem actual_z_x1 : MTriple (program [.x 1]) (Automation.denote (precondition false))
    (Automation.denote [⟨.truth, target false⟩]) := z_x1

theorem actual_z_y2 : MTriple (program (yError 2)) (Automation.denote (precondition false))
    (Automation.denote [⟨.truth, target false⟩]) := z_y2

theorem actual_x_z3 : MTriple (program [.z 3]) (Automation.denote (precondition true))
    (Automation.denote [⟨.truth, target true⟩]) := x_z3

theorem actual_x_x4 : MTriple (program [.x 4]) (Automation.denote (precondition true))
    (Automation.denote [⟨.truth, target true⟩]) := x_x4

theorem actual_x_y5 : MTriple (program (yError 5)) (Automation.denote (precondition true))
    (Automation.denote [⟨.truth, target true⟩]) := x_y5

theorem actual_x_y6 : MTriple (program (yError 6)) (Automation.denote (precondition true))
    (Automation.denote [⟨.truth, target true⟩]) := x_y6

/-- info: true -/
#guard_msgs in
#eval cases.length == 8 && syndromeBlocks.length == 6

/-- info: true -/
#guard_msgs in
#eval (List.finRange 7).all (fun q => !(syndromeCondition 0 q).eval (fun _ => none))

end HeisenbergLogicTests.SteaneQEC
