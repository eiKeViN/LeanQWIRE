/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VOQC.Main.Nam
public import VOQC.UnitaryListRepresentation.Basic

/-! # The actual Nam loop-optimization wrapper -/

@[expose] public section
namespace VOQC
open SQIR

def optimizeNamLcr {n : Nat} (body : Circuit n) : Option (Circuit n × Circuit n × Circuit n) :=
  lcr body optimizeNam

theorem optimizeNamLcr_correct {n : Nat} {body left center right : Circuit n}
    (h : optimizeNamLcr body = some (left,center,right)) (k : Nat) :
    (left ++ center.repeat k ++ right).PhaseEquivalent (body.repeat (k+2)) :=
  lcr_correct optimizeNam_phaseEquivalent h k

theorem optimizeNamLcr_correct_n {n : Nat} {body left center right : Circuit n}
    (h : optimizeNamLcr body = some (left,center,right)) (iterations : Nat) (hi : 2 ≤ iterations) :
    (left ++ center.repeat (iterations-2) ++ right).PhaseEquivalent (body.repeat iterations) :=
  lcr_correct_n optimizeNam_phaseEquivalent h iterations hi

theorem optimizeNamLcr_respects {n : Nat} {body left center right : Circuit n}
    (edge : Fin n → Fin n → Prop) (hb : Respects edge body)
    (h : optimizeNamLcr body = some (left,center,right)) :
    Respects edge left ∧ Respects edge center ∧ Respects edge right :=
  lcr_respects edge (fun c hc => optimizeNam_respects c edge hc) hb h

end VOQC
