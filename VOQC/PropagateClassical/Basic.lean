/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VOQC.PropagateClassical.Unitary

/-! # Classical-state propagation through nested measured instruction lists

A known computational bit selects its next measurement branch. Measurements of another bit
retain both branches, and propagation continues past them exactly when both return the same
known value. The whole-program pass obtains its premises from actual measurements; no initial
classical-state assumption is made about its input density matrix.
-/

@[expose] public section
namespace VOQC.Classical
open SQIR
set_option backward.isDefEq.respectTransparency false

def mergeKnown : Option Bool → Option Bool → Option Bool
  | some a,some b => if a=b then some a else none
  | _,_ => none

@[simp] theorem mergeKnown_some (a b : Option Bool) (d : Bool) :
    mergeKnown a b = some d ↔ a = some d ∧ b = some d := by
  cases a <;> cases b <;> simp [mergeKnown]
  aesop

theorem Certificate.original_congr {n : Nat} {q : Fin n} {b : Bool}
    {A B B' : Channel n} {known : Option Bool} (h : Certificate q b B B' known)
    (he : A * Measurement.branch q b = B * Measurement.branch q b) :
    Certificate q b A B' known := by
  exact ⟨h.correct.trans he.symm,by simpa only [he] using h.known⟩

theorem Certificate.merge {n : Nat} {q : Fin n} {b : Bool}
    {A A' B B' : Channel n} {ka kb : Option Bool}
    (ha : Certificate q b A A' ka) (hb : Certificate q b B B' kb) :
    Certificate q b (A+B) (A'+B') (mergeKnown ka kb) := by
  constructor
  · simp only [add_mul,ha.correct,hb.correct]
  · intro d hd
    have hh := (mergeKnown_some ka kb d).mp hd
    simp only [add_mul,mul_add,ha.known d hh.1,hb.known d hh.2]

theorem branch_commute {n : Nat} (q r : Fin n) (a b : Bool) :
    Commute (Measurement.branch q a) (Measurement.branch r b) :=
  conj_commute _ _ (Measurement.projector_commute q r a b).eq

theorem branch_certificate {n : Nat} (q : Fin n) (b : Bool) (r : Fin n) (v : Bool) :
    Certificate q b (Measurement.branch r v) (Measurement.branch r v) (some b) := by
  constructor
  · rfl
  · intro d hd
    cases hd
    rw [← mul_assoc,(branch_commute q r b v).eq,mul_assoc]
    change Measurement.branch r v * ((Measurement.branch q b).comp (Measurement.branch q b)) = _
    rw [Measurement.branch_comp_branch]
    simp

/-- The selected outcome of remeasuring the known wire is the sole surviving branch. -/
theorem measure_selected {n : Nat} (q : Fin n) (b : Bool) (T F : Channel n) :
    (T * Measurement.branch q true + F * Measurement.branch q false) * Measurement.branch q b =
      (if b then T else F) * Measurement.branch q b := by
  cases b <;> simp [Module.End.mul_eq_comp,LinearMap.add_comp,LinearMap.comp_assoc,
    Measurement.branch_comp_branch]

/-- Propagate one known bit through a finite nested program, including its continuation. -/
def through {n : Nat} (q : Fin n) (b : Bool) : ComList n → ComList n × Option Bool
  | .nil => (.nil,some b)
  | .uc c tail =>
    let (out,known) := unitary q b c
    match known with
    | none => (.uc out tail,none)
    | some d => let (rest,final) := through q d tail; (.uc out rest,final)
  | .measure r t f tail =>
    if q=r then
      let (out,known) := if b then through q b t else through q b f
      match known with
      | none => (out.append tail,none)
      | some d => let (rest,final) := through q d tail; (out.append rest,final)
    else
      let (outT,knownT) := through q b t
      let (outF,knownF) := through q b f
      match mergeKnown knownT knownF with
      | none => (.measure r outT outF tail,none)
      | some d => let (rest,final) := through q d tail; (.measure r outT outF rest,final)

/-- Full selected-channel correctness together with evidence for the returned known bit. -/
theorem through_certificate {n : Nat} (q : Fin n) (b : Bool) (p : ComList n) :
    Certificate q b p.denote (through q b p).1.denote (through q b p).2 := by
  induction p generalizing b with
  | nil =>
    simp only [through,ComList.denote_nil]
    change Certificate q b 1 1 (some b)
    exact Certificate.identity q b
  | uc c tail ih =>
    cases hu : unitary q b c with
    | mk out known =>
      have hc := unitary_certificate q b c
      simp only [hu] at hc
      cases known with
      | none =>
        simpa only [through,hu,ComList.denote_uc,← Module.End.mul_eq_comp]
          using hc.stop tail.denote
      | some d =>
        cases ht : through q d tail with
        | mk rest final =>
          have hr := ih d
          simp only [ht] at hr
          simpa only [through,hu,ht,ComList.denote_uc,← Module.End.mul_eq_comp] using hc.chain hr
  | measure r t f tail iht ihf ihr =>
    by_cases hqr : q=r
    · subst r
      have hc : Certificate q b (if b then t.denote else f.denote)
          (if b then through q b t else through q b f).1.denote
          (if b then through q b t else through q b f).2 := by
        cases b
        · exact ihf false
        · exact iht true
      cases hs : (if b then through q b t else through q b f) with
      | mk out known =>
        simp only [hs] at hc
        have hm := hc.original_congr (measure_selected q b t.denote f.denote)
        cases known with
        | none =>
          simpa only [through,ite_true,hs,ComList.denote_append,ComList.denote_measure,
            ← Module.End.mul_eq_comp] using hm.stop tail.denote
        | some d =>
          cases ht : through q d tail with
          | mk rest final =>
            have hr := ihr d
            simp only [ht] at hr
            simpa only [through,ite_true,hs,ht,ComList.denote_append,ComList.denote_measure,
              ← Module.End.mul_eq_comp] using hm.chain hr
    · cases ht : through q b t with
      | mk outT knownT =>
        cases hf : through q b f with
        | mk outF knownF =>
          have hcT := iht b
          have hcF := ihf b
          simp only [ht] at hcT
          simp only [hf] at hcF
          have hm := ((branch_certificate q b r true).chain hcT).merge
            ((branch_certificate q b r false).chain hcF)
          cases hk : mergeKnown knownT knownF with
          | none =>
            rw [hk] at hm
            simpa only [through,hqr,ite_false,ht,hf,hk,ComList.denote_measure,
              ← Module.End.mul_eq_comp] using hm.stop tail.denote
          | some d =>
            rw [hk] at hm
            cases hr : through q d tail with
            | mk rest final =>
              have hrest := ihr d
              simp only [hr] at hrest
              simpa only [through,hqr,ite_false,ht,hf,hk,hr,ComList.denote_measure,
                ← Module.End.mul_eq_comp] using hm.chain hrest

theorem through_correct {n : Nat} (q : Fin n) (b : Bool) (p : ComList n) :
    (through q b p).1.denote.comp (Measurement.branch q b) =
      p.denote.comp (Measurement.branch q b) := (through_certificate q b p).correct

theorem through_known {n : Nat} (q : Fin n) (b : Bool) (p : ComList n) (d : Bool)
    (h : (through q b p).2 = some d) :
    (Measurement.branch q d).comp (p.denote.comp (Measurement.branch q b)) =
      p.denote.comp (Measurement.branch q b) := (through_certificate q b p).known d h

/-- Source whole-program pass, recursively revisiting optimized branches with bounded fuel. -/
def trackAux {n : Nat} : Nat → ComList n → ComList n
  | 0,p => p
  | _+1,.nil => .nil
  | fuel+1,.uc c tail => .uc c (trackAux fuel tail)
  | fuel+1,.measure q t f tail =>
    let (outT,knownT) := through q true t
    let (outF,knownF) := through q false f
    let t' := trackAux fuel outT
    let f' := trackAux fuel outF
    match mergeKnown knownT knownF with
    | none => .measure q t' f' (trackAux fuel tail)
    | some d => .measure q t' f' (trackAux fuel (through q d tail).1)

/-- Unconditional density-channel preservation: measurement supplies every classical premise. -/
theorem trackAux_correct {n : Nat} (fuel : Nat) (p : ComList n) :
    (trackAux fuel p).denote = p.denote := by
  induction fuel generalizing p with
  | zero => rfl
  | succ fuel ih =>
    cases p with
    | nil => rfl
    | uc c tail => simp only [trackAux,ComList.denote_uc,ih]
    | measure q t f tail =>
      cases ht : through q true t with
      | mk outT knownT =>
        cases hf : through q false f with
        | mk outF knownF =>
          have hcT := through_certificate q true t
          have hcF := through_certificate q false f
          simp only [ht] at hcT
          simp only [hf] at hcF
          have hm : outT.denote * Measurement.branch q true +
              outF.denote * Measurement.branch q false =
              t.denote * Measurement.branch q true + f.denote * Measurement.branch q false := by
            rw [hcT.correct,hcF.correct]
          cases hk : mergeKnown knownT knownF with
          | none =>
            simp only [trackAux,ht,hf,hk,ComList.denote_measure,← Module.End.mul_eq_comp,hm,ih]
          | some d =>
            have hknown := (mergeKnown_some knownT knownF d).mp hk
            have hselected : Measurement.branch q d *
                (t.denote * Measurement.branch q true + f.denote * Measurement.branch q false) =
                t.denote * Measurement.branch q true + f.denote * Measurement.branch q false := by
              rw [mul_add,hcT.known d hknown.1,hcF.known d hknown.2]
            simp only [trackAux,ht,hf,hk,ComList.denote_measure,← Module.End.mul_eq_comp,hm,ih]
            exact selected_congr _ _ _ _ hselected (through_certificate q d tail).correct

/-- Use the source operation-count fuel; an exhausted fuel budget is a semantics-preserving stop. -/
def track {n : Nat} (p : ComList n) : ComList n := trackAux p.countOps p

theorem track_correct {n : Nat} (p : ComList n) : (track p).denote = p.denote :=
  trackAux_correct p.countOps p

/-- Preservation holds on all complex matrices, including nonpositive off-diagonal inputs. -/
theorem track_apply {n : Nat} (p : ComList n) (rho : Matrix (Register n) (Register n) ℂ) :
    (track p).denote rho = p.denote rho := congrArg (fun E => E rho) (track_correct p)

end VOQC.Classical
