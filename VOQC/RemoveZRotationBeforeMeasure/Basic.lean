/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VOQC.RemoveZRotationBeforeMeasure.MeasurementPhase

/-! # Executable removal of phase rotations before a later measurement

Search stops at every interfering unitary or nested branch. As in the pinned source, one
candidate is considered per unitary block in a pass; both branches are optimized recursively.
-/

@[expose] public section
namespace VOQC
open SQIR
set_option backward.isDefEq.respectTransparency false

structure PhaseSplit {n} (input : Circuit n) where
  before : Circuit n
  gate : Gate n
  angle : ℚ
  q : Fin n
  after : Circuit n
  reconstruct : input = before ++ gate :: after
  phase : gate.matrix = (Gate.phase angle q).matrix

def nextPhase {n} : (input : Circuit n) → Option (PhaseSplit input)
  | [] => none
  | .phase a q :: t => some ⟨[],.phase a q,a,q,t,rfl,rfl⟩
  | .z q :: t => some ⟨[],.z q,1,q,t,rfl,by simp [Gate.matrix]⟩
  | g :: t => match nextPhase t with
      | none => none
      | some m => some ⟨g :: m.before,m.gate,m.angle,m.q,m.after,
          congrArg (List.cons g) m.reconstruct,m.phase⟩

private theorem remove_phase_block {n} (q : Fin n) (a : ℚ) (g : Gate n)
    (pre post : Circuit n) (tail : ComList n) (hg : g.matrix = (Gate.phase a q).matrix)
    (m : ComList.MeasurementMatch q (.uc post tail)) :
    (NUList.uc (pre ++ post) tail).denote = (NUList.uc (pre ++ g :: post) tail).denote := by
  have hcons : Circuit.channel (g :: post) = post.channel * phaseChannel q a := by
    change Circuit.channel ([g] ++ post) = _
    rw [Circuit.channel_append]
    congr 1
    simp only [Circuit.channel,Circuit.matrix_cons,Circuit.matrix_nil,one_mul,phaseChannel,hg]
  have hdead : (tail.denote * post.channel) * phaseChannel q a = tail.denote * post.channel := by
    simpa only [ComList.denote_uc,Module.End.mul_eq_comp] using nextMeasurement_phase_absorb q a (.uc post tail) m
  simp only [ComList.denote_uc,Circuit.channel_append,hcons]
  change tail.denote * (post.channel * pre.channel) =
    tail.denote * ((post.channel * phaseChannel q a) * pre.channel)
  simp only [← mul_assoc,hdead]

namespace ComList

def removeZBeforeMeasure {n} : ComList n → ComList n
  | .nil => .nil
  | .uc c t =>
      match nextPhase c with
      | none => .uc c (removeZBeforeMeasure t)
      | some m => match nextMeasurement m.q (.uc m.after t) with
          | none => .uc c (removeZBeforeMeasure t)
          | some _ => .uc (m.before ++ m.after) (removeZBeforeMeasure t)
  | .measure q t f s =>
      .measure q (removeZBeforeMeasure t) (removeZBeforeMeasure f) (removeZBeforeMeasure s)

/-- The actual pass preserves the density channel on every complex input matrix. -/
theorem removeZBeforeMeasure_correct {n} (p : ComList n) :
    (removeZBeforeMeasure p).denote = p.denote := by
  induction p with
  | nil => rfl
  | uc c t ih =>
    cases hp : nextPhase c with
    | none => simp only [removeZBeforeMeasure,hp,denote_uc,ih]
    | some m =>
      cases hm : nextMeasurement m.q (.uc m.after t) with
      | none => simp only [removeZBeforeMeasure,hp,hm,denote_uc,ih]
      | some hit =>
        simp only [removeZBeforeMeasure,hp,hm]
        calc
          _ = (NUList.uc (m.before ++ m.after) t).denote := by simp only [denote_uc,ih]
          _ = (NUList.uc (m.before ++ m.gate :: m.after) t).denote :=
            remove_phase_block m.q m.angle m.gate m.before m.after t m.phase hit
          _ = (NUList.uc c t).denote :=
            (congrArg (fun word : Circuit n => (NUList.uc word t).denote) m.reconstruct).symm
  | measure q t f s iht ihf ihs =>
    simp only [removeZBeforeMeasure,denote_measure,iht,ihf,ihs]

theorem removeZBeforeMeasure_countOps {n} (p : ComList n) :
    (removeZBeforeMeasure p).countOps = p.countOps := by
  induction p with
  | nil => rfl
  | uc c t ih =>
    cases hp : nextPhase c with
    | none => simp only [removeZBeforeMeasure,hp,NUList.countOps,ih]
    | some m => cases hm : nextMeasurement m.q (.uc m.after t) <;>
        simp only [removeZBeforeMeasure,hp,hm,NUList.countOps,ih]
  | measure q t f s iht ihf ihs =>
    simp only [removeZBeforeMeasure,NUList.countOps,iht,ihf,ihs]

end ComList

def removeZBeforeMeasure {n} := @ComList.removeZBeforeMeasure n

theorem removeZBeforeMeasure_channel {n} (p : ComList n) :
    (removeZBeforeMeasure p).denote = p.denote := ComList.removeZBeforeMeasure_correct p

end VOQC
