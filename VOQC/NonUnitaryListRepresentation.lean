/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.DensitySem.Program
public import SQIR.UnitarySem.Native
public import VOQC.UnitaryListRepresentation.Matching

/-! # Nested instruction lists for measured optimization

The nil/unitary/measurement constructors are list cons cells. Measurements contain their true
and false branch lists and the remaining list. Unit-only blocks may use any gate alphabet with
an actual unitary-program decoder; the rational instance is used by classical propagation.
-/

@[expose] public section
namespace VOQC
open SQIR

inductive NUList (n : Nat) (α : Type) where
  | nil
  | uc (body : α) (tail : NUList n α)
  | measure (q : Fin n) (whenTrue whenFalse tail : NUList n α)
  deriving Repr, DecidableEq

namespace NUList

def append {n α} : NUList n α → NUList n α → NUList n α
  | .nil, b => b
  | .uc u t, b => .uc u (append t b)
  | .measure q t f r, b => .measure q t f (append r b)

@[simp] theorem append_nil {n α} (a : NUList n α) : a.append .nil = a := by
  induction a <;> simp_all [append]

theorem append_assoc {n α} (a b c : NUList n α) :
    (a.append b).append c = a.append (b.append c) := by
  induction a <;> simp_all [append]

def countOps {n α} : NUList n α → Nat
  | .nil => 0
  | .uc _ t => 1 + t.countOps
  | .measure _ t f r => 1 + t.countOps + f.countOps + r.countOps

theorem countOps_append {n α} (a b : NUList n α) :
    (a.append b).countOps = a.countOps + b.countOps := by
  induction a <;> simp_all [append,countOps] <;> omega

def toProgram {n α} (decode : α → UnitaryProgram n) : NUList n α → Program n
  | .nil => .skip
  | .uc u t => .seq (.unitary (decode u)) (toProgram decode t)
  | .measure q t f r => .seq (.measure q (toProgram decode t) (toProgram decode f))
      (toProgram decode r)

noncomputable def eval {n α} (decode : α → UnitaryProgram n) (p : NUList n α) :=
  (p.toProgram decode).denote

@[simp] theorem eval_nil {n α} (decode : α → UnitaryProgram n) :
    (nil : NUList n α).eval decode = LinearMap.id := rfl

@[simp] theorem eval_uc {n α} (decode : α → UnitaryProgram n) (u : α) (t : NUList n α) :
    (uc u t).eval decode = (t.eval decode).comp (decode u).channel := rfl

@[simp] theorem eval_measure {n α} (decode : α → UnitaryProgram n) (q : Fin n)
    (t f r : NUList n α) :
    (measure q t f r).eval decode = (r.eval decode).comp
      ((t.eval decode).comp (Measurement.branch q true) +
        (f.eval decode).comp (Measurement.branch q false)) := rfl

theorem eval_append {n α} (decode : α → UnitaryProgram n) (a b : NUList n α) :
    (a.append b).eval decode = (b.eval decode).comp (a.eval decode) := by
  induction a with
  | nil => simp [append]
  | uc u t ih => simp only [append,eval_uc,ih,LinearMap.comp_assoc]
  | measure q t f r iht ihf ihr =>
    simp only [append,eval_measure,ihr,LinearMap.comp_assoc]

theorem eval_isCompletelyPositive {n α} (decode : α → UnitaryProgram n) (p : NUList n α) :
    (p.eval decode).IsCompletelyPositive := (p.toProgram decode).denote_isCompletelyPositive

theorem eval_isTracePreserving {n α} (decode : α → UnitaryProgram n) (p : NUList n α) :
    (p.eval decode).IsTracePreserving := (p.toProgram decode).denote_isTracePreserving

def mapBlocks {n α β} (f : α → β) : NUList n α → NUList n β
  | .nil => .nil
  | .uc u t => .uc (f u) (mapBlocks f t)
  | .measure q t e r => .measure q (mapBlocks f t) (mapBlocks f e) (mapBlocks f r)

/-- A proved block optimizer lifts through every branch and subsequent instruction. -/
theorem eval_mapBlocks {n α β} (d : α → UnitaryProgram n) (e : β → UnitaryProgram n)
    (f : α → β) (hf : ∀ u, (e (f u)).channel = (d u).channel) (p : NUList n α) :
    (p.mapBlocks f).eval e = p.eval d := by
  induction p <;> simp_all only [mapBlocks,eval_nil,eval_uc,eval_measure]

end NUList

@[simp] theorem circuit_channel_nil {n} :
    Circuit.channel ([] : Circuit n) = LinearMap.id := by
  ext ρ x y
  simp [Circuit.channel,MatrixMap.conj]

abbrev ComList (n : Nat) := NUList n (Circuit n)

noncomputable def NUList.denote {n} (p : ComList n) := NUList.eval Circuit.toProgram p

namespace ComList

open NUList

@[simp] theorem block_channel {n} (c : Circuit n) :
    c.toProgram.channel = c.channel := by
  unfold UnitaryProgram.channel Circuit.channel
  rw [Circuit.toProgram_matrix]

@[simp] theorem denote_nil {n} : (NUList.nil : ComList n).denote = LinearMap.id := rfl

@[simp] theorem denote_uc {n} (c : Circuit n) (p : ComList n) :
    (NUList.uc c p).denote = p.denote.comp c.channel := by
  simp only [denote,NUList.denote,NUList.eval_uc,block_channel]

@[simp] theorem denote_measure {n} (q : Fin n) (t f r : ComList n) :
    (NUList.measure q t f r).denote = r.denote.comp
      (t.denote.comp (Measurement.branch q true) + f.denote.comp (Measurement.branch q false)) := rfl

theorem denote_append {n} (a b : ComList n) :
    (a.append b).denote = b.denote.comp a.denote := NUList.eval_append _ _ _

def canonicalize {n} : ComList n → ComList n
  | .nil => .nil
  | .uc [] t => canonicalize t
  | .uc c t => match canonicalize t with
      | .uc d r => .uc (c ++ d) r
      | other => .uc c other
  | .measure q t f r => .measure q (canonicalize t) (canonicalize f) (canonicalize r)

theorem canonicalize_denote {n} (p : ComList n) : p.canonicalize.denote = p.denote := by
  induction p with
  | nil => rfl
  | uc c t ih =>
    cases c with
    | nil => simpa [canonicalize,denote_uc] using ih
    | cons g c =>
      simp only [canonicalize]
      split <;> rename_i he
      · simp only [denote_uc,Circuit.channel_append,← ih,he,LinearMap.comp_assoc]
      · simp only [denote_uc,ih]
  | measure q t f r iht ihf ihr => simp only [canonicalize,denote_measure,iht,ihf,ihr]

def fresh {n} (q : Fin n) : ComList n → Bool
  | .nil => true
  | .uc c t => decide (NoRef q c) && fresh q t
  | .measure r t f s => decide (q ≠ r) && fresh q t && fresh q f && fresh q s

def Fresh {n} (q : Fin n) (p : ComList n) : Prop := fresh q p = true

instance {n} (q : Fin n) (p : ComList n) : Decidable (Fresh q p) :=
  inferInstanceAs (Decidable (fresh q p = true))

@[simp] theorem fresh_nil {n} (q : Fin n) : Fresh q .nil := rfl
@[simp] theorem fresh_uc {n} (q : Fin n) (c : Circuit n) (t : ComList n) :
    Fresh q (.uc c t) ↔ NoRef q c ∧ Fresh q t := by simp [Fresh,fresh]
@[simp] theorem fresh_measure {n} (q r : Fin n) (t f s : ComList n) :
    Fresh q (.measure r t f s) ↔ q ≠ r ∧ Fresh q t ∧ Fresh q f ∧ Fresh q s := by
  simp [Fresh,fresh,and_assoc]

structure MeasurementMatch {n} (q : Fin n) (input : ComList n) where
  before : ComList n
  whenTrue : ComList n
  whenFalse : ComList n
  after : ComList n
  reconstruct : input = before.append (.measure q whenTrue whenFalse after)
  skipped : Fresh q before

/-- First measurement of q, stopping at every interfering unitary or nested branch. -/
def nextMeasurement {n} (q : Fin n) : (p : ComList n) → Option (MeasurementMatch q p)
  | .nil => none
  | .uc c t =>
      if hc : NoRef q c then
        match nextMeasurement q t with
        | none => none
        | some m => some ⟨.uc c m.before,m.whenTrue,m.whenFalse,m.after,
            by exact congrArg (NUList.uc c) m.reconstruct,(fresh_uc q c m.before).mpr ⟨hc,m.skipped⟩⟩
      else none
  | .measure r t f s =>
      if hqr : q = r then
        some ⟨.nil,t,f,s,by subst r; rfl,fresh_nil q⟩
      else if htf : Fresh q t ∧ Fresh q f then
        match nextMeasurement q s with
        | none => none
        | some m => some ⟨.measure r t f m.before,m.whenTrue,m.whenFalse,m.after,
            by exact congrArg (NUList.measure r t f) m.reconstruct,
            (fresh_measure q r t f m.before).mpr ⟨hqr,htf.1,htf.2,m.skipped⟩⟩
      else none

end ComList
end VOQC
