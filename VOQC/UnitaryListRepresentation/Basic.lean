/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VOQC.UnitaryListRepresentation.MatchingPrefix

/-! # Source list operations and the LCR loop optimizer

LCR performs real prefix/suffix matching on optimized double and triple loop bodies.
The arbitrary-iteration theorem cancels a unitary suffix in the projective semantic
relation. It applies to every phase-correct optimizer, including the concrete VOQC passes.
-/

@[expose] public section
namespace SQIR

def Circuit.repeat {n : Nat} (c : Circuit n) : Nat → Circuit n
  | 0 => []
  | k+1 => c ++ Circuit.repeat c k

@[simp] theorem Circuit.matrix_repeat {n : Nat} (c : Circuit n) (k : Nat) :
    Circuit.matrix (c.repeat k) = c.matrix ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [Circuit.repeat,Circuit.matrix_append,ih,pow_succ]

theorem Circuit.PhaseEquivalent.cancel_suffix {n : Nat} {a b r : Circuit n}
    (h : Circuit.PhaseEquivalent (a ++ r) (b ++ r)) : Circuit.PhaseEquivalent a b := by
  rcases h with ⟨z,hz,he⟩
  refine ⟨z,hz,?_⟩
  simp only [Circuit.matrix_append,Matrix.UnitaryGroup.mul_val] at he
  calc
    a.matrix.val = (r.matrix⁻¹).val * (r.matrix.val * a.matrix.val) := by
      rw [← Matrix.mul_assoc,← Matrix.UnitaryGroup.mul_val,inv_mul_cancel,
        Matrix.UnitaryGroup.one_val,Matrix.one_mul]
    _ = (r.matrix⁻¹).val * (z • (r.matrix.val * b.matrix.val)) := by rw [he]
    _ = z • b.matrix.val := by
      rw [Matrix.mul_smul,← Matrix.mul_assoc,← Matrix.UnitaryGroup.mul_val,inv_mul_cancel,
        Matrix.UnitaryGroup.one_val,Matrix.one_mul]

end SQIR

namespace VOQC.UnitaryList
open SQIR
set_option backward.isDefEq.respectTransparency false

theorem respects_append {n : Nat} (edge : Fin n → Fin n → Prop) (a b : Circuit n) :
    Respects edge (a ++ b) ↔ Respects edge a ∧ Respects edge b := by
  simp [Respects,or_imp,forall_and]

structure LCRResult {n : Nat} (body : Circuit n) (opt : Circuit n → Circuit n) where
  left : Circuit n
  center : Circuit n
  right : Circuit n
  double : Circuit.matrix (opt (opt body ++ opt body)) = Circuit.matrix (left ++ right)
  triple : Circuit.matrix (opt (opt body ++ opt body ++ opt body)) = Circuit.matrix (left ++ center ++ right)
  left_sublist : left.Sublist (opt body)
  right_sublist : right.Sublist (opt (opt body ++ opt body))
  center_sublist : center.Sublist (opt (opt body ++ opt body ++ opt body))

/-- The actual source LCR computation, with independently checkable decomposition equations. -/
def lcrCertified {n : Nat} (body : Circuit n) (opt : Circuit n → Circuit n) :
    Option (LCRResult body opt) := do
  let o := opt body
  let o₂ := opt (o ++ o)
  let m := matchingPrefix ∅ o o₂
  let p ← removePrefixCertified m.common (opt (o ++ o ++ o))
  let s ← removeSuffixCertified m.rightRest p.rest
  some ⟨m.common,s.rest,m.rightRest,m.right_correct,by
    rw [p.correct]
    simp only [Circuit.matrix_append]
    rw [s.correct]
    simp only [Circuit.matrix_append,mul_assoc],
    m.prefix_sublist,m.right_sublist,s.sublist.trans p.sublist⟩

theorem lcr_iteration {n : Nat} (body left center right : Circuit n)
    (h₂ : Circuit.PhaseEquivalent (left ++ right) (body.repeat 2))
    (h₃ : Circuit.PhaseEquivalent (left ++ center ++ right) (body.repeat 3)) (k : Nat) :
    Circuit.PhaseEquivalent (left ++ center.repeat k ++ right) (body.repeat (k+2)) := by
  have step : Circuit.PhaseEquivalent (body ++ left) (left ++ center) := by
    have h := ((Circuit.PhaseEquivalent.refl body).append h₂).trans
      (by simpa only [Circuit.repeat,List.append_nil,List.append_assoc] using h₃.symm)
    have h' : Circuit.PhaseEquivalent ((body ++ left) ++ right) ((left ++ center) ++ right) := by
      simpa only [List.append_assoc] using h
    exact h'.cancel_suffix
  induction k with
  | zero => simpa only [Circuit.repeat,List.append_nil] using h₂
  | succ k ih =>
    have hs := step.symm.append (Circuit.PhaseEquivalent.refl (center.repeat k ++ right))
    have hi := (Circuit.PhaseEquivalent.refl body).append ih
    have hs' : Circuit.PhaseEquivalent
        (left ++ center.repeat (k+1) ++ right) (body ++ (left ++ center.repeat k ++ right)) := by
      simpa only [Circuit.repeat,List.append_assoc] using hs
    have hi' : Circuit.PhaseEquivalent
        (body ++ (left ++ center.repeat k ++ right)) (body.repeat (k+1+2)) := by
      simpa only [Circuit.repeat,Nat.add_assoc] using hi
    exact hs'.trans hi'

theorem LCRResult.correct {n : Nat} {body : Circuit n} {opt : Circuit n → Circuit n}
    (r : LCRResult body opt) (hopt : ∀ c, Circuit.PhaseEquivalent (opt c) c) (k : Nat) :
    Circuit.PhaseEquivalent (r.left ++ r.center.repeat k ++ r.right) (body.repeat (k+2)) := by
  have ho := hopt body
  have h₂ := ((Circuit.PhaseEquivalent.of_matrix_eq r.double.symm).trans (hopt _)).trans
    (ho.append ho)
  have h₃ := ((Circuit.PhaseEquivalent.of_matrix_eq r.triple.symm).trans (hopt _)).trans
    ((ho.append ho).append ho)
  apply lcr_iteration body r.left r.center r.right
  · simpa only [Circuit.repeat,List.append_nil] using h₂
  · simpa only [Circuit.repeat,List.append_nil,List.append_assoc] using h₃

theorem LCRResult.respects {n : Nat} {body : Circuit n} {opt : Circuit n → Circuit n}
    (r : LCRResult body opt) (edge : Fin n → Fin n → Prop)
    (hopt : ∀ c, Respects edge c → Respects edge (opt c)) (hbody : Respects edge body) :
    Respects edge r.left ∧ Respects edge r.center ∧ Respects edge r.right := by
  have ho := hopt body hbody
  have h₂ := hopt (opt body ++ opt body) ((respects_append _ _ _).mpr ⟨ho,ho⟩)
  have h₃ := hopt (opt body ++ opt body ++ opt body)
    ((respects_append _ _ _).mpr ⟨(respects_append _ _ _).mpr ⟨ho,ho⟩,ho⟩)
  exact ⟨Hadamard.respects_sublist edge r.left_sublist ho,
    Hadamard.respects_sublist edge r.center_sublist h₃,
    Hadamard.respects_sublist edge r.right_sublist h₂⟩

end UnitaryList
open SQIR

/-- The source LCR output is a left boundary, repeated center, and right boundary. -/
def lcr {n : Nat} (body : Circuit n) (opt : Circuit n → Circuit n) :
    Option (Circuit n × Circuit n × Circuit n) :=
  (UnitaryList.lcrCertified body opt).map (fun r => (r.left,r.center,r.right))

theorem lcr_correct {n : Nat} {body left center right : Circuit n} {opt : Circuit n → Circuit n}
    (hopt : ∀ c, Circuit.PhaseEquivalent (opt c) c)
    (h : lcr body opt = some (left,center,right)) (k : Nat) :
    Circuit.PhaseEquivalent (left ++ center.repeat k ++ right) (body.repeat (k+2)) := by
  cases hc : UnitaryList.lcrCertified body opt with
  | none => simp [lcr,hc] at h
  | some r =>
    have he : (r.left,r.center,r.right) = (left,center,right) := by simpa [lcr,hc] using h
    have hl : r.left = left := congrArg (fun p => p.1) he
    have hm : r.center = center := congrArg (fun p => p.2.1) he
    have hr : r.right = right := congrArg (fun p => p.2.2) he
    simpa only [hl,hm,hr] using r.correct hopt k

theorem lcr_correct_n {n : Nat} {body left center right : Circuit n} {opt : Circuit n → Circuit n}
    (hopt : ∀ c, Circuit.PhaseEquivalent (opt c) c)
    (h : lcr body opt = some (left,center,right)) (iterations : Nat) (hi : 2 ≤ iterations) :
    Circuit.PhaseEquivalent (left ++ center.repeat (iterations-2) ++ right) (body.repeat iterations) := by
  have he := lcr_correct hopt h (iterations-2)
  simpa only [Nat.sub_add_cancel hi] using he

theorem lcr_respects {n : Nat} {body left center right : Circuit n} {opt : Circuit n → Circuit n}
    (edge : Fin n → Fin n → Prop) (hopt : ∀ c, Respects edge c → Respects edge (opt c))
    (hbody : Respects edge body) (h : lcr body opt = some (left,center,right)) :
    Respects edge left ∧ Respects edge center ∧ Respects edge right := by
  cases hc : UnitaryList.lcrCertified body opt with
  | none => simp [lcr,hc] at h
  | some r =>
    have he : (r.left,r.center,r.right) = (left,center,right) := by simpa [lcr,hc] using h
    have hl : r.left = left := congrArg (fun p => p.1) he
    have hm : r.center = center := congrArg (fun p => p.2.1) he
    have hr : r.right = right := congrArg (fun p => p.2.2) he
    simpa only [hl,hm,hr] using r.respects edge hopt hbody

end VOQC
