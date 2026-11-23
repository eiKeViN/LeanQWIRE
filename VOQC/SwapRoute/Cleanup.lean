/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VOQC.MappingValidation.Commutation

/-! # SWAP/CNOT cancellation through untouched instruction prefixes

The scan stops at the first instruction touching either operand. Recognized CX/SWAP pairs are
rewritten to the source's two-CNOT words; identical involutions are cancelled as well. Fuel
bounds the repeated syntactic scan. Every fuel value preserves the exact operator.
-/

@[expose] public section
namespace VOQC
open SQIR
set_option backward.isDefEq.respectTransparency false
variable {U : Type}

@[simp] theorem MapGate.cx_mul_self (eval : U → Matrix.unitaryGroup Bool ℂ) {n : Nat}
    (a b : Fin n) (hab : a ≠ b) :
    (MapGate.cx a b hab : MapGate U n).matrix eval * (MapGate.cx a b hab).matrix eval = 1 :=
  Gate.matrix_mul_self (.cx a b hab) rfl

@[simp] theorem MapGate.swap_mul_self (eval : U → Matrix.unitaryGroup Bool ℂ) {n : Nat}
    (a b : Fin n) (hab : a ≠ b) :
    (MapGate.swap a b hab : MapGate U n).matrix eval * (MapGate.swap a b hab).matrix eval = 1 := by
  change Layout.matrix (Equiv.swap a b) * Layout.matrix (Equiv.swap a b) = 1
  have hi : (Layout.matrix (Equiv.swap a b))⁻¹ = Layout.matrix (Equiv.swap a b) := by
    rw [← Layout.matrix_inv];simp
  calc
    _ = (Layout.matrix (Equiv.swap a b))⁻¹ * Layout.matrix (Equiv.swap a b) := by rw [hi]
    _ = 1 := inv_mul_cancel _

/-- The local source rewrites; operand-order symmetry of SWAP is checked explicitly. -/
def pairCancel {n : Nat} : MapGate U n → MapGate U n → Option (MapCircuit U n)
  | .cx a b _,.cx c d _ => if a=c ∧ b=d then some [] else none
  | .swap a b _,.swap c d _ =>
      if (a=c ∧ b=d) ∨ (a=d ∧ b=c) then some [] else none
  | .cx a b hab,.swap c d _ =>
      if (a=c ∧ b=d) ∨ (a=d ∧ b=c) then some [.cx b a hab.symm,.cx a b hab] else none
  | .swap a b _,.cx c d hcd =>
      if (a=c ∧ b=d) ∨ (a=d ∧ b=c) then some [.cx c d hcd,.cx d c hcd.symm] else none
  | _,_ => none

private theorem swap_cx_pair (eval : U → Matrix.unitaryGroup Bool ℂ) {n : Nat}
    (a b : Fin n) (hab : a ≠ b) :
    (MapGate.swap a b hab : MapGate U n).matrix eval * (MapGate.cx a b hab).matrix eval =
      MapCircuit.matrix eval [.cx b a hab.symm,.cx a b hab] := by
  simp only [MapGate.swap_matrix,MapCircuit.matrix_cons,MapCircuit.matrix_nil,one_mul,mul_assoc]
  rw [MapGate.cx_mul_self,mul_one]

private theorem cx_swap_pair (eval : U → Matrix.unitaryGroup Bool ℂ) {n : Nat}
    (a b : Fin n) (hab : a ≠ b) :
    (MapGate.cx a b hab : MapGate U n).matrix eval * (MapGate.swap a b hab).matrix eval =
      MapCircuit.matrix eval [.cx a b hab,.cx b a hab.symm] := by
  rw [MapGate.swap_matrix]
  simp only [MapCircuit.matrix_cons,MapCircuit.matrix_nil,one_mul]
  rw [← mul_assoc,← mul_assoc,MapGate.cx_mul_self,one_mul]

theorem pairCancel_sound (eval : U → Matrix.unitaryGroup Bool ℂ) {n : Nat}
    (g h : MapGate U n) (out : MapCircuit U n) (hc : pairCancel g h = some out) :
    out.matrix eval = h.matrix eval * g.matrix eval := by
  cases g with
  | single u q => simp [pairCancel] at hc
  | cx a b hab =>
    cases h with
    | single u q => simp [pairCancel] at hc
    | cx c d hcd =>
      simp only [pairCancel] at hc
      split_ifs at hc with he
      rcases he with ⟨rfl,rfl⟩
      cases hc
      simp
    | swap c d hcd =>
      simp only [pairCancel] at hc
      split_ifs at hc with he
      cases hc
      rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact (swap_cx_pair eval _ _ _).symm
      · simpa only [MapGate.matrix,Equiv.swap_comm] using (swap_cx_pair eval _ _ hab).symm
  | swap a b hab =>
    cases h with
    | single u q => simp [pairCancel] at hc
    | cx c d hcd =>
      simp only [pairCancel] at hc
      split_ifs at hc with he
      cases hc
      rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact (cx_swap_pair eval _ _ _).symm
      · simpa only [MapGate.matrix,Equiv.swap_comm] using (cx_swap_pair eval _ _ hcd).symm
    | swap c d hcd =>
      simp only [pairCancel] at hc
      split_ifs at hc with he
      cases hc
      rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · simp
      · simpa only [MapGate.matrix,MapCircuit.matrix_nil,Equiv.swap_comm] using (MapGate.swap_mul_self eval b a hcd).symm

structure TouchWindow (U : Type) (n : Nat) where
  before : MapCircuit U n
  gate : MapGate U n
  after : MapCircuit U n

/-- Locate the first instruction touching the given support, preserving the untouched prefix. -/
def nextTouch {n : Nat} (support : Finset (Fin n)) : MapCircuit U n → Option (TouchWindow U n)
  | [] => none
  | g::tail =>
    if Disjoint support g.support then do
      let r ← nextTouch support tail
      pure ⟨g::r.before,r.gate,r.after⟩
    else some ⟨[],g,tail⟩

theorem nextTouch_sound {n : Nat} (support : Finset (Fin n)) (input : MapCircuit U n)
    (out : TouchWindow U n) (h : nextTouch support input = some out) :
    input = out.before ++ out.gate :: out.after ∧
      ∀ g ∈ out.before, Disjoint support g.support := by
  induction input generalizing out with
  | nil => simp [nextTouch] at h
  | cons g tail ih =>
    simp only [nextTouch] at h
    split_ifs at h with hd
    · cases hr : nextTouch support tail with
      | none => simp [hr,Option.bind_eq_bind] at h
      | some r =>
        simp only [hr,Option.bind_eq_bind,Option.bind_some,Option.pure_def,Option.some.injEq] at h
        subst out
        have hi := ih r hr
        exact ⟨by simpa using congrArg (List.cons g) hi.1,
          by simpa only [List.mem_cons,forall_eq_or_imp] using And.intro hd hi.2⟩
    · cases h
      exact ⟨rfl,by simp⟩

/-- Try cancelling one head instruction across a support-disjoint prefix. -/
def cancelHead {n : Nat} (g : MapGate U n) (tail : MapCircuit U n) : Option (MapCircuit U n) := do
  let r ← nextTouch g.support tail
  let replacement ← pairCancel g r.gate
  pure (r.before ++ replacement ++ r.after)

theorem cancelHead_sound (eval : U → Matrix.unitaryGroup Bool ℂ) {n : Nat}
    (g : MapGate U n) (tail out : MapCircuit U n) (h : cancelHead g tail = some out) :
    out.matrix eval = MapCircuit.matrix eval (g::tail) := by
  unfold cancelHead at h
  cases hr : nextTouch g.support tail with
  | none => simp [hr,Option.bind_eq_bind] at h
  | some r =>
    simp only [hr,Option.bind_eq_bind,Option.bind_some] at h
    cases hp : pairCancel g r.gate with
    | none => simp [hp] at h
    | some replacement =>
      simp only [hp,Option.bind_some,Option.pure_def,Option.some.injEq] at h
      subst out
      have hscan := nextTouch_sound g.support tail r hr
      have hcomm := MapGate.commute_prefix eval g r.before hscan.2
      rw [hscan.1]
      simp only [MapCircuit.matrix_cons,MapCircuit.matrix_append,pairCancel_sound eval g r.gate replacement hp]
      simp only [mul_assoc]
      rw [hcomm.eq]

/-- Repeated cancellation, including pairs made visible by an earlier cancellation. -/
def cancelCnotsWithSwapsAux {n : Nat} : Nat → MapCircuit U n → MapCircuit U n
  | 0,c => c
  | _+1,[] => []
  | fuel+1,g::tail =>
    match cancelHead g tail with
    | some reduced => cancelCnotsWithSwapsAux fuel reduced
    | none => g :: cancelCnotsWithSwapsAux fuel tail

theorem cancelCnotsWithSwapsAux_sound (eval : U → Matrix.unitaryGroup Bool ℂ) {n : Nat}
    (fuel : Nat) (c : MapCircuit U n) :
    (cancelCnotsWithSwapsAux fuel c).matrix eval = c.matrix eval := by
  induction fuel generalizing c with
  | zero => rfl
  | succ fuel ih =>
    cases c with
    | nil => rfl
    | cons g tail =>
      simp only [cancelCnotsWithSwapsAux]
      cases hr : cancelHead g tail with
      | none => simp only [MapCircuit.matrix_cons,ih]
      | some reduced => exact (ih reduced).trans (cancelHead_sound eval g tail reduced hr)

/-- Source weighted fuel: a SWAP counts as its three eventual CNOTs. -/
def mappingFuel {n : Nat} (c : MapCircuit U n) : Nat :=
  (List.map (fun g => match g with | .swap _ _ _ => 3 | _ => 1) c).sum

def cancelCnotsWithSwaps {n : Nat} (c : MapCircuit U n) : MapCircuit U n :=
  cancelCnotsWithSwapsAux (mappingFuel c) c

theorem cancelCnotsWithSwaps_sound (eval : U → Matrix.unitaryGroup Bool ℂ) {n : Nat}
    (c : MapCircuit U n) : (cancelCnotsWithSwaps c).matrix eval = c.matrix eval :=
  cancelCnotsWithSwapsAux_sound eval (mappingFuel c) c

end VOQC
