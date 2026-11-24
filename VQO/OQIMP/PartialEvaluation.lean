/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VQO.OQIMP.Evaluation

/-! # Partial evaluation of OQIMP classical factors

Quantum reads are unavailable to partial evaluation. The unchecked source helper
returns `none` for an out-of-bounds index; its checked sibling returns `.error`.
The correspondence below applies to arbitrary histories whose heads agree with
the classical store, rather than assuming the desired evaluation equation.
-/

@[expose] public section
namespace VQO.OQIMP

def parEvalFC (bv : BEnv) (size : Nat) (r : CStore) : Factor → Option Bits
  | .var x => do
      let re ← FMap.find x bv
      if isQ re then none else FMap.find (x, 0) r
  | .num t n => makeValue size t (some n)

def parEvalCFac (smap : QVar → Nat) (bv : BEnv) (size : Nat) (r : CStore) :
    CFac → Option (Value Bits)
  | .nor x => do let v ← parEvalFC bv size r x; pure (.value v)
  | .index x n => do
      let v ← parEvalFC bv size r n
      if bitsToNat v size < smap x then
        let re ← FMap.find x bv
        if isQ re then none else do
          let val ← FMap.find (x, bitsToNat v size) r
          pure (.value val)
      else none

def parEvalCFacCheck (smap : QVar → Nat) (bv : BEnv) (size : Nat) (r : CStore) :
    CFac → Option (Value Bits)
  | .nor x => do let v ← parEvalFC bv size r x; pure (.value v)
  | .index x n => do
      let v ← parEvalFC bv size r n
      if bitsToNat v size < smap x then
        let re ← FMap.find x bv
        if isQ re then none else do
          let val ← FMap.find (x, bitsToNat v size) r
          pure (.value val)
      else pure .error

def parFindVar (bv : BEnv) (size : Nat) (r : CStore) : CFac → Option (QVar × Nat)
  | .nor (.var x) => some (x, 0)
  | .nor (.num _ _) => none
  | .index x n => do let val ← parEvalFC bv size r n; pure (x, bitsToNat val size)

def parFindVarCheck (smap : QVar → Nat) (bv : BEnv) (size : Nat) (r : CStore) :
    CFac → Option (Value (QVar × Nat))
  | .nor (.var x) => some (.value (x, 0))
  | .nor (.num _ _) => none
  | .index x n => do
      let val ← parEvalFC bv size r n
      pure <| if bitsToNat val size < smap x then .value (x, bitsToNat val size) else .error

def qvarEq (smap : QVar → Nat) (bv : BEnv) (size : Nat) (r : CStore) (x y : CFac) :
    Option (Value Bool) := do
  let a ← parFindVarCheck smap bv size r x
  match a with
  | .error => pure .error
  | .value a => do
      let b ← parFindVarCheck smap bv size r y
      match b with
      | .error => pure .error
      | .value b => pure (.value (a == b))

/-- Pointwise head agreement; histories may contain any number of older values. -/
def ClassicalAgreement (bv : BEnv) (r : CStore) (s : Store) : Prop :=
  ∀ x t i, FMap.find x bv = some t → isQ t = false →
    (FMap.find (x, i) s).bind List.head? = FMap.find (x, i) r

/-- A compiler value update and a source history push preserve head agreement. -/
theorem ClassicalAgreement.push (h : ClassicalAgreement bv r s) (key : QVar × Nat)
    (v : Bits) (history : List Bits) :
    ClassicalAgreement bv (FMap.add key v r) (FMap.add key (v :: history) s) := by
  intro x t i ht hq
  by_cases hk : (x, i) = key
  · simp [hk]
  · simpa [FMap.find_add_of_ne _ _ _ _ hk] using h x t i ht hq

theorem parEvalFC_eq_semFactor (bv : BEnv) (size : Nat) (r : CStore) (s : Store)
    (h : ClassicalAgreement bv r s) (fc : Factor)
    (hc : ∀ x, fc = .var x → ∃ t, FMap.find x bv = some t ∧ isQ t = false) :
    parEvalFC bv size r fc = semFactor size s fc := by
  cases fc with
  | num t n => rfl
  | var x =>
    obtain ⟨t, ht, hq⟩ := hc x rfl
    simpa [parEvalFC, semFactor, ht, hq] using (h x t 0 ht hq).symm

/-- Any completed partial factor read is a genuine source factor read. -/
theorem parEvalFC_sound (hm : ClassicalAgreement bv r s)
    (h : parEvalFC bv size r fc = some v) : semFactor size s fc = some v := by
  cases fc with
  | num b n => exact h
  | var x =>
    cases ht : FMap.find x bv with
    | none => simp [parEvalFC, ht] at h
    | some t =>
      cases hq : isQ t
      · simpa [semFactor, hm x t 0 ht hq] using (by simpa [parEvalFC, ht, hq] using h : FMap.find (x, 0) r = some v)
      · simp [parEvalFC, ht, hq] at h

/-- Successful checked partial evaluation, including `.error`, agrees with history evaluation. -/
theorem parEvalCFacCheck_sound (hm : ClassicalAgreement bv r s)
    (h : parEvalCFacCheck smap bv size r fc = some out) : semCFac smap size s fc = some out := by
  cases fc with
  | nor f =>
    cases hv : parEvalFC bv size r f with
    | none => simp [parEvalCFacCheck, hv] at h
    | some v =>
      have hs := parEvalFC_sound hm hv
      simpa [parEvalCFacCheck, hv, semCFac, hs] using h
  | index x n =>
    cases hv : parEvalFC bv size r n with
    | none => simp [parEvalCFacCheck, hv] at h
    | some v =>
      have hn := parEvalFC_sound hm hv
      by_cases hb : bitsToNat v size < smap x
      · cases ht : FMap.find x bv with
        | none => simp [parEvalCFacCheck, hv, hb, ht] at h
        | some t =>
          cases hq : isQ t
          · have hc := hm x t (bitsToNat v size) ht hq
            simpa [parEvalCFacCheck, hv, hb, ht, hq, semCFac, hn, Option.bind_assoc, ← hc] using h
          · simp [parEvalCFacCheck, hv, hb, ht, hq] at h
      · simpa [parEvalCFacCheck, hv, hb, semCFac, hn] using h

/-- All constants, including fixed-point reversal and Boolean cuts, correspond. -/
@[simp] theorem parEvalFC_num_eq_semFactor (bv : BEnv) (size : Nat) (r : CStore)
    (s : Store) (b : BType) (n : Bits) :
    parEvalFC bv size r (.num b n) = semFactor size s (.num b n) := rfl

theorem parEvalCFacCheck_nor_eq_semCFac (smap : QVar → Nat) (bv : BEnv) (size : Nat)
    (r : CStore) (s : Store) (h : ClassicalAgreement bv r s) (fc : Factor)
    (hc : ∀ x, fc = .var x → ∃ t, FMap.find x bv = some t ∧ isQ t = false) :
    parEvalCFacCheck smap bv size r (.nor fc) = semCFac smap size s (.nor fc) := by
  simp only [parEvalCFacCheck, semCFac, parEvalFC_eq_semFactor bv size r s h fc hc]

theorem parEvalCFacCheck_index_eq_semCFac (smap : QVar → Nat) (bv : BEnv) (size : Nat)
    (r : CStore) (s : Store) (h : ClassicalAgreement bv r s) (x : QVar) (n : Factor)
    (hc : ∀ y, n = .var y → ∃ t, FMap.find y bv = some t ∧ isQ t = false)
    (hx : ∃ t, FMap.find x bv = some t ∧ isQ t = false) :
    parEvalCFacCheck smap bv size r (.index x n) = semCFac smap size s (.index x n) := by
  obtain ⟨t, ht, hq⟩ := hx
  simp only [parEvalCFacCheck, semCFac, parEvalFC_eq_semFactor bv size r s h n hc]
  cases e : semFactor size s n with
  | none => rfl
  | some v =>
    simp [ht, hq, ← h x t (bitsToNat v size) ht hq, Option.bind_assoc]

end VQO.OQIMP
