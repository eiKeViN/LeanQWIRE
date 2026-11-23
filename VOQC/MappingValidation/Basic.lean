/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VOQC.MappingValidation.Commutation

/-! # Independent swap-removal translation validation

The normalizer interprets SWAPs as layout changes and rewrites every remaining physical operand
back to its logical label. The returned layouts are part of the exact semantic result.
-/

@[expose] public section
namespace VOQC
open SQIR
set_option backward.isDefEq.respectTransparency false

variable {U : Type}

structure Mapped (U : Type) (n : Nat) where
  gates : MapCircuit U n
  layout : Layout n

/-- Remove physical SWAPs, retaining their exact effect in the logical-to-physical layout. -/
def removeSwaps {n : Nat} : MapCircuit U n → Layout n → Mapped U n
  | [], lay => ⟨[],lay⟩
  | .single u q :: tail, lay =>
      let r := removeSwaps tail lay
      ⟨.single u (lay.symm q) :: r.gates,r.layout⟩
  | .cx c t h :: tail, lay =>
      let r := removeSwaps tail lay
      ⟨.cx (lay.symm c) (lay.symm t) (fun he => h (lay.symm.injective he)) :: r.gates,r.layout⟩
  | .swap a b _ :: tail, lay => removeSwaps tail (Layout.swapPhysical lay a b)

theorem MapGate.unmap_frame (eval : U → Matrix.unitaryGroup Bool ℂ) {n : Nat}
    (lay : Layout n) (g : MapGate U n) :
    g.matrix eval * Layout.matrix lay = Layout.matrix lay * (g.map lay⁻¹).matrix eval := by
  have he := MapGate.map_frame eval lay (g.map lay⁻¹)
  have hg : (g.map lay⁻¹).map lay = g := by
    simpa only [inv_inv] using MapGate.map_inv lay⁻¹ g
  rw [hg] at he
  exact he

/-- Independent normalizer soundness, with both input and output permutation frames retained. -/
theorem removeSwaps_sound (eval : U → Matrix.unitaryGroup Bool ℂ) {n : Nat}
    (c : MapCircuit U n) (lay : Layout n) :
    c.matrix eval * Layout.matrix lay =
      Layout.matrix (removeSwaps c lay).layout * (removeSwaps c lay).gates.matrix eval := by
  induction c generalizing lay with
  | nil => simp [removeSwaps]
  | cons g tail ih =>
    cases g with
    | single u q =>
      have hg := MapGate.unmap_frame eval lay (.single u q)
      simp only [MapGate.map] at hg
      change (MapGate.single u q).matrix eval * Layout.matrix lay =
        Layout.matrix lay * (MapGate.single u (lay.symm q)).matrix eval at hg
      simp only [removeSwaps,MapCircuit.matrix_cons]
      calc
        _ = MapCircuit.matrix eval tail * ((MapGate.single u q).matrix eval * Layout.matrix lay) := by simp only [mul_assoc]
        _ = MapCircuit.matrix eval tail * (Layout.matrix lay * (MapGate.single u (lay.symm q)).matrix eval) := by rw [hg]
        _ = _ := by rw [← mul_assoc,ih];simp only [mul_assoc]
    | cx c t h =>
      have hg := MapGate.unmap_frame eval lay (.cx c t h)
      simp only [MapGate.map] at hg
      change (MapGate.cx c t h).matrix eval * Layout.matrix lay =
        Layout.matrix lay * (MapGate.cx (lay.symm c) (lay.symm t)
          (fun he => h (lay.symm.injective he))).matrix eval at hg
      simp only [removeSwaps,MapCircuit.matrix_cons]
      calc
        _ = MapCircuit.matrix eval tail * ((MapGate.cx c t h).matrix eval * Layout.matrix lay) := by simp only [mul_assoc]
        _ = MapCircuit.matrix eval tail * (Layout.matrix lay *
            (MapGate.cx (lay.symm c) (lay.symm t) (fun he => h (lay.symm.injective he))).matrix eval) := by rw [hg]
        _ = _ := by rw [← mul_assoc,ih];simp only [mul_assoc]
    | swap a b h =>
      simpa only [removeSwaps,MapCircuit.matrix_cons,MapGate.matrix,
        Layout.matrix_swapPhysical,mul_assoc] using ih (Layout.swapPhysical lay a b)

/-- Exact instruction matching parametrized by the client's unary matcher. -/
def MapGate.matches (same : U → U → Bool) {n : Nat} : MapGate U n → MapGate U n → Bool
  | .single u a,.single v b => same u v && decide (a=b)
  | .cx a b _,.cx c d _ => decide (a=c ∧ b=d)
  | .swap a b _,.swap c d _ => decide (a=c ∧ b=d)
  | _,_ => false

theorem MapGate.matches_sound (eval : U → Matrix.unitaryGroup Bool ℂ)
    (same : U → U → Bool) (hsame : ∀ u v, same u v = true → eval u = eval v)
    {n : Nat} (g h : MapGate U n) (hm : g.matches same h = true) :
    g.matrix eval = h.matrix eval := by
  cases g <;> cases h <;> simp only [MapGate.matches] at hm <;> try contradiction
  · simp only [Bool.and_eq_true,decide_eq_true_eq] at hm
    rcases hm with ⟨hu,hq⟩
    subst_vars
    simp only [MapGate.matrix,hsame _ _ hu]
  · simp only [decide_eq_true_eq] at hm
    rcases hm with ⟨ha,hb⟩
    subst_vars
    rfl
  · simp only [decide_eq_true_eq] at hm
    rcases hm with ⟨ha,hb⟩
    subst_vars
    rfl

def matchLogical (same : U → U → Bool) {n : Nat} : MapCircuit U n → MapCircuit U n → Bool
  | [],[] => true
  | g::gs,h::hs => g.matches same h && matchLogical same gs hs
  | _,_ => false

theorem matchLogical_sound (eval : U → Matrix.unitaryGroup Bool ℂ)
    (same : U → U → Bool) (hsame : ∀ u v, same u v = true → eval u = eval v)
    {n : Nat} (a b : MapCircuit U n) (h : matchLogical same a b = true) :
    a.matrix eval = b.matrix eval := by
  induction a generalizing b with
  | nil => cases b <;> simp_all [matchLogical]
  | cons g tail ih =>
    cases b with
    | nil => simp [matchLogical] at h
    | cons k rest =>
      simp only [matchLogical,Bool.and_eq_true] at h
      simp only [MapCircuit.matrix_cons,MapGate.matches_sound eval same hsame g k h.1,ih rest h.2]

/-- Find a matching instruction through instructions with disjoint support only. -/
def pullMatch (same : U → U → Bool) {n : Nat} (needle : MapGate U n) :
    MapCircuit U n → Option (MapCircuit U n)
  | [] => none
  | g::tail =>
    if needle.matches same g then some tail
    else if Disjoint needle.support g.support then do
      let rest ← pullMatch same needle tail
      pure (g::rest)
    else none

theorem pullMatch_sound (eval : U → Matrix.unitaryGroup Bool ℂ)
    (same : U → U → Bool) (hsame : ∀ u v, same u v = true → eval u = eval v)
    {n : Nat} (needle : MapGate U n) (input rest : MapCircuit U n)
    (h : pullMatch same needle input = some rest) :
    input.matrix eval = rest.matrix eval * needle.matrix eval := by
  induction input generalizing rest with
  | nil => simp [pullMatch] at h
  | cons g tail ih =>
    simp only [pullMatch] at h
    split_ifs at h with hm hd
    · cases h
      simp only [MapCircuit.matrix_cons,MapGate.matches_sound eval same hsame needle g hm]
    · cases hr : pullMatch same needle tail with
      | none => simp [hr,Option.bind_eq_bind] at h
      | some r =>
        simp only [hr,Option.bind_eq_bind,Option.bind_some,Option.pure_def,Option.some.injEq] at h
        subst rest
        have hc := MapGate.matrix_commute eval needle g hd
        rw [MapCircuit.matrix_cons,ih r hr,MapCircuit.matrix_cons]
        simpa only [mul_assoc] using congrArg (fun z => MapCircuit.matrix eval r * z) hc.eq

/-- Source-style comparison permits only syntactic matches and support-disjoint reordering. -/
def matchCommuting (same : U → U → Bool) {n : Nat} : MapCircuit U n → MapCircuit U n → Bool
  | [],b => b.isEmpty
  | g::tail,b =>
    match pullMatch same g b with
    | none => false
    | some rest => matchCommuting same tail rest

theorem matchCommuting_sound (eval : U → Matrix.unitaryGroup Bool ℂ)
    (same : U → U → Bool) (hsame : ∀ u v, same u v = true → eval u = eval v)
    {n : Nat} (a b : MapCircuit U n) (h : matchCommuting same a b = true) :
    a.matrix eval = b.matrix eval := by
  induction a generalizing b with
  | nil => cases b <;> simp_all [matchCommuting]
  | cons g tail ih =>
    simp only [matchCommuting] at h
    cases hr : pullMatch same g b with
    | none => simp [hr] at h
    | some rest =>
      simp only [hr] at h
      rw [pullMatch_sound eval same hsame g b rest hr,MapCircuit.matrix_cons,ih rest h]

/-- Check two routed outputs independently of how either output was produced. -/
def checkSwapEquivalence (same : U → U → Bool) {n : Nat}
    (a b : MapCircuit U n) (inputA inputB : Layout n) : Option (Layout n × Layout n) :=
  let ra := removeSwaps a inputA
  let rb := removeSwaps b inputB
  if matchCommuting same ra.gates rb.gates then some (ra.layout,rb.layout) else none

/-- Accepted validation establishes equality after applying the independently computed frames. -/
theorem checkSwapEquivalence_sound (eval : U → Matrix.unitaryGroup Bool ℂ)
    (same : U → U → Bool) (hsame : ∀ u v, same u v = true → eval u = eval v)
    {n : Nat} (a b : MapCircuit U n) (inputA inputB finalA finalB : Layout n)
    (h : checkSwapEquivalence same a b inputA inputB = some (finalA,finalB)) :
    (Layout.matrix finalA)⁻¹ * a.matrix eval * Layout.matrix inputA =
      (Layout.matrix finalB)⁻¹ * b.matrix eval * Layout.matrix inputB := by
  unfold checkSwapEquivalence at h
  dsimp only at h
  split_ifs at h with hm
  · have he := matchCommuting_sound eval same hsame _ _ hm
    have hp := Option.some.inj h
    have ha := congrArg Prod.fst hp
    have hb := congrArg Prod.snd hp
    simp only at ha hb
    rw [← ha,← hb,mul_assoc,mul_assoc,removeSwaps_sound,removeSwaps_sound]
    simpa only [← mul_assoc,inv_mul_cancel,one_mul] using he

end VOQC
