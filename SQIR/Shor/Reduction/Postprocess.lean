/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ForMathlib.Data.ZMod.Order

/-! # Checked classical factor extraction

This is the deterministic `Main.factor` consumer from the pinned Shor source.
Soundness does not require a candidate exponent to be the exact multiplicative
order. Successful sampling and exact-order recovery are separate obligations.
-/

@[expose] public section
namespace SQIR.Shor

/-- The mathematical output contract for a nontrivial divisor. -/
def ProperFactor (N d : Nat) : Prop := 1 < d ∧ d < N ∧ d ∣ N

/-- Source Main's cofactor-oriented output contract follows from the divisor interface. -/
theorem ProperFactor.exists_complement {N d : Nat} (h : ProperFactor N d) :
    ∃ c, 1 < c ∧ c < N ∧ N = c*d := by
  rcases h with ⟨hd1, hdN, hdvd⟩
  obtain ⟨c, hc⟩ := hdvd
  have hc0 : 0 < c := by
    by_contra hn
    have : c = 0 := by omega
    simp [this] at hc
    omega
  have hc1 : 1 < c := by
    by_contra hn
    have : c = 1 := by omega
    simp [this] at hc
    omega
  exact ⟨c, hc1, by nlinarith, by simpa [Nat.mul_comm] using hc⟩

/-- Try the minus gcd first and then the plus gcd, exactly as in source Main.factor. -/
def factor (a N r : Nat) : Option Nat :=
  let dMinus := Nat.gcd (a ^ (r/2) - 1) N
  let dPlus := Nat.gcd (a ^ (r/2) + 1) N
  if 1 < dMinus ∧ dMinus < N then some dMinus
  else if 1 < dPlus ∧ dPlus < N then some dPlus else none

/-- Every reported result is a proper factor, for every candidate exponent. -/
theorem factor_sound {a N r d : Nat} (h : factor a N r = some d) : ProperFactor N d := by
  dsimp only [factor] at h
  split at h
  · rename_i hm
    cases h
    exact ⟨hm.1, hm.2, Nat.gcd_dvd_right _ _⟩
  · split at h
    · rename_i hp
      cases h
      exact ⟨hp.1, hp.2, Nat.gcd_dvd_right _ _⟩
    · cases h

/-- The source's zero fallback cannot report a factor on the intended odd moduli. -/
theorem factor_zero_eq_none_of_odd (a : Nat) {N : Nat} (hN : Odd N) :
    factor a N 0 = none := by
  simp [factor, hN.coprime_two_left.gcd_eq_one]

/-- A known proper minus gcd guarantees success without a quantum or order hypothesis. -/
theorem factor_of_minus {a N r : Nat}
    (h : 1 < Nat.gcd (a^(r/2)-1) N ∧ Nat.gcd (a^(r/2)-1) N < N) :
    factor a N r = some (Nat.gcd (a^(r/2)-1) N) := by
  simp [factor, h]

/-- Either proper gcd suffices, even when the first candidate fails its range check. -/
theorem factor_isSome_iff (a N r : Nat) :
    (factor a N r).isSome ↔
      (1 < Nat.gcd (a^(r/2)-1) N ∧ Nat.gcd (a^(r/2)-1) N < N) ∨
      (1 < Nat.gcd (a^(r/2)+1) N ∧ Nat.gcd (a^(r/2)+1) N < N) := by
  by_cases hm : 1 < Nat.gcd (a^(r/2)-1) N ∧ Nat.gcd (a^(r/2)-1) N < N
  all_goals by_cases hp : 1 < Nat.gcd (a^(r/2)+1) N ∧ Nat.gcd (a^(r/2)+1) N < N
  all_goals simp [factor, hm, hp]

/-- A nontrivial square root of unity supplies the checked factor consumer directly. -/
theorem factor_of_nontrivial_root {a N r : Nat} (hN : 1 < N)
    (hsq : (a^(r/2))^2 % N = 1)
    (hone : a^(r/2) % N ≠ 1) (hneg : a^(r/2) % N ≠ N-1) :
    factor a N r = some (Nat.gcd (a^(r/2)-1) N) := by
  apply factor_of_minus
  simpa only [Nat.gcd_comm] using Nat.gcd_sub_one_proper_of_sq_mod hN hsq hone hneg

/-- A good multiplicative order feeds the exact source factor routine. -/
theorem factor_of_good_order {a N : Nat} (hN : 1 < N) (ha : a.Coprime N)
    (heven : Even (orderOf (a : ZMod N)))
    (hneg : a^(orderOf (a : ZMod N)/2) % N ≠ N-1) :
    factor a N (orderOf (a : ZMod N)) =
      some (Nat.gcd (a^(orderOf (a : ZMod N)/2)-1) N) := by
  apply factor_of_minus
  simpa only [Nat.gcd_comm] using ZMod.gcd_half_order_sub_one_proper hN ha heven hneg

/-- Fast executable version: modular exponentiation keeps intermediate numbers bounded. -/
def factorMod (a N r : Nat) : Option Nat :=
  let x := Nat.powMod a (r/2) N
  let dMinus := Nat.gcd (x+N-1) N
  let dPlus := Nat.gcd (x+1) N
  if 1 < dMinus ∧ dMinus < N then some dMinus
  else if 1 < dPlus ∧ dPlus < N then some dPlus else none

private theorem gcd_pred_mod (x N : Nat) (hx : 0 < x) (hN : 0 < N) :
    Nat.gcd (x-1) N = Nat.gcd (x%N+N-1) N := by
  apply Nat.ModEq.gcd_eq
  have h₁ : x ≡ x+N [MOD N] := by simp [Nat.ModEq]
  have h₂ : x+N ≡ x%N+N [MOD N] := by simp [Nat.ModEq]
  exact (h₁.sub_right (by omega) (by omega)).trans
    (h₂.sub_right (by omega) (by omega))

/-- The optimized implementation preserves the source algorithm's exact returned factor. -/
theorem factorMod_eq_factor {a N r : Nat} (ha : 0 < a) (hN : 0 < N) :
    factorMod a N r = factor a N r := by
  have hm := gcd_pred_mod (a^(r/2)) N (Nat.pow_pos ha) hN
  have hp : Nat.gcd (a^(r/2)+1) N = Nat.gcd (a^(r/2)%N+1) N := by
    apply Nat.ModEq.gcd_eq
    simp [Nat.ModEq]
  simp only [factorMod, Nat.powMod_def, factor, ← hm, ← hp]

/-- Every optimized output is a proper factor, even for malformed inputs and candidates. -/
theorem factorMod_sound {a N r d : Nat}
    (h : factorMod a N r = some d) : ProperFactor N d := by
  dsimp only [factorMod] at h
  split at h
  · rename_i hm
    cases h
    exact ⟨hm.1, hm.2, Nat.gcd_dvd_right _ _⟩
  · split at h
    · rename_i hp
      cases h
      exact ⟨hp.1, hp.2, Nat.gcd_dvd_right _ _⟩
    · cases h

/-- Search a finite candidate list in order, rejecting each unsuccessful factor extraction. -/
def firstFactor (a N : Nat) : List Nat → Option Nat
  | [] => none
  | r :: rs => (factor a N r).orElse (fun _ => firstFactor a N rs)

/-- Candidate enumeration can change without weakening the output contract. -/
theorem firstFactor_sound {a N d : Nat} (rs : List Nat)
    (h : firstFactor a N rs = some d) : ProperFactor N d := by
  induction rs generalizing d with
  | nil => cases h
  | cons r rs ih =>
    unfold firstFactor at h
    cases he : factor a N r with
    | none => simp only [he, Option.orElse] at h; exact ih h
    | some f =>
      simp only [he, Option.orElse] at h
      cases h
      exact factor_sound he

end SQIR.Shor
