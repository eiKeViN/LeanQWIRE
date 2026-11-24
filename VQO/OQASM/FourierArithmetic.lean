/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VQO.OQASM.FourierSemantics

/-! # Finite-word arithmetic behind Fourier suffix preservation -/

@[expose] public section
namespace VQO.OQASM
set_option backward.isDefEq.respectTransparency false

namespace Phase

def embedWord {k b : Nat} (v : BitVec b) : Phase k :=
  (v.toNat : Phase k) * (2 ^ (k - b) : Nat)

theorem scale_mod {k b : Nat} (hb : b ≤ k) (a : Nat) :
    ((a % 2 ^ b : Nat) : Phase k) * (2 ^ (k - b) : Nat) =
      (a : Phase k) * (2 ^ (k - b) : Nat) := by
  have hz : ((2 ^ b : Nat) : Phase k) * (2 ^ (k - b) : Nat) = 0 := by
    rw [← Nat.cast_mul, ← Nat.pow_add, Nat.add_sub_of_le hb]
    exact ZMod.natCast_self _
  have ha : (a : Phase k) = ((a % 2 ^ b : Nat) : Phase k) +
      ((2 ^ b : Nat) : Phase k) * ((a / 2 ^ b : Nat) : Phase k) := by
    simpa only [Nat.cast_add, Nat.cast_mul] using
      congrArg (fun n : Nat => (n : Phase k)) (Nat.mod_add_div a (2 ^ b)).symm
  calc
    _ = ((a % 2 ^ b : Nat) : Phase k) * (2 ^ (k - b) : Nat) +
        ((a / 2 ^ b : Nat) : Phase k) *
          (((2 ^ b : Nat) : Phase k) * (2 ^ (k - b) : Nat)) := by rw [hz]; simp
    _ = _ := by rw [ha]; ring

@[simp] theorem embedWord_zero {k b : Nat} : embedWord (k := k) (0 : BitVec b) = 0 := by
  simp [embedWord]

theorem embedWord_add {k b : Nat} (hb : b ≤ k) (a c : BitVec b) :
    embedWord (k := k) (a + c) = embedWord a + embedWord c := by
  rw [embedWord, BitVec.toNat_add, scale_mod hb]
  simp [embedWord, Nat.cast_add, add_mul]

theorem embedWord_neg {k b : Nat} (hb : b ≤ k) (a : BitVec b) :
    embedWord (k := k) (-a) = -embedWord a := by
  apply eq_neg_of_add_eq_zero_left
  rw [← embedWord_add hb, neg_add_cancel, embedWord_zero]

theorem embedWord_sub {k b : Nat} (hb : b ≤ k) (a c : BitVec b) :
    embedWord (k := k) (a - c) = embedWord a - embedWord c := by
  rw [sub_eq_add_neg, embedWord_add hb, embedWord_neg hb, sub_eq_add_neg]

theorem embedWord_ofNat {k b : Nat} (hb : b ≤ k) (a : Nat) :
    embedWord (k := k) (BitVec.ofNat b a) =
      (a : Phase k) * (2 ^ (k - b) : Nat) := by
  exact scale_mod hb a

theorem ofBits_shift {k : Nat} (bits : Fin k → Bool) (shift : Nat) :
    ofBits (fun j : Fin k =>
      if h : j.val + shift < k then bits ⟨j.val + shift, h⟩ else false) =
      ofBits bits * (2 ^ shift : Nat) := by
  have he : BitVec.ofFnBE (fun j : Fin k =>
      if h : j.val + shift < k then bits ⟨j.val + shift, h⟩ else false) =
      BitVec.ofFnBE bits <<< shift := by
    apply BitVec.eq_of_getMsbD_eq
    intro i hi
    rw [BitVec.getMsbD_ofFnBE _ ⟨i, hi⟩, BitVec.getMsbD_shiftLeft]
    by_cases hs : i + shift < k
    · simp only [hs, dite_true]
      exact (BitVec.getMsbD_ofFnBE bits ⟨i + shift, hs⟩).symm
    · simp only [hs, dite_false]
      exact (BitVec.getMsbD_of_ge _ _ (by omega)).symm
  simp only [ofBits, he, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
    ZMod.natCast_mod, Nat.cast_mul]

theorem ofBits_padBits {k b : Nat} (bits : Fin b → Bool) (hb : b ≤ k) :
    ofBits (padBits (k := k) bits) = embedWord (BitVec.ofFnBE bits) := by
  have hlen : b + (k - b) = k := Nat.add_sub_of_le hb
  have he : BitVec.ofFnBE (padBits (k := k) bits) =
      ((BitVec.ofFnBE bits ++ (0 : BitVec (k - b))).cast hlen) := by
    apply BitVec.eq_of_getMsbD_eq
    intro i hi
    rw [BitVec.getMsbD_ofFnBE _ ⟨i, hi⟩]
    simp only [BitVec.getMsbD_cast, BitVec.getMsbD_append]
    by_cases hib : i < b
    · simp only [padBits, hib, dite_true, not_le.mpr hib, ite_false]
      exact (BitVec.getMsbD_ofFnBE bits ⟨i, hib⟩).symm
    · simp [padBits, hib, le_of_not_gt hib]
  simp [ofBits, he, embedWord, Nat.shiftLeft_eq]

end Phase

theorem qftPhase_word_full {k b : Nat} (bits : Fin b → Bool) (hb : b ≤ k)
    (i : Fin b) : qftPhase (k := k) b bits i =
      Phase.embedWord (k := k) (BitVec.ofFnBE bits) * (2 ^ i.val : Nat) := by
  have he : qftPhase (k := k) b bits i = Phase.ofBits
      (fun j : Fin k => if h : j.val + i.val < k then
        padBits bits ⟨j.val + i.val, h⟩ else false) := by
    unfold qftPhase
    congr 1
    funext j
    simp only [i.isLt, ite_true, and_self]
    by_cases hij : i.val + j.val < b
    · have hki : i.val + j.val < k := by omega
      simp [hij, hki, padBits, Nat.add_comm]
    · simp [hij, padBits, Nat.add_comm]
  rw [he, Phase.ofBits_shift, Phase.ofBits_padBits bits hb]

def prefixWord {n b : Nat} (bits : Fin n → Bool) (hb : b ≤ n) : BitVec b :=
  BitVec.ofFnBE (fun i : Fin b => bits (i.castLE hb))

theorem qftPhase_word {k n b : Nat} (bits : Fin n → Bool) (hb : b ≤ n)
    (hk : b ≤ k) (i : Fin n) (hi : i.val < b) :
    qftPhase (k := k) b bits i =
      Phase.embedWord (k := k) (prefixWord bits hb) * (2 ^ i.val : Nat) := by
  have h := qftPhase_prefix (k := k) bits hb (⟨i.val, hi⟩ : Fin b)
  rw [qftPhase_word_full _ hk] at h
  exact h

def replacePrefix {n b : Nat} (bits : Fin n → Bool) (word : BitVec b)
    (i : Fin n) : Bool := if i.val < b then word.getMsbD i.val else bits i

@[simp] theorem prefixWord_replacePrefix {n b : Nat} (bits : Fin n → Bool)
    (hb : b ≤ n) (word : BitVec b) : prefixWord (replacePrefix bits word) hb = word := by
  apply BitVec.eq_of_getMsbD_eq
  intro i hi
  rw [prefixWord, BitVec.getMsbD_ofFnBE _ ⟨i, hi⟩]
  simp [replacePrefix, hi]

namespace Phase

theorem embedWord_step {k b q : Nat} (hb : b ≤ k) (hq : q + 1 ≤ b) :
    embedWord (k := k) (BitVec.ofNat b (2 ^ (b - (q + 1)))) = dyadic k (q + 1) := by
  rw [embedWord_ofNat hb, dyadic, ← Nat.cast_mul, ← Nat.pow_add]
  congr 1
  congr 1
  omega

theorem dyadic_mul_pow {k q i : Nat} (hq : q + 1 ≤ k) :
    dyadic k (q + 1) * (2 ^ i : Nat) =
      if i ≤ q then dyadic k (q + 1 - i) else 0 := by
  rw [dyadic, ← Nat.cast_mul, ← Nat.pow_add]
  by_cases hi : i ≤ q
  · rw [ite_eq_left hi, dyadic]
    congr 1
    congr 1
    omega
  · rw [ite_eq_right hi]
    have he : k - (q + 1) + i = k + (i - (q + 1)) := by omega
    rw [he, Nat.pow_add, Nat.cast_mul, ZMod.natCast_self, zero_mul]

end Phase

/-- Addition in the finite Fourier word is exactly the source SR suffix rotation. -/
theorem qftPhase_add_step {k n b q : Nat} (bits : Fin n → Bool)
    (hb : b ≤ n) (hk : b ≤ k) (hq : q < b) (i : Fin n) :
    qftPhase (k := k) b
      (replacePrefix bits (prefixWord bits hb + BitVec.ofNat b (2 ^ (b - (q + 1))))) i =
      if i.val ≤ q then qftPhase b bits i + Phase.dyadic k (q + 1 - i.val)
      else qftPhase b bits i := by
  by_cases hi : i.val < b
  · rw [qftPhase_word _ hb hk i hi, prefixWord_replacePrefix,
      Phase.embedWord_add hk, Phase.embedWord_step hk (by omega), add_mul,
      Phase.dyadic_mul_pow (by omega), qftPhase_word bits hb hk i hi]
    by_cases hiq : i.val ≤ q <;> simp [hiq]
  · have hiq : ¬i.val ≤ q := by omega
    simp [qftPhase, replacePrefix, hi, hiq]

/-- Subtraction gives the source inverse SR suffix rotation with the same bounds. -/
theorem qftPhase_sub_step {k n b q : Nat} (bits : Fin n → Bool)
    (hb : b ≤ n) (hk : b ≤ k) (hq : q < b) (i : Fin n) :
    qftPhase (k := k) b
      (replacePrefix bits (prefixWord bits hb - BitVec.ofNat b (2 ^ (b - (q + 1))))) i =
      if i.val ≤ q then qftPhase b bits i - Phase.dyadic k (q + 1 - i.val)
      else qftPhase b bits i := by
  by_cases hi : i.val < b
  · rw [qftPhase_word _ hb hk i hi, prefixWord_replacePrefix,
      Phase.embedWord_sub hk, Phase.embedWord_step hk (by omega), sub_mul,
      Phase.dyadic_mul_pow (by omega), qftPhase_word bits hb hk i hi]
    by_cases hiq : i.val ≤ q <;> simp [hiq]
  · have hiq : ¬i.val ≤ q := by omega
    simp [qftPhase, replacePrefix, hi, hiq]

end VQO.OQASM
