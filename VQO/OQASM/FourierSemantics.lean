/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VQO.OQASM.Inverse
public import SQIR.Shor.Registers

/-! # Exact binary suffix phases for physical Fourier semantics -/

@[expose] public section
namespace VQO.OQASM
open scoped BigOperators
set_option backward.isDefEq.respectTransparency false

namespace Phase

/-- Finite dyadic phase interpretation is the established Fourier binary fraction. -/
theorem factor_ofBits {k : Nat} (bits : Fin k → Bool) :
    factor (ofBits bits) = SQIR.Examples.QFT.turn (SQIR.Examples.QFT.fraction bits) := by
  rw [ofBits, factor_natCast]
  have he := SQIR.Register.toBitVecBE_toNat bits
  change (BitVec.ofFnBE bits).toNat = SQIR.Examples.QFT.value bits at he
  rw [he, SQIR.Examples.QFT.fraction_value]

end Phase

/-- Zero padding preserves the binary-fraction ordering used by Fourier phases. -/
def padBits {n k : Nat} (bits : Fin n → Bool) (i : Fin k) : Bool :=
  if h : i.val < n then bits ⟨i.val, h⟩ else false

theorem fraction_padBits {n k : Nat} (bits : Fin n → Bool) (h : n ≤ k) :
    SQIR.Examples.QFT.fraction (padBits (k := k) bits) =
      SQIR.Examples.QFT.fraction bits := by
  induction n generalizing k with
  | zero => simp [SQIR.Examples.QFT.fraction, padBits]
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      have htail : (fun q : Fin k => padBits bits q.succ) =
          padBits (fun q : Fin n => bits q.succ) := by
        funext q
        unfold padBits
        by_cases hq : q.val < n
        · have hqs : q.succ.val < n + 1 := by simpa using hq
          simp only [hqs, dite_true, hq]
          rfl
        · simp [hq]
      rw [SQIR.Examples.QFT.fraction_succ, SQIR.Examples.QFT.fraction_succ,
        htail, ih _ (by omega)]
      simp [padBits]

theorem qftPhase_zero {k n : Nat} (bits : Fin (n + 1) → Bool) :
    qftPhase (k := k) (n + 1) bits 0 = Phase.ofBits (padBits bits) := by
  unfold qftPhase
  congr 1
  funext j
  simp [padBits]

/-- The first Fourier coordinate has exactly the binary fraction of the input word. -/
theorem qftPhase_factor_zero {k n : Nat} (bits : Fin (n + 1) → Bool)
    (h : n + 1 ≤ k) :
    Phase.factor (qftPhase (k := k) (n + 1) bits 0) =
      SQIR.Examples.QFT.turn (SQIR.Examples.QFT.fraction bits) := by
  rw [qftPhase_zero, Phase.factor_ofBits, fraction_padBits bits h]

/-- Removing the leading coordinate removes the same leading bit from every suffix. -/
theorem qftPhase_succ {k n : Nat} (bits : Fin (n + 1) → Bool) (i : Fin n) :
    qftPhase (k := k) (n + 1) bits i.succ =
      qftPhase n (fun q => bits q.succ) i := by
  unfold qftPhase
  congr 1
  funext j
  have hi : i.val < n := i.isLt
  have his : i.succ.val < n + 1 := i.succ.isLt
  simp only [hi, his, ite_true]
  by_cases hj : i.val + j.val < n
  · have hjs : i.succ.val + j.val < n + 1 := by simp only [Fin.val_succ]; omega
    simp only [hj, hjs, and_self, dite_true]
    congr 1
    apply Fin.ext
    simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  · have hjs : ¬i.succ.val + j.val < n + 1 := by simp only [Fin.val_succ]; omega
    simp only [hj, hjs, and_self, dite_false]

/-- A bounded prefix has the same phases whether read alone or in its whole register. -/
theorem qftPhase_prefix {k n b : Nat} (bits : Fin n → Bool)
    (hb : b ≤ n) (i : Fin b) :
    qftPhase (k := k) b bits (i.castLE hb) =
      qftPhase b (fun q : Fin b => bits (q.castLE hb)) i := by
  unfold qftPhase
  congr 1
  funext j
  simp only [Fin.val_castLE, i.isLt, ite_true]
  by_cases hj : i.val + j.val < b
  · have hjn : i.val + j.val < n := hj.trans_le hb
    simp [hj, hjn]
  · simp [hj]

end VQO.OQASM
