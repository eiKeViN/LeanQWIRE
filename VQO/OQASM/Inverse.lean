/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VQO.OQASM.Typing
public import Mathlib.Tactic

/-! # Exact symbolic Fourier inversion

The inverse reads the finite binary fraction. Its contracts require the source
normal/Fourier mode invariants; arbitrary equatorial products are not assigned
an unsound Boolean inverse.
-/

@[expose] public section
namespace VQO.OQASM
set_option backward.isDefEq.respectTransparency false

theorem qftPhase_read_prefix {k n b : Nat} (bits : Fin n → Bool)
    (i : Fin n) (hi : i.val < b) (hb : b < k) :
    State.phaseBit (qftPhase (k := k) b bits ⟨0, by omega⟩) i.val = bits i := by
  have hik : i.val < k := hi.trans hb
  have hb0 : 0 < b := by omega
  simp [State.phaseBit, qftPhase, hik, hb0, hi, i.isLt]

theorem qftPhase_read_tail {k n b : Nat} (bits : Fin n → Bool)
    (i : Fin n) (hi : b ≤ i.val) (hk : 0 < k) :
    State.phaseBit (qftPhase (k := k) b bits i) 0 = bits i := by
  simp [State.phaseBit, qftPhase, not_lt.mpr hi, hk]

namespace State

theorem hadamard_nor_inverse {k : Nat} (hk : 0 < k) (b : Bool) (p : Phase k) :
    hadamard (hadamard (.nor b p)) = .nor b p := by
  simp [hadamard, phaseBit, hk]

theorem firstRelative_turnQft {k r b : Nat} {sizes : Fin r → Nat}
    (s : State k sizes) (reg : Fin r) (hb : 0 < b) (hsize : b ≤ sizes reg)
    (hnor : ∀ i, ∃ bit phase, s ⟨reg, i⟩ = .nor bit phase) :
    firstRelative (turnQft s reg b) reg =
      qftPhase b (fun j => (s ⟨reg, j⟩).bit) ⟨0, by omega⟩ := by
  have hn : 0 < sizes reg := by omega
  simp only [firstRelative, dite_eq_left hn, turnQft, updateRegister_same]
  obtain ⟨bit, phase, hp⟩ := hnor ⟨0, hn⟩
  simp [hp, hb, Val.relative]

/-- QFT followed by its symbolic inverse restores every local scalar phase. -/
theorem turnRqft_turnQft {k r b : Nat} {sizes : Fin r → Nat}
    (s : State k sizes) (reg : Fin r) (hb : b < k) (hsize : b ≤ sizes reg)
    (hnor : ∀ i, ∃ bit phase, s ⟨reg, i⟩ = .nor bit phase) :
    turnRqft (turnQft s reg b) reg b = s := by
  funext p
  rcases p with ⟨y, i⟩
  by_cases hyr : y = reg
  · subst y
    obtain ⟨bit, phase, hval⟩ := hnor i
    simp only [turnRqft, updateRegister_same]
    by_cases hi : i.val < b
    · rw [ite_eq_left hi]
      rw [firstRelative_turnQft s reg (by omega) hsize hnor]
      rw [qftPhase_read_prefix _ i hi hb]
      simp [turnQft, hi, hval, Val.phase, Val.bit]
    · rw [ite_eq_right hi]
      simpa [turnQft, hi, hval] using hadamard_nor_inverse (by omega) bit phase
  · simp [turnRqft, turnQft, hyr]

/-- A consistent Phi register has a Boolean inverse and reconstructs exactly. -/
theorem turnQft_turnRqft {k r b : Nat} {sizes : Fin r → Nat}
    (s : State k sizes) (reg : Fin r) (hb : b < k) (_hsize : b ≤ sizes reg)
    (hphi : ∀ i, ∃ phase relative, s ⟨reg, i⟩ = .phi phase relative)
    (bits : Fin (sizes reg) → Bool)
    (hrel : ∀ i, (s ⟨reg, i⟩).relative = qftPhase b bits i) :
    turnQft (turnRqft s reg b) reg b = s := by
  have hdecode (i : Fin (sizes reg)) : (turnRqft s reg b ⟨reg, i⟩).bit = bits i := by
    simp only [turnRqft, updateRegister_same]
    by_cases hi : i.val < b
    · rw [ite_eq_left hi]
      have hn : 0 < sizes reg := by omega
      simp only [Val.bit, firstRelative, dite_eq_left hn]
      rw [hrel]
      exact qftPhase_read_prefix bits i hi hb
    · obtain ⟨phase, relative, hval⟩ := hphi i
      rw [ite_eq_right hi, hval]
      simp only [hadamard, Val.bit]
      have hr := hrel i
      simp only [hval, Val.relative] at hr
      rw [hr]
      exact qftPhase_read_tail bits i (by omega) (by omega)
  funext p
  rcases p with ⟨y, i⟩
  by_cases hyr : y = reg
  · subst y
    obtain ⟨phase, relative, hval⟩ := hphi i
    have hr := hrel i
    simp only [hval, Val.relative] at hr
    simp only [turnQft, updateRegister_same]
    by_cases hi : i.val < b
    · rw [ite_eq_left hi]
      have he : turnRqft s reg b ⟨reg, i⟩ = .nor (bits i) phase := by
        simp only [turnRqft, updateRegister_same, ite_eq_left hi, hval, Val.phase]
        have hd := hdecode i
        simpa only [turnRqft, updateRegister_same, ite_eq_left hi, Val.bit] using
          congrArg (fun bit => Val.nor bit phase) hd
      rw [he]
      simp only [hdecode]
      exact congrArg (Val.phi phase) hr.symm |>.trans hval.symm
    · rw [ite_eq_right hi]
      simp only [turnRqft, updateRegister_same, ite_eq_right hi, hval, hadamard]
      have hphase : Phase.ofBits (fun j : Fin k =>
          if j.val = 0 then phaseBit relative 0 else false) = relative := by
        rw [hr]
        congr 1
        funext j
        rw [qftPhase_read_tail bits i (by omega) (by omega)]
        simp [hi]
      simp only [hphase]
  · simp [turnQft, turnRqft, hyr]

end State
end VQO.OQASM
