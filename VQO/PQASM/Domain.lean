/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VQO.PQASM.Compiler
public import VQO.OQASM.Domain

/-! # Executable local domains for PQASM

H accepts normal inputs and their exact Hadamard images. The source's
phase-discarding rule is never asserted for an arbitrary equatorial value.
-/

@[expose] public section
namespace VQO.PQASM

variable {k r : Nat} {sizes : Fin r → Nat}

/-- A state-dependent source certificate, separate from literal mode typing. -/
inductive Ready : Expr sizes → State k sizes → Prop where
  | oqasm {body s} (ready : OQASM.Ready body s) : Ready (.oqasm body) s
  | h {p s} (precision : 0 < k)
      (normal : ∃ bit phase, s p = .nor bit phase) : Ready (.h p) s
  | h_image {p s} (precision : 0 < k)
      (image : ∃ bit phase, s p = OQASM.State.hadamard (.nor bit phase)) : Ready (.h p) s
  | seq {a b s} (first : Ready a s) (second : Ready b (a.eval s)) : Ready (.seq a b) s

namespace Ready

/-- A certificate proves that the actual executable compiler returns a circuit. -/
theorem compile_exists {e : Expr sizes} {s : State k sizes} (ready : Ready e s)
    (L : OQASM.Layout sizes) : ∃ out, Compiler.compile L e = some out := by
  induction ready generalizing L with
  | oqasm ready => exact ready.compile_exists L
  | h | h_image => exact ⟨_, rfl⟩
  | @seq a b s first second iha ihb =>
    obtain ⟨ca,ha⟩ := iha L
    obtain ⟨cb,hb⟩ := ihb ca.layoutOut
    exact ⟨_, Compiler.compile_seq L a b ca cb ha hb⟩

/-- Total lowering whose data is extracted from the executable compiler. -/
def compile {e : Expr sizes} {s : State k sizes} (ready : Ready e s)
    (L : OQASM.Layout sizes) : Compiled sizes :=
  (Compiler.compile L e).get (by
    obtain ⟨out, ho⟩ := ready.compile_exists L
    simp [ho])

@[simp] theorem compile_eq {e : Expr sizes} {s : State k sizes} (ready : Ready e s)
    (L : OQASM.Layout sizes) : Compiler.compile L e = some (ready.compile L) :=
  (Option.some_get _).symm

end Ready

namespace Domain

/-- Execute source values while checking every local native-execution premise. -/
def check : (e : Expr sizes) → State k sizes → Bool
  | .oqasm body, s => OQASM.Domain.check body s
  | .h p, s => decide (0 < k) &&
      match s p with
      | .nor _ _ => true
      | .phi _ relative => decide (relative = OQASM.Phase.ofBits
          (fun i : Fin k => if i.val = 0 then OQASM.State.phaseBit relative 0 else false))
  | .seq a b, s => check a s && check b (a.eval s)

/-- A successful finite check constructs the complete local source certificate. -/
theorem check_sound {e : Expr sizes} {s : State k sizes} (h : check e s = true) : Ready e s := by
  induction e generalizing s with
  | oqasm body => exact .oqasm (OQASM.Domain.check_sound h)
  | h p =>
    obtain ⟨hk,hn⟩ := Bool.and_eq_true_iff.mp h
    have precision : 0 < k := of_decide_eq_true hk
    cases hv : s p with
    | nor bit phase => exact .h precision ⟨bit,phase,hv⟩
    | phi phase relative =>
      apply Ready.h_image precision
      refine ⟨OQASM.State.phaseBit relative 0,phase, ?_⟩
      have hr : relative = OQASM.Phase.ofBits
          (fun i : Fin k => if i.val = 0 then OQASM.State.phaseBit relative 0 else false) := by
        exact of_decide_eq_true (by simpa only [hv] using hn)
      rw [hv]
      exact congrArg (OQASM.Val.phi phase) hr
  | seq a b iha ihb =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
    exact .seq (iha ha) (ihb hb)

/-- Every local source certificate is accepted by the executable check. -/
theorem check_complete {e : Expr sizes} {s : State k sizes} (ready : Ready e s) :
    check e s = true := by
  induction ready with
  | oqasm ready => exact OQASM.Domain.check_complete ready
  | h precision normal =>
    obtain ⟨bit,phase,hp⟩ := normal
    simp [check, hp, precision]
  | h_image precision image =>
    obtain ⟨bit,phase,hp⟩ := image
    have hb := congrArg OQASM.Val.bit (OQASM.State.hadamard_nor_inverse precision bit phase)
    simp only [OQASM.State.hadamard, OQASM.Val.bit] at hb
    simp only [check, hp, OQASM.State.hadamard, Bool.and_eq_true_iff,
      decide_eq_true_eq]
    exact ⟨precision, by rw [hb]⟩
  | seq first second iha ihb => simp [check, iha, ihb]

/-- The checker decides exactly the local normal/Boolean-Fourier execution domain. -/
theorem check_iff {e : Expr sizes} {s : State k sizes} : check e s = true ↔ Ready e s :=
  ⟨check_sound, check_complete⟩

end Domain
end VQO.PQASM
