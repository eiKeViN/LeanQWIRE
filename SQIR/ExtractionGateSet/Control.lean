/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.ExtractionGateSet.Lowering
public import SQIR.ExtractionGateSet.Naturality
public import SQIR.UnitaryOps.ProgramOperations

/-! # Fuel-controlled coherent control of the named extraction IR

Fuel bounds traversal of the source composition tree. Every named leaf has a finite verified
native expansion; native control is then synthesized into U3/CNOT instructions. Exhaustion is
explicit failure. The computed wrapper is proved to have sufficient fuel on every checked input.
-/

@[expose] public section
namespace SQIR
set_option backward.isDefEq.respectTransparency false

namespace Extraction

def Checked.depth {n : Nat} : Checked n → Nat
  | .skip | .app _ _ => 0
  | .seq a b => max a.depth b.depth + 1

noncomputable def Checked.controlFuel {n : Nat} : Nat → (q : Fin n) →
    (c : Checked n) → c.Fresh q → Option (Checked n)
  | 0, _, _, _ => none
  | _+1, _, .skip, _ => some .skip
  | _+1, q, .app gate qs, h =>
      some (.ofNative (NativeCircuit.controlAt q (lowerApp gate qs) h))
  | fuel+1, q, .seq a b, h => do
      let hs : a.Fresh q ∧ b.Fresh q := by
        simpa only [Fresh,lower,NativeCircuit.fresh_append] using h
      let a' ← controlFuel fuel q a hs.1
      let b' ← controlFuel fuel q b hs.2
      pure (.seq a' b')

/-- The source tree depth is a sufficient fuel bound, independently of its gate parameters. -/
theorem Checked.controlFuel_success {n : Nat} (c : Checked n) (fuel : Nat) (q : Fin n)
    (h : c.Fresh q) (hf : c.depth < fuel) : (controlFuel fuel q c h).isSome = true := by
  induction c generalizing fuel with
  | skip => cases fuel <;> simp_all [controlFuel,depth]
  | app gate qs => cases fuel <;> simp_all [controlFuel,depth]
  | seq a b ih jh =>
    cases fuel with
    | zero => simp at hf
    | succ fuel =>
      have ha : a.depth < fuel := by simp only [depth] at hf; omega
      have hb : b.depth < fuel := by simp only [depth] at hf; omega
      have hs : a.Fresh q ∧ b.Fresh q := by
        simpa only [Fresh,lower,NativeCircuit.fresh_append] using h
      have hi := ih fuel hs.1 ha
      have hj := jh fuel hs.2 hb
      cases he₁ : controlFuel fuel q a hs.1 <;>
        cases he₂ : controlFuel fuel q b hs.2 <;>
        simp_all [controlFuel]

/-- A successful traversal emits exactly the verified native control of its original body. -/
theorem Checked.controlFuel_lower {n : Nat} (c : Checked n) (fuel : Nat) (q : Fin n)
    (h : c.Fresh q) {out : Checked n} (ho : controlFuel fuel q c h = some out) :
    out.lower = NativeCircuit.controlAt q c.lower h := by
  induction c generalizing fuel out with
  | skip =>
    cases fuel <;> simp [controlFuel] at ho
    subst out
    rfl
  | app gate qs =>
    cases fuel <;> simp [controlFuel] at ho
    subst out
    exact lower_ofNative _
  | seq a b ih jh =>
    cases fuel with
    | zero => simp [controlFuel] at ho
    | succ fuel =>
      have hs : a.Fresh q ∧ b.Fresh q := by
        simpa only [Fresh,lower,NativeCircuit.fresh_append] using h
      cases he₁ : controlFuel fuel q a hs.1 <;>
        cases he₂ : controlFuel fuel q b hs.2 <;>
        simp [controlFuel,he₁,he₂] at ho
      next a' b' =>
        subst out
        rw [lower,ih fuel hs.1 he₁,jh fuel hs.2 he₂,← NativeCircuit.controlAt_append]
        rfl

/-- Default control computes a proved sufficient bound; callers never search for fuel. -/
noncomputable def Checked.control {n : Nat} (q : Fin n) (c : Checked n)
    (h : c.Fresh q) : Checked n :=
  (controlFuel (c.depth+1) q c h).get (controlFuel_success c _ q h (Nat.lt_succ_self _))

theorem Checked.control_lower {n : Nat} (q : Fin n) (c : Checked n) (h : c.Fresh q) :
    (c.control q h).lower = NativeCircuit.controlAt q c.lower h :=
  controlFuel_lower c _ q h (Option.some_get _).symm

/-- Exact same-width coherent control, including the relative phase of its two blocks. -/
theorem Checked.control_matrix_apply {n : Nat} (q : Fin n) (c : Checked n)
    (h : c.Fresh q) (a b : Register n) :
    (c.control q h).matrix.val a b =
      if a q then c.matrix.val a b else (1 : Matrix (Register n) (Register n) ℂ) a b := by
  simp only [matrix,control_lower]
  exact NativeCircuit.controlAt_matrix_apply q c.lower h a b

/-- Control expansion cannot touch a spectator that was fresh for the source body. -/
theorem Checked.control_fresh {n : Nat} (q r : Fin n) (c : Checked n)
    (hq : c.Fresh q) (hr : c.Fresh r) (hrq : r ≠ q) : (c.control q hq).Fresh r := by
  simp only [Fresh,control_lower]
  exact NativeCircuit.controlAt_fresh q r c.lower hq hr hrq

@[simp] theorem Checked.mapQubits_fresh {m n : Nat} (f : Fin m ↪ Fin n) (q : Fin m)
    (c : Checked m) : (c.mapQubits f).Fresh (f q) ↔ c.Fresh q := by
  simp only [Fresh,lower_mapQubits,NativeCircuit.fresh_map]

/-- Default extraction control commutes with every injective native operand map. -/
theorem Checked.control_mapQubits {m n : Nat} (f : Fin m ↪ Fin n) (q : Fin m)
    (c : Checked m) (h : c.Fresh q) :
    ((c.control q h).mapQubits f).lower =
      ((c.mapQubits f).control (f q) ((mapQubits_fresh f q c).mpr h)).lower := by
  simp only [lower_mapQubits,control_lower,NativeCircuit.controlAt_map]

end Extraction
end SQIR
