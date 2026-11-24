/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VQO.OQIMP.VerifiedQuantumConditions

/-! # Actual XOR unary selectors

Both backend flags use the same source X/CNOT recipes. The result includes
dirty-target XOR behavior; it does not replace reversible initialization by an
irreversible assignment.
-/

@[expose] public section
namespace VQO.OQIMP
open SQIR SQIR.Shor OQASM ClassicalCorrespondence QuantumConditions
set_option backward.isDefEq.respectTransparency false

theorem unaryCircuitLeft_xor_word {m : Nat} (flag : Flag) (base : BType)
    (wire : RZArith.Raw.Position → Fin m) (vmap : (QVar × Nat) → Nat)
    (key : QVar × Nat) (arg : Bits) (stack temp sn size : Nat) (raw : RawExpr)
    (hcompile : unaryCircuitLeft .qxor base size flag vmap key arg stack temp sn = some raw)
    (hi : ∀ i j, i < getSize size base → j < getSize size base →
      wire (vmap key,i) = wire (vmap key,j) → i = j)
    (s : Register m) (i : Nat) (hin : i < getSize size base) :
    (mapCircuit wire raw).eval s (wire (vmap key,i)) = (s (wire (vmap key,i)) ^^ arg i) := by
  simp [unaryCircuitLeft] at hcompile
  subst raw
  exact initV_word wire _ _ arg hi s i hin

theorem unaryCircuitLeft_xor_frame {m : Nat} (flag : Flag) (base : BType)
    (wire : RZArith.Raw.Position → Fin m) (vmap : (QVar × Nat) → Nat)
    (key : QVar × Nat) (arg : Bits) (stack temp sn size : Nat) (raw : RawExpr)
    (hcompile : unaryCircuitLeft .qxor base size flag vmap key arg stack temp sn = some raw)
    (s : Register m) (q : Fin m)
    (hf : ∀ i, i < getSize size base → q ≠ wire (vmap key,i)) :
    (mapCircuit wire raw).eval s q = s q := by
  simp [unaryCircuitLeft] at hcompile
  subst raw
  exact initV_frame wire _ _ arg s q hf

theorem copyto_frame {m : Nat} (wire : RZArith.Raw.Position → Fin m)
    (x y n : Nat) (s : Register m) (q : Fin m)
    (hf : ∀ i, i < n → q ≠ wire (y,i)) :
    (mapCircuit wire (RZArith.Raw.copyto x y n)).eval s q = s q := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hn := hf n (by omega)
    have hp := ih (fun i hi => hf i (by omega))
    simp only [RZArith.Raw.copyto, RZArith.Raw.cnot, mapCircuit, Reversible.Circuit.eval]
    split <;> simp [hn, hp]

theorem copyto_word {m : Nat} (wire : RZArith.Raw.Position → Fin m)
    (x y n : Nat) (s : Register m)
    (hinj : ∀ i j, i < n → j < n → wire (y,i) = wire (y,j) → i = j)
    (hsep : ∀ i j, i < n → j < n → wire (x,i) ≠ wire (y,j))
    (i : Nat) (hi : i < n) :
    (mapCircuit wire (RZArith.Raw.copyto x y n)).eval s (wire (y,i)) =
      (s (wire (y,i)) ^^ s (wire (x,i))) := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    have hcontrol := copyto_frame wire x y n s (wire (x,n))
      (fun j hj => hsep n j (by omega) (by omega))
    by_cases he : i = n
    · subst i
      have htarget := copyto_frame wire x y n s (wire (y,n)) (by
        intro j hj eq
        have := hinj n j (by omega) (by omega) eq
        omega)
      cases hb : s (wire (x,n)) <;>
        simp [RZArith.Raw.copyto, RZArith.Raw.cnot, mapCircuit, Reversible.Circuit.eval,
          hcontrol, htarget, hb]
    · have hne : wire (y,i) ≠ wire (y,n) := by
        intro eq
        exact he (hinj i n hi (by omega) eq)
      have hp := ih (fun i j hi hj eq => hinj i j (by omega) (by omega) eq)
        (fun i j hi hj => hsep i j (by omega) (by omega)) i (by omega)
      cases hb : s (wire (x,n)) <;>
        simp [RZArith.Raw.copyto, RZArith.Raw.cnot, mapCircuit, Reversible.Circuit.eval,
          hcontrol, Function.update_of_ne hne, hp, hb]

theorem unaryCircuitTwo_xor_word {m : Nat} (flag : Flag) (base : BType)
    (wire : RZArith.Raw.Position → Fin m) (vmap : (QVar × Nat) → Nat)
    (left right : QVar × Nat) (stack sn size : Nat) (raw : RawExpr)
    (hcompile : unaryCircuitTwo .qxor base size flag vmap left right stack sn = some raw)
    (hinj : ∀ i j, i < getSize size base → j < getSize size base →
      wire (vmap left,i) = wire (vmap left,j) → i = j)
    (hsep : ∀ i j, i < getSize size base → j < getSize size base →
      wire (vmap right,i) ≠ wire (vmap left,j))
    (s : Register m) (i : Nat) (hi : i < getSize size base) :
    (mapCircuit wire raw).eval s (wire (vmap left,i)) =
      (s (wire (vmap left,i)) ^^ s (wire (vmap right,i))) := by
  simp [unaryCircuitTwo] at hcompile
  subst raw
  exact copyto_word wire _ _ _ s hinj hsep i hi

end VQO.OQIMP
