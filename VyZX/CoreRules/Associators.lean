/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VyZX.CoreRules.Structure

/-! # Source associators as transported identity-wire graphs

These source conveniences have no additional wire action: they only change the
parenthesization of an arithmetic boundary expression.
-/

@[expose] public section
namespace VyZX.ZX

/-- Reassociate the output boundary of a parallel identity graph. -/
def associator (n m k : Nat) : ZX ((n + m) + k) (n + (m + k)) :=
  (wires ((n + m) + k)).cast rfl (Nat.add_assoc n m k)

/-- Inverse boundary reassociation, also an ordinary transported wire graph. -/
def invassociator (n m k : Nat) : ZX (n + (m + k)) ((n + m) + k) :=
  (wires (n + (m + k))).cast rfl (Nat.add_assoc n m k).symm

theorem denote_associator (n m k : Nat) :
    (associator n m k).denote =
      (1 : Operator ((n + m) + k) ((n + m) + k)).submatrix
        (registerCast (Nat.add_assoc n m k)) (registerCast rfl) := by
  simp only [associator, denote_cast, denote_wires]

theorem denote_invassociator (n m k : Nat) :
    (invassociator n m k).denote =
      (1 : Operator (n + (m + k)) (n + (m + k))).submatrix
        (registerCast (Nat.add_assoc n m k).symm) (registerCast rfl) := by
  simp only [invassociator, denote_cast, denote_wires]

end VyZX.ZX
