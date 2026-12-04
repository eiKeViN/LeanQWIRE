/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TensorLean.Theory
public import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.NormNum

/-!
# The source rational-phase abstract ZX presentation

This is the source's twelve-family presentation, including fusion over a zero-sized
middle register. It is a generated scalar theory, not an assertion that the usual complex
spider tensors form a model. In particular, unrestricted zero-wire fusion is deliberately
not silently strengthened to positive-wire fusion. Concrete VyZX semantics are separate.
-/

@[expose] public section

namespace TensorLean.Examples.AbstractZX

open TensorLean

abbrev Generator := Fin 3 × ℚ
abbrev Diagram := AProp Generator

def z (n m : ℕ) (phase : ℚ) : Diagram n m := .generator (0, phase) n m
def x (n m : ℕ) (phase : ℚ) : Diagram n m := .generator (1, phase) n m
def h (n : ℕ) : Diagram n n := .generator (2, 0) n n

/-- The exact source presentation. Fusion has no positive-middle-arity side condition. -/
inductive Rule : {n m : ℕ} → Diagram n m → Diagram n m → Prop where
  | z_add_two (n m : ℕ) (q : ℚ) : Rule (z n m q) (z n m (2 + q))
  | x_add_two (n m : ℕ) (q : ℚ) : Rule (x n m q) (x n m (2 + q))
  | z_identity : Rule (z 1 1 0) (.identity 1)
  | x_identity : Rule (x 1 1 0) (.identity 1)
  | fuse_z (n m k : ℕ) (q r : ℚ) :
      Rule (.compose (z n m q) (z m k r)) (z n k (q + r))
  | fuse_x (n m k : ℕ) (q r : ℚ) :
      Rule (.compose (x n m q) (x m k r)) (x n k (q + r))
  | color_swap (n m : ℕ) (q : ℚ) :
      Rule (z n m q) (.compose (.compose (h n) (x n m q)) (h m))
  | h_involution (n : ℕ) : Rule (.compose (h n) (h n)) (.identity n)
  | z_add_right (n m k : ℕ) (q r s : ℚ) :
      Rule (z n (m + k) (q + r + s))
        (.compose (z n 2 q) (.stack (z 1 m r) (z 1 k s)))
  | z_add_left (n k m : ℕ) (q r s : ℚ) :
      Rule (z (n + k) m (q + r + s))
        (.compose (.stack (z n 1 q) (z k 1 r)) (z 2 m s))
  | x_add_right (n m k : ℕ) (q r s : ℚ) :
      Rule (x n (m + k) (q + r + s))
        (.compose (x n 2 q) (.stack (x 1 m r) (x 1 k s)))
  | x_add_left (n k m : ℕ) (q r s : ℚ) :
      Rule (x (n + k) m (q + r + s))
        (.compose (.stack (x n 1 q) (x k 1 r)) (x 2 m s))

def signature : Theory.Signature Generator where
  labels := ⟨Eq, ⟨fun _ => rfl, Eq.symm, Eq.trans⟩⟩
  rules := Rule

variable {A : Type*} [DecidableEq A] (d : Domain A)

theorem X_add_2 (n m : ℕ) (q : ℚ) :
    Theory.Equivalent d signature (x n m q) (x n m (2 + q)) :=
  Theory.rules_hold d signature (.x_add_two n m q)

theorem Z_add_2 (n m : ℕ) (q : ℚ) :
    Theory.Equivalent d signature (z n m q) (z n m (2 + q)) :=
  Theory.rules_hold d signature (.z_add_two n m q)

theorem X_id : Theory.Equivalent d signature (x 1 1 0) (.identity 1) :=
  Theory.rules_hold d signature .x_identity

theorem Z_id : Theory.Equivalent d signature (z 1 1 0) (.identity 1) :=
  Theory.rules_hold d signature .z_identity

theorem fuseZ (n m k : ℕ) (q r : ℚ) :
    Theory.Equivalent d signature (.compose (z n m q) (z m k r)) (z n k (q + r)) :=
  Theory.rules_hold d signature (.fuse_z n m k q r)

theorem colorswap (n m : ℕ) (q : ℚ) :
    Theory.Equivalent d signature (z n m q) (.compose (.compose (h n) (x n m q)) (h m)) :=
  Theory.rules_hold d signature (.color_swap n m q)

theorem fuseX (n m k : ℕ) (q r : ℚ) :
    Theory.Equivalent d signature (.compose (x n m q) (x m k r)) (x n k (q + r)) :=
  Theory.rules_hold d signature (.fuse_x n m k q r)

theorem h_involutive (n : ℕ) :
    Theory.Equivalent d signature (.compose (h n) (h n)) (.identity n) :=
  Theory.rules_hold d signature (.h_involution n)

theorem Z_add_r (n m k : ℕ) (q r s : ℚ) :
    Theory.Equivalent d signature (z n (m + k) (q + r + s))
      (.compose (z n 2 q) (.stack (z 1 m r) (z 1 k s))) :=
  Theory.rules_hold d signature (.z_add_right n m k q r s)

theorem Z_add_l (n k m : ℕ) (q r s : ℚ) :
    Theory.Equivalent d signature (z (n + k) m (q + r + s))
      (.compose (.stack (z n 1 q) (z k 1 r)) (z 2 m s)) :=
  Theory.rules_hold d signature (.z_add_left n k m q r s)

theorem X_add_r (n m k : ℕ) (q r s : ℚ) :
    Theory.Equivalent d signature (x n (m + k) (q + r + s))
      (.compose (x n 2 q) (.stack (x 1 m r) (x 1 k s))) :=
  Theory.rules_hold d signature (.x_add_right n m k q r s)

theorem X_add_l (n k m : ℕ) (q r s : ℚ) :
    Theory.Equivalent d signature (x (n + k) m (q + r + s))
      (.compose (.stack (x n 1 q) (x k 1 r)) (x 2 m s)) :=
  Theory.rules_hold d signature (.x_add_left n k m q r s)

/-- Normalize phase arithmetic by proved rational identities before opaque-label reflection. -/
theorem fuseZ_zero_left (n m k : ℕ) (q : ℚ) :
    Theory.Equivalent d signature (.compose (z n m 0) (z m k q)) (z n k q) := by
  simpa only [zero_add] using fuseZ d n m k 0 q

theorem fuseX_zero_left (n m k : ℕ) (q : ℚ) :
    Theory.Equivalent d signature (.compose (x n m 0) (x m k q)) (x n k q) := by
  simpa only [zero_add] using fuseX d n m k 0 q

theorem z_split_phase (n m k : ℕ) (q : ℚ) :
    Theory.Equivalent d signature (z n (m + k) q)
      (.compose (z n 2 0) (.stack (z 1 m q) (z 1 k 0))) := by
  simpa only [zero_add, add_zero] using Z_add_r d n m k 0 q 0

theorem x_split_zero (n k m : ℕ) :
    Theory.Equivalent d signature (x (n + k) m 0)
      (.compose (.stack (x n 1 0) (x k 1 0)) (x 2 m 0)) := by
  simpa only [zero_add, add_zero] using X_add_l d n k m 0 0 0

theorem fuseZ_one_one :
    Theory.Equivalent d signature (.compose (z 1 1 1) (z 1 1 1)) (z 1 1 2) := by
  have hp : (1 : ℚ) + 1 = 2 := by norm_num
  simpa only [hp] using fuseZ d 1 1 1 1 1

theorem z_period_zero : Theory.Equivalent d signature (z 1 1 0) (z 1 1 2) := by
  simpa only [add_zero] using Z_add_2 d 1 1 0

end TensorLean.Examples.AbstractZX
