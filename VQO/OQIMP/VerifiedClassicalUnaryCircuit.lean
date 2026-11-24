/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VQO.OQIMP.VerifiedQuantumConditions

/-! # Actual classical-backend unary arithmetic

The actual OQIMP selector is transported through the raw MAJ/UMA correspondence.
The backend arithmetic and exact native action are conclusions, with only
structural placement, source compilation and clean-carry premises.
-/

@[expose] public section
namespace VQO.OQIMP
open SQIR SQIR.Shor OQASM ClassicalCorrespondence QuantumConditions
set_option backward.isDefEq.respectTransparency false

theorem unaryCircuitTwo_classic_eval {m : Nat} (sub : Bool)
    (wire : RZArith.Raw.Position → Fin m) (vmap : (QVar × Nat) → Nat)
    (left right : QVar × Nat) (stack sn n : Nat) (hn : 0 < n)
    (raw : RawExpr)
    (hcompile : unaryCircuitTwo (if sub then .nsub else .nadd) .nat n .classic
      vmap left right stack sn = some raw) (s : Register m) :
    (mapCircuit wire raw).eval s =
      (if sub then CLArith.subtractor01 (sourceLayout wire n (vmap right) (vmap left) (stack,sn))
       else CLArith.adder01 (sourceLayout wire n (vmap right) (vmap left) (stack,sn))).eval s := by
  cases sub
  · simp [unaryCircuitTwo] at hcompile
    subst raw
    exact adder01_eval wire n _ _ _ hn s
  · simp [unaryCircuitTwo] at hcompile
    subst raw
    exact subtractor01_eval wire n _ _ _ hn s

/-- The actual classical variable selector performs finite-word addition or
subtraction, with no primitive-correctness assumption. -/
theorem unaryCircuitTwo_classic_value {m : Nat} (sub : Bool)
    (wire : RZArith.Raw.Position → Fin m) (vmap : (QVar × Nat) → Nat)
    (left right : QVar × Nat) (stack sn n : Nat) (hn : 0 < n)
    (raw : RawExpr)
    (hcompile : unaryCircuitTwo (if sub then .nsub else .nadd) .nat n .classic
      vmap left right stack sn = some raw)
    (hv : (sourceLayout wire n (vmap right) (vmap left) (stack,sn)).Valid)
    (s : Register m) (hc : s (wire (stack,sn)) = false) :
    CLArith.read (fun i : Fin n => wire (vmap left,i.val)) ((mapCircuit wire raw).eval s) =
      (if sub then
        (CLArith.read (fun i : Fin n => wire (vmap left,i.val)) s + 2^n -
          CLArith.read (fun i : Fin n => wire (vmap right,i.val)) s) % 2^n
       else (CLArith.read (fun i : Fin n => wire (vmap right,i.val)) s +
          CLArith.read (fun i : Fin n => wire (vmap left,i.val)) s) % 2^n) := by
  rw [unaryCircuitTwo_classic_eval sub wire vmap left right stack sn n hn raw hcompile s]
  cases sub
  · exact CLArith.adder01_value_carry0 _ hv s hc
  · exact CLArith.subtractor01_value _ hv s hc

/-- Exact native action of the actual variable compiler output, including all
phase-decorated computational inputs and all non-target backend frames. -/
theorem unaryCircuitTwo_classic_native {k r : Nat} {sizes : Fin r → Nat}
    (sub : Bool) (vmap : (QVar × Nat) → Nat) (left right : QVar × Nat)
    (stack sn n : Nat) (hn : 0 < n) (raw : RawExpr)
    (hcompile : unaryCircuitTwo (if sub then .nsub else .nadd) .nat n .classic
      vmap left right stack sn = some raw)
    (hclass : IsClassical raw)
    (cert : RZArith.Raw.Checked sizes (fun _ => .nor) raw)
    (layout : Layout sizes) (fallback : Pos sizes)
    (s : Register (width sizes)) (phases : Pos sizes → Phase k) :
    (cert.compile layout).gates.realize.matrix.val.mulVec
      (State.denote layout (State.ofBits layout s phases)) =
      State.denote layout (State.ofBits layout
        ((if sub then CLArith.subtractor01
            (sourceLayout (wireOf layout fallback) n (vmap right) (vmap left) (stack,sn))
          else CLArith.adder01
            (sourceLayout (wireOf layout fallback) n (vmap right) (vmap left) (stack,sn))).eval s) phases) := by
  rw [checkedClassicalNative layout fallback raw hclass cert s phases]
  rw [unaryCircuitTwo_classic_eval sub (wireOf layout fallback) vmap left right stack sn n hn raw hcompile s]

end VQO.OQIMP
