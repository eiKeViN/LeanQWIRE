/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VQO.OQASM.Typing
public import SQIR.Shor.RCIR.Symbolic

/-! # Reversible arithmetic inside OQASM

Existing verified Boolean circuits embed into the source X/CU/sequence syntax.
The independent OQASM evaluator agrees on every computational bit and retains
arbitrary local scalar phases. This is the language adapter for CLArith reuse.
-/

@[expose] public section
namespace VQO.OQASM
open SQIR SQIR.Shor
open scoped BigOperators

variable {k r : Nat} {sizes : Fin r → Nat}

namespace State

/-- Computational data with arbitrary retained per-coordinate scalar phases. -/
def ofBits (L : Layout sizes) (x : Register (width sizes))
    (phases : Pos sizes → Phase k := fun _ => 0) : State k sizes :=
  fun p => .nor (x (L p)) (phases p)

@[simp] theorem ofBits_bit (L : Layout sizes) (x : Register (width sizes))
    (phases : Pos sizes → Phase k) (p : Pos sizes) :
    (ofBits L x phases p).bit = x (L p) := rfl

theorem ofBits_update (L : Layout sizes) (x : Register (width sizes))
    (phases : Pos sizes → Phase k) (q : Fin (width sizes)) (b : Bool) :
    ofBits L (Function.update x q b) phases =
      Function.update (ofBits L x phases) (L.symm q) (.nor b (phases (L.symm q))) := by
  funext p
  by_cases h : p = L.symm q
  · subst p; simp [ofBits]
  · have hp : L p ≠ q := fun he => h (L.eq_symm_apply.mpr he)
    simp [ofBits, Function.update_of_ne h, Function.update_of_ne hp]

/-- The tensor interpretation is a full scalar times the actual basis vector. -/
theorem denote_ofBits (L : Layout sizes) (x : Register (width sizes))
    (phases : Pos sizes → Phase k) :
    denote L (ofBits L x phases) =
      (∏ p, Phase.factor (phases p)) • (Pi.single x (1 : ℂ)) := by
  funext y
  by_cases hy : y = x
  · subst y
    simp [denote, ofBits, Val.amplitude]
  · have hq : ∃ q, y q ≠ x q := Function.ne_iff.mp hy
    obtain ⟨q, hq⟩ := hq
    have hz : (ofBits L x phases (L.symm q)).amplitude (y (L (L.symm q))) = 0 := by
      simp [ofBits, Val.amplitude, hq]
    have hp : denote L (ofBits L x phases) y = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ (L.symm q)) hz
    simp [hp, hy]

theorem ofBits_invariant (L : Layout sizes) (x : Register (width sizes))
    (phases : Pos sizes → Phase k) : Invariant (fun _ => .nor) (ofBits L x phases) := by
  constructor
  · intro p; trivial
  · intro v b h; cases h

end State

namespace Reversible

/-- Three source CNOTs realize an exchange of distinct physical coordinates. -/
def swapExpr (L : Layout sizes) (a b : Fin (width sizes)) : Expr sizes :=
  if a = b then .skip else
    .seq (.cu (L.symm a) (.x (L.symm b)))
      (.seq (.cu (L.symm b) (.x (L.symm a))) (.cu (L.symm a) (.x (L.symm b))))

/-- Embed the actual existing X/control circuit, translating only wire labels. -/
def ofCircuit (L : Layout sizes) : SQIR.Shor.Reversible.Circuit (width sizes) → Expr sizes
  | .skip => .skip
  | .x q => .x (L.symm q)
  | .swap a b => swapExpr L a b
  | .controlled q p => .cu (L.symm q) (ofCircuit L p)
  | .seq p q => .seq (ofCircuit L p) (ofCircuit L q)

theorem swapExpr_eval (L : Layout sizes) (a b : Fin (width sizes))
    (x : Register (width sizes)) (phases : Pos sizes → Phase k) :
    (swapExpr L a b).eval (State.ofBits L x phases) =
      State.ofBits L ((SQIR.Shor.Reversible.Circuit.swap a b).eval x) phases := by
  by_cases hab : a = b
  · subst b; simp [swapExpr]
  · funext p
    have hab' : L.symm a ≠ L.symm b := fun h => hab (L.symm.injective h)
    have hla : L p = a ↔ p = L.symm a :=
      ⟨fun h => L.eq_symm_apply.mpr h, fun h => by rw [h]; simp⟩
    have hlb : L p = b ↔ p = L.symm b :=
      ⟨fun h => L.eq_symm_apply.mpr h, fun h => by rw [h]; simp⟩
    by_cases hpa : p = L.symm a <;> by_cases hpb : p = L.symm b <;>
      cases ha : x a <;> cases hb : x b <;>
      simp_all [swapExpr, Expr.eval, State.ofBits, Val.bit, Val.flip,
        SQIR.Shor.Reversible.Circuit.eval, Function.update_apply]

/-- OQASM execution has exactly the existing Boolean behavior, without losing phases. -/
theorem eval_ofCircuit (L : Layout sizes)
    (c : SQIR.Shor.Reversible.Circuit (width sizes))
    (x : Register (width sizes)) (phases : Pos sizes → Phase k) :
    (ofCircuit L c).eval (State.ofBits L x phases) =
      State.ofBits L (c.eval x) phases := by
  induction c generalizing x with
  | skip => rfl
  | x q =>
    rw [ofCircuit, Expr.eval, SQIR.Shor.Reversible.Circuit.eval, State.ofBits_update]
    simp [State.ofBits, Val.flip]
  | swap a b => exact swapExpr_eval L a b x phases
  | controlled q p ih =>
    simp only [ofCircuit, Expr.eval, State.ofBits_bit,
      SQIR.Shor.Reversible.Circuit.eval, L.apply_symm_apply]
    cases x q <;> simp [ih]
  | seq p q ihp ihq =>
    simp only [ofCircuit, Expr.eval, SQIR.Shor.Reversible.Circuit.eval, ihp, ihq]

theorem neutral_ofCircuit (L : Layout sizes)
    (c : SQIR.Shor.Reversible.Circuit (width sizes)) : (ofCircuit L c).Neutral := by
  unfold Expr.Neutral
  induction c with
  | skip | x | controlled => rfl
  | swap a b => unfold ofCircuit swapExpr; split_ifs <;> rfl
  | seq p q ihp ihq =>
    simp only [ofCircuit, Expr.positionPerm, ihp, ihq, Equiv.refl_trans]

theorem wellFormed_ofCircuit (L : Layout sizes)
    (c : SQIR.Shor.Reversible.Circuit (width sizes)) : (ofCircuit L c).WellFormed := by
  induction c with
  | skip | x => trivial
  | swap a b => unfold ofCircuit swapExpr; split_ifs <;> simp [Expr.WellFormed]
  | controlled q p ih => exact ih
  | seq p q ihp ihq => exact ⟨ihp, ihq⟩

theorem precise_ofCircuit (L : Layout sizes)
    (c : SQIR.Shor.Reversible.Circuit (width sizes)) : (ofCircuit L c).Precise k := by
  induction c with
  | skip | x => trivial
  | swap a b => unfold ofCircuit swapExpr; split_ifs <;> simp [Expr.Precise]
  | controlled q p ih => exact ih
  | seq p q ihp ihq => exact ⟨ihp, ihq⟩

/-- Source controls can use the existing reversible freshness proof. -/
theorem support_ofCircuit (L : Layout sizes)
    (c : SQIR.Shor.Reversible.Circuit (width sizes)) :
    (ofCircuit L c).support ⊆ c.support.image L.symm := by
  induction c with
  | skip => simp [ofCircuit, Expr.support]
  | x q => simp [ofCircuit, Expr.support, SQIR.Shor.Reversible.Circuit.support]
  | swap a b =>
    unfold ofCircuit swapExpr
    split_ifs
    · simp [Expr.support]
    · simp only [Expr.support, SQIR.Shor.Reversible.Circuit.support,
        Finset.image_insert, Finset.image_singleton,
        Finset.union_insert, Finset.union_singleton,
        Finset.insert_idem]
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq ⊢
      tauto
  | controlled q p ih =>
    simpa only [ofCircuit, Expr.support, SQIR.Shor.Reversible.Circuit.support,
      Finset.image_insert] using Finset.insert_subset_insert (L.symm q) ih
  | seq p q ihp ihq =>
    simpa only [ofCircuit, Expr.support, SQIR.Shor.Reversible.Circuit.support,
      Finset.image_union] using Finset.union_subset_union ihp ihq

/-- Every valid existing reversible circuit is a well-typed all-Nor OQASM oracle. -/
theorem typed_ofCircuit (L : Layout sizes)
    (c : SQIR.Shor.Reversible.Circuit (width sizes)) (hc : c.Valid) :
    Typed sizes (fun _ => .nor) (ofCircuit L c) (fun _ => .nor) := by
  induction c with
  | skip => exact .skip _
  | x q => exact .x rfl
  | swap a b =>
    unfold ofCircuit swapExpr
    split_ifs with hab
    · exact .skip _
    · have h : L.symm a ≠ L.symm b := fun he => hab (L.symm.injective he)
      have hab' : Typed sizes (fun _ => .nor)
          (.cu (L.symm a) (.x (L.symm b))) (fun _ => .nor) :=
        .cu rfl (by simpa [Expr.support] using h) rfl (.x rfl)
      have hba' : Typed sizes (fun _ => .nor)
          (.cu (L.symm b) (.x (L.symm a))) (fun _ => .nor) :=
        .cu rfl (by simpa [Expr.support] using h.symm) rfl (.x rfl)
      exact .seq hab' (.seq hba' hab')
  | controlled q p ih =>
    refine .cu rfl ?_ (neutral_ofCircuit L p) (ih hc.2)
    intro hh
    have hm := support_ofCircuit L p hh
    have hq : q ∈ p.support := by
      simpa only [Finset.mem_image, L.symm.injective.eq_iff, exists_eq_right] using hm
    exact hc.1 hq
  | seq p q ihp ihq => exact .seq (ihp hc.1) (ihq hc.2)

/-- The already verified executable native list also realizes the OQASM embedding.
The scalar multiplication retains phases even when the circuit is coherently controlled.
-/
theorem native_ofCircuit (L : Layout sizes)
    (c : SQIR.Shor.Reversible.Circuit (width sizes)) (hc : c.Valid)
    (x : Register (width sizes)) (phases : Pos sizes → Phase k) :
    (c.compileSymbolic hc).realize.matrix.val.mulVec (State.denote L (State.ofBits L x phases)) =
      State.denote L ((ofCircuit L c).eval (State.ofBits L x phases)) := by
  rw [eval_ofCircuit, State.denote_ofBits, State.denote_ofBits, Matrix.mulVec_smul,
    SQIR.Shor.Reversible.Circuit.compileSymbolic_basis]

end Reversible
end VQO.OQASM
