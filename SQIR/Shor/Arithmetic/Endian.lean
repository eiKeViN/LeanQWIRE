/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.Shor.Arithmetic.ModularLayout
public import SQIR.Shor.OrderFinding.OrbitStates

/-! # Data-only endian conversion by wire relabeling

Arithmetic uses little-endian data words, while QFT and the public clean-input
contract use big-endian words. Reversing only the operand labels converts those
circuits without emitting SWAP gates or changing any workspace coordinate.
-/

@[expose] public section
namespace SQIR.Shor.Arithmetic.Modular
set_option backward.isDefEq.respectTransparency false

/-- Reverse the data prefix and keep every arithmetic scratch coordinate fixed. -/
def endianMap (n : Nat) : Equiv.Perm (Fin (total n)) :=
  finSumFinEquiv.symm.trans
    ((Equiv.sumCongr (Fin.revPerm : Equiv.Perm (Fin n))
      (Equiv.refl (Fin (workspace n)))).trans finSumFinEquiv)

@[simp] theorem endianMap_dataWire (n : Nat) (i : Fin n) :
    endianMap n (dataWire n i) = dataWire n i.rev := by
  change (@finSumFinEquiv n (workspace n))
    (Sum.map (Fin.revPerm : Equiv.Perm (Fin n)) id
      ((@finSumFinEquiv n (workspace n)).symm (i.castAdd (workspace n)))) = _
  rw [finSumFinEquiv_symm_apply_castAdd]
  rfl

@[simp] theorem endianMap_workspace (n : Nat) (i : Fin (workspace n)) :
    endianMap n (i.natAdd n) = i.natAdd n := by
  change (@finSumFinEquiv n (workspace n))
    (Sum.map (Fin.revPerm : Equiv.Perm (Fin n)) id
      ((@finSumFinEquiv n (workspace n)).symm (i.natAdd n))) = _
  rw [finSumFinEquiv_symm_apply_natAdd]
  rfl

theorem endianMap_involutive (n : Nat) : Function.Involutive (endianMap n) := by
  intro q
  refine Fin.addCases (fun i => ?_) (fun i => ?_) q
  · change endianMap n (endianMap n (dataWire n i)) = dataWire n i
    simp
  · simp

@[simp] theorem endianMap_twice (n : Nat) (q : Fin (total n)) :
    endianMap n (endianMap n q) = q := endianMap_involutive n q

@[simp] theorem endianMap_symm (n : Nat) : (endianMap n).symm = endianMap n := by
  apply Equiv.ext
  intro q
  apply (endianMap n).injective
  simpa only [Equiv.apply_symm_apply] using (endianMap_involutive n q).symm

/-- The external BE state is the internal LE state after reversing only data labels. -/
theorem cleanEncoding_comp_endianMap (n x : Nat) :
    Orbit.cleanEncoding n (workspace n) x ∘ endianMap n = halfState n x 0 := by
  rw [halfState_zero]
  apply (Register.splitAdd n (workspace n)).injective
  rw [Equiv.apply_symm_apply]
  apply Prod.ext
  · funext i
    rw [Register.splitAdd_left]
    change Orbit.cleanEncoding n (workspace n) x (endianMap n (dataWire n i)) =
      Register.ofNatLE n x i
    rw [endianMap_dataWire]
    have h := congrFun (congrArg Prod.fst (Orbit.split_cleanEncoding n (workspace n) x)) i.rev
    simpa only [Register.splitAdd_left, dataWire, Register.ofNatLE,
      Examples.QFT.reverseBits] using h
  · funext i
    rw [Register.splitAdd_right]
    change Orbit.cleanEncoding n (workspace n) x (endianMap n (i.natAdd n)) = false
    rw [endianMap_workspace]
    have h := congrFun (congrArg Prod.snd (Orbit.split_cleanEncoding n (workspace n) x)) i
    simpa only [Register.splitAdd_right] using h

theorem halfState_comp_endianMap (n x : Nat) :
    halfState n x 0 ∘ endianMap n = Orbit.cleanEncoding n (workspace n) x := by
  funext q
  have h := congrFun (cleanEncoding_comp_endianMap n x) (endianMap n q)
  simpa only [Function.comp_apply, endianMap_twice] using h.symm

/-- Operand relabeling transfers the complete LE evaluator result to the public
BE clean-workspace contract. No circuit gate is inserted by the conversion. -/
theorem eval_endianMap {n x y : Nat} (p : Reversible.Circuit (total n))
    (h : p.eval (halfState n x 0) = halfState n y 0) :
    (p.map (endianMap n)).eval (Orbit.cleanEncoding n (workspace n) x) =
      Orbit.cleanEncoding n (workspace n) y := by
  have hm := Reversible.Circuit.eval_map (endianMap n) (endianMap n).injective p
    (Orbit.cleanEncoding n (workspace n) x)
  rw [cleanEncoding_comp_endianMap, h] at hm
  funext q
  have he := congrFun hm (endianMap n q)
  have hy := congrFun (halfState_comp_endianMap n y) q
  simp only [Function.comp_apply, endianMap_twice] at he
  exact he.trans hy

end SQIR.Shor.Arithmetic.Modular
