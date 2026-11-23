/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.Shor.RCIR.Syntax
public import SQIR.UnitaryOps.NativeControlAt
public import SQIR.Syntax.ProgramGates

/-! # Exact native compilation of finite-wire reversible circuits

Every instruction is synthesized from actual one-qubit/CNOT gates. The compiler
does not accept arbitrary permutations. Freshness is proved for the emitted list,
including every instruction introduced by coherent-control synthesis.
-/

@[expose] public section
namespace SQIR.Shor.Reversible.Circuit
open scoped BigOperators
set_option backward.isDefEq.respectTransparency false

noncomputable def compileWithSupport {n : Nat} :
    (p : Circuit n) → p.Valid →
      {c : NativeCircuit n // ∀ q, q ∉ p.support → c.Fresh q}
  | .skip, _ => ⟨[], by intro q _; exact NativeCircuit.fresh_nil q⟩
  | .x t, _ => ⟨[nativeGateOfGate (.x t)], by
      intro q hq
      simpa only [support, NativeCircuit.fresh_cons, NativeCircuit.fresh_nil, and_true,
        nativeGateOfGate, NativeGate.Fresh, NativeGate.support, Finset.mem_singleton]
        using hq⟩
  | .swap a b, _ =>
      if h : a=b then ⟨[], by intro q _; exact NativeCircuit.fresh_nil q⟩
      else ⟨[.cnot a b h, .cnot b a (Ne.symm h), .cnot a b h], by
        intro q hq
        have hs : q ≠ a ∧ q ≠ b := by simpa [support] using hq
        simp [NativeCircuit.Fresh, NativeGate.Fresh, NativeGate.support, hs.1, hs.2]⟩
  | .controlled c p, hp =>
      let body := compileWithSupport p hp.2
      ⟨body.val.controlAt c (body.property c hp.1), by
        intro q hq
        have hs : q ≠ c ∧ q ∉ p.support := by simpa [support] using hq
        exact body.val.controlAt_fresh c q (body.property c hp.1)
          (body.property q hs.2) hs.1⟩
  | .seq p q, hp =>
      let left := compileWithSupport p hp.1
      let right := compileWithSupport q hp.2
      ⟨left.val ++ right.val, by
        intro r hr
        have hs : r ∉ p.support ∧ r ∉ q.support := by simpa [support] using hr
        exact (NativeCircuit.fresh_append r _ _).mpr
          ⟨left.property r hs.1, right.property r hs.2⟩⟩

/-- Native U3/CNOT synthesis of the actual reversible syntax. -/
noncomputable def compile {n : Nat} (p : Circuit n) (hp : p.Valid) : NativeCircuit n :=
  (compileWithSupport p hp).val

theorem compile_fresh {n : Nat} (p : Circuit n) (hp : p.Valid) (q : Fin n)
    (hq : q ∉ p.support) : (p.compile hp).Fresh q :=
  (compileWithSupport p hp).property q hq

@[simp] theorem compile_skip {n : Nat} (h : (Circuit.skip : Circuit n).Valid) :
    (Circuit.skip : Circuit n).compile h = [] := rfl

@[simp] theorem compile_x {n : Nat} (q : Fin n) (h : (Circuit.x q).Valid) :
    (Circuit.x q).compile h = [nativeGateOfGate (.x q)] := rfl

theorem compile_swap {n : Nat} (a b : Fin n) (hp : (Circuit.swap a b).Valid) :
    (Circuit.swap a b).compile hp =
      if h : a=b then [] else [.cnot a b h, .cnot b a (Ne.symm h), .cnot a b h] := by
  by_cases hab : a=b <;> simp [compile, compileWithSupport, hab]

@[simp] theorem compile_seq {n : Nat} (p q : Circuit n) (hp : (p.seq q).Valid) :
    (p.seq q).compile hp = p.compile hp.1 ++ q.compile hp.2 := rfl

@[simp] theorem compile_controlled {n : Nat} (c : Fin n) (p : Circuit n)
    (hp : (Circuit.controlled c p).Valid) :
    (Circuit.controlled c p).compile hp =
      (p.compile hp.2).controlAt c (compile_fresh p hp.2 c hp.1) := rfl

/-- Complete matrix entries, retaining scalar phases exactly. -/
theorem compile_matrix_apply {n : Nat} (p : Circuit n) (hp : p.Valid)
    (a b : Register n) :
    (p.compile hp).matrix.val a b = if p.inverse.eval a = b then 1 else 0 := by
  induction p generalizing a b with
  | skip => simp [inverse, eval, Matrix.one_apply]
  | x t =>
    have h := x_mul_apply t (1 : Matrix (Register n) (Register n) ℂ) a b
    simpa only [compile_x, NativeCircuit.matrix_cons, NativeCircuit.matrix_nil,
      nativeGateOfGate_matrix, Matrix.UnitaryGroup.mul_val, Matrix.UnitaryGroup.one_val,
      Matrix.one_mul, Matrix.mul_one, Gate.matrix, Matrix.one_apply, inverse, eval] using h
  | swap c t =>
    by_cases hct : c=t
    · subst t
      simp [compile_swap, inverse, Matrix.one_apply]
    · have hm : ((Circuit.swap c t).compile hp).matrix =
          Matrix.unitaryPerm (Register.relabel (Equiv.swap c t)) := by
        rw [compile_swap, dite_eq_right hct]
        change (SQIR.Circuit.toNative [.cx c t hct, .cx t c (Ne.symm hct), .cx c t hct]).matrix = _
        rw [SQIR.Circuit.matrix_toNative]
        simpa only [UnitaryProgram.SWAP, SQIR.Circuit.toProgram_matrix] using
          UnitaryProgram.SWAP_matrix c t hct
      rw [hm, Matrix.unitaryPerm_apply]
      have he : (Register.relabel (Equiv.swap c t)).symm a =
          (Circuit.swap c t).inverse.eval a := by
        funext q
        by_cases hqc : q=c <;> by_cases hqt : q=t <;>
          simp_all [Register.relabel, inverse, eval, Equiv.swap_apply_def]
      rw [he]
  | controlled c p ih =>
    rw [compile_controlled, NativeCircuit.controlAt_matrix_apply]
    rw [ih hp.2]
    cases hc : a c <;> simp [inverse, eval, hc, Matrix.one_apply]
  | seq p q ihp ihq =>
    simp only [compile_seq, NativeCircuit.matrix_append, Matrix.UnitaryGroup.mul_val,
      Matrix.mul_apply]
    simp_rw [ihq hp.2, ihp hp.1]
    simp only [ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq]
    simp [inverse, eval]

/-- The native list implements the computed Boolean basis state on every input. -/
theorem compile_basis {n : Nat} (p : Circuit n) (hp : p.Valid) (x : Register n) :
    (p.compile hp).matrix.val.mulVec (Pi.single x 1) = Pi.single (p.eval x) 1 := by
  funext a
  rw [Matrix.mulVec_single_one]
  change (p.compile hp).matrix.val a x = _
  rw [compile_matrix_apply]
  simp only [Pi.single_apply]
  have he : p.inverse.eval a = x ↔ a = p.eval x :=
    (p.equiv hp).symm_apply_eq
  simp only [he]

/-- A whole-register exact permutation theorem follows from the native entries. -/
theorem compile_matrix {n : Nat} (p : Circuit n) (hp : p.Valid) :
    (p.compile hp).matrix = Matrix.unitaryPerm (p.equiv hp) := by
  apply Subtype.ext
  ext a b
  change (p.compile hp).matrix.val a b = if p.inverse.eval a=b then 1 else 0
  exact compile_matrix_apply p hp a b

/-- Conservative cost directly reflecting existing native control synthesis. -/
def nativeBound {n : Nat} : Circuit n → Nat
  | .skip => 0
  | .x _ => 1
  | .swap _ _ => 3
  | .controlled _ p => 15*p.nativeBound
  | .seq p q => p.nativeBound+q.nativeBound

@[simp] theorem nativeBound_inverse {n : Nat} (p : Circuit n) :
    p.inverse.nativeBound = p.nativeBound := by
  induction p <;> simp [inverse, nativeBound, *, Nat.add_comm]

@[simp] theorem nativeBound_map {n m : Nat} (f : Fin n → Fin m) (p : Circuit n) :
    (p.map f).nativeBound = p.nativeBound := by
  induction p <;> simp [map, nativeBound, *]

private theorem control_length_le {n : Nat} (c : Fin n) (p : NativeCircuit n)
    (hp : p.Fresh c) : (p.controlAt c hp).length ≤ 15*p.length := by
  rw [NativeCircuit.controlAt_length]
  induction p with
  | nil => simp
  | cons g gs ih =>
    cases g <;> simp_all [NativeGate.controlCost] <;> omega

/-- The bound counts the actual emitted native instructions, including controls. -/
theorem compile_length_le {n : Nat} (p : Circuit n) (hp : p.Valid) :
    (p.compile hp).length ≤ p.nativeBound := by
  induction p with
  | skip => simp [nativeBound]
  | x t => simp [nativeBound]
  | swap a b => by_cases hab : a=b <;> simp [compile_swap, hab, nativeBound]
  | controlled c p ih =>
    rw [compile_controlled]
    exact (control_length_le c _ _).trans (Nat.mul_le_mul_left 15 (ih hp.2))
  | seq p q ihp ihq =>
    simpa only [compile_seq, List.length_append, nativeBound] using
      Nat.add_le_add (ihp hp.1) (ihq hp.2)

end SQIR.Shor.Reversible.Circuit
