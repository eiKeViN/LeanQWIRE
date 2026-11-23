/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SQIR.Shor.ReversibleSymbolic
public import SQIR.Shor.Resources

/-! # Executable classical-control peepholes

A controlled X emits one CNOT and a double-controlled X emits the already
verified fifteen-gate Toffoli. Other existing-wire controls use the general exact
symbolic compiler. The original compiler remains the semantic reference.
-/

@[expose] public section
namespace SQIR.Shor.Reversible.Circuit
set_option backward.isDefEq.respectTransparency false

theorem eval_toffoli {n : Nat} (a b t : Fin n) (input : Register n) :
    (toffoli a b t).eval input = Function.update input t
      (input t ^^ (input a && input b)) := by
  cases ha : input a <;> cases hb : input b <;> simp [toffoli, cnot, eval, ha, hb]

/-- Internal executable result carries emitted-wire, exact-matrix and cost certificates. -/
def compileOptimizedWithProof {n : Nat} : (p : Circuit n) → (hp : p.Valid) →
    {c : SymbolicNative.Circuit n //
      (∀ q, q ∉ p.support → SymbolicNative.Circuit.Fresh q c) ∧
      c.realize.matrix = (p.compile hp).matrix ∧ c.length ≤ p.nativeBound}
  | .skip, hp => ⟨[], by
      refine ⟨?_, rfl, by simp [nativeBound]⟩
      intro q _; simp [SymbolicNative.Circuit.Fresh]⟩
  | .x t, hp => ⟨(Circuit.x t).compileSymbolic hp,
      ⟨compileSymbolic_fresh _ hp, by rw [realize_compileSymbolic], compileSymbolic_length_le _ hp⟩⟩
  | .swap a b, hp => ⟨(Circuit.swap a b).compileSymbolic hp,
      ⟨compileSymbolic_fresh _ hp, by rw [realize_compileSymbolic], compileSymbolic_length_le _ hp⟩⟩
  | .controlled c (.x t), hp =>
      let hct : c ≠ t := (valid_cnot c t).mp hp
      ⟨[.cnot c t hct], by
        refine ⟨?_, ?_, by simp [nativeBound]⟩
        · intro q hq
          have hs : q ≠ c ∧ q ≠ t := by simpa [support] using hq
          simp [SymbolicNative.Circuit.Fresh, SymbolicNative.Gate.Fresh,
            SymbolicNative.Gate.support, hs.1, hs.2]
        · apply Subtype.ext
          ext a b
          rw [compile_matrix_apply]
          simp only [SymbolicNative.Circuit.realize_cons, SymbolicNative.Circuit.realize_nil,
            SymbolicNative.Gate.realize, NativeCircuit.matrix_cons, NativeCircuit.matrix_nil,
            one_mul]
          change (if (Register.cnot c t hct).symm a = b then (1 : ℂ) else 0) = _
          have he : (Circuit.controlled c (.x t)).inverse.eval a =
              Function.update a t (a t ^^ a c) := eval_cnot c t hct a
          rw [he]
          rfl⟩
  | .controlled c (.controlled d (.x t)), hp =>
      let hs : c ≠ d ∧ c ≠ t ∧ d ≠ t := (valid_toffoli c d t).mp hp
      ⟨SymbolicNative.Circuit.ofNamed (nativeToffoli c d t hs.1 hs.2.1 hs.2.2), by
        refine ⟨?_, ?_, by simp [SymbolicNative.Circuit.ofNamed, nativeBound]⟩
        · intro q hq
          have hqs : q ≠ c ∧ q ≠ d ∧ q ≠ t := by
            simpa [support, and_assoc] using hq
          apply (SymbolicNative.Circuit.fresh_realize q _).mp
          rw [SymbolicNative.Circuit.realize_ofNamed]
          have hc : (NativeGate.cnot d t hs.2.2).Fresh c := by
            simp [NativeGate.Fresh, NativeGate.support, hs.1, hs.2.1]
          have hqbody : (NativeGate.cnot d t hs.2.2).Fresh q := by
            simp [NativeGate.Fresh, NativeGate.support, hqs.2.1, hqs.2.2]
          simpa only [NativeGate.controlAt] using
            NativeGate.controlAt_fresh c q (.cnot d t hs.2.2) hc hqbody hqs.1
        · rw [SymbolicNative.Circuit.realize_ofNamed, SQIR.Circuit.matrix_toNative,
            nativeToffoli_matrix]
          apply Subtype.ext
          ext a b
          rw [Matrix.unitaryPerm_apply, compile_matrix_apply]
          have he : (Circuit.controlled c (.controlled d (.x t))).inverse.eval a =
              Function.update a t (a t ^^ (a c && a d)) := eval_toffoli c d t a
          rw [he]
          rfl⟩
  | .controlled c p, hp =>
      let body := compileOptimizedWithProof p hp.2
      ⟨SymbolicNative.Circuit.controlAt c body.val (body.property.1 c hp.1), by
        refine ⟨?_, ?_, ?_⟩
        · intro q hq
          have hs : q ≠ c ∧ q ∉ p.support := by simpa [support] using hq
          apply (SymbolicNative.Circuit.fresh_realize q _).mp
          rw [SymbolicNative.Circuit.realize_controlAt]
          exact NativeCircuit.controlAt_fresh c q _ _
            ((SymbolicNative.Circuit.fresh_realize q body.val).mpr (body.property.1 q hs.2)) hs.1
        · rw [SymbolicNative.Circuit.realize_controlAt]
          apply Subtype.ext
          ext a b
          rw [NativeCircuit.controlAt_matrix_apply, body.property.2.1,
            compile_controlled, NativeCircuit.controlAt_matrix_apply]
        · rw [← SymbolicNative.Circuit.length_realize, SymbolicNative.Circuit.realize_controlAt]
          exact (NativeCircuit.controlAt_length_le c _ _).trans
            (by simpa only [SymbolicNative.Circuit.length_realize, nativeBound] using
              Nat.mul_le_mul_left 15 body.property.2.2)⟩
  | .seq p q, hp =>
      let left := compileOptimizedWithProof p hp.1
      let right := compileOptimizedWithProof q hp.2
      ⟨left.val ++ right.val, by
        refine ⟨?_, ?_, ?_⟩
        · intro r hr
          have hs : r ∉ p.support ∧ r ∉ q.support := by simpa [support] using hr
          intro g hg
          rcases List.mem_append.mp hg with hg | hg
          · exact left.property.1 r hs.1 g hg
          · exact right.property.1 r hs.2 g hg
        · rw [SymbolicNative.Circuit.realize_append, NativeCircuit.matrix_append,
            left.property.2.1, right.property.2.1, compile_seq, NativeCircuit.matrix_append]
        · simpa only [List.length_append, nativeBound] using
            Nat.add_le_add left.property.2.2 right.property.2.2⟩

/-- Practical executable emitter, retaining the verified source CNOT/Toffoli peepholes. -/
def compileSymbolicOptimized {n : Nat} (p : Circuit n) (hp : p.Valid) : SymbolicNative.Circuit n :=
  (compileOptimizedWithProof p hp).val

theorem compileSymbolicOptimized_fresh {n : Nat} (p : Circuit n) (hp : p.Valid) (q : Fin n)
    (hq : q ∉ p.support) : SymbolicNative.Circuit.Fresh q (p.compileSymbolicOptimized hp) :=
  (compileOptimizedWithProof p hp).property.1 q hq

theorem realize_compileSymbolicOptimized_matrix {n : Nat} (p : Circuit n) (hp : p.Valid) :
    (p.compileSymbolicOptimized hp).realize.matrix = (p.compile hp).matrix :=
  (compileOptimizedWithProof p hp).property.2.1

theorem compileSymbolicOptimized_basis {n : Nat} (p : Circuit n) (hp : p.Valid)
    (input : Register n) :
    (p.compileSymbolicOptimized hp).realize.matrix.val.mulVec (Pi.single input 1) =
      Pi.single (p.eval input) 1 := by
  rw [realize_compileSymbolicOptimized_matrix]
  exact compile_basis p hp input

theorem compileSymbolicOptimized_length_le {n : Nat} (p : Circuit n) (hp : p.Valid) :
    (p.compileSymbolicOptimized hp).length ≤ p.nativeBound :=
  (compileOptimizedWithProof p hp).property.2.2

end SQIR.Shor.Reversible.Circuit
