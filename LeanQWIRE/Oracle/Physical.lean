/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQWIRE.Oracle.Compiler
public import LeanQWIRE.Oracle.Reversible

/-! # Local-gate lowering of Boolean oracle compilation

This backend retains named NOT, CNOT and Toffoli gates and explicit structural wire routing.
-/

@[expose] public section

namespace LeanQWIRE.Oracle

/-- Apply a local reversible circuit with explicitly routed unchanged spectators. -/
def Reversible.routed {a b c : Wire} (r : WireIso a (.tensor b c))
    (p : Reversible b b) : Reversible a a :=
  (Reversible.relabel r).seq ((p.par (.id c)).seq (.relabel r.symm))

/-- Express a reversible physical circuit in a chosen classical state coordinate system. -/
def Reversible.inState {S : Type} {w : Wire} (e : w.Basis ≃ S)
    (p : Reversible w w) : Equiv.Perm S := (e.symm.trans p.basis).trans e

theorem Reversible.inState_seq {S : Type} {w : Wire} (e : w.Basis ≃ S)
    (p q : Reversible w w) :
    (p.seq q).inState e = (p.inState e).trans (q.inState e) := by
  ext s
  simp [inState, basis]

theorem Reversible.inState_dagger {S : Type} {w : Wire} (e : w.Basis ≃ S)
    (p : Reversible w w) : p.dagger.inState e = (p.inState e).symm := by
  ext s
  simp [inState, basis_dagger]

theorem Reversible.inState_routed {S T : Type} {a b c : Wire}
    (e : a.Basis ≃ S) (f : b.Basis ≃ T) (r : WireIso a (.tensor b c))
    (i : S ≃ T × c.Basis)
    (hr : r.basis.trans (Equiv.prodCongr f (Equiv.refl c.Basis)) = e.trans i)
    (p : Reversible b b) :
    (Reversible.routed r p).inState e = Network.liftGate i (p.inState f) := by
  have he : r.basis = (e.trans i).trans (Equiv.prodCongr f (Equiv.refl c.Basis)).symm := by
    calc
      r.basis = (r.basis.trans (Equiv.prodCongr f (Equiv.refl c.Basis))).trans
          (Equiv.prodCongr f (Equiv.refl c.Basis)).symm := by
        apply Equiv.ext
        intro x
        exact ((Equiv.prodCongr f (Equiv.refl c.Basis)).symm_apply_apply (r.basis x)).symm
      _ = _ := by rw [hr]
  ext s
  simp [inState, routed, basis, WireIso.basis, he, Network.liftGate,
    Prod.map_map, Function.comp_def]

/-- Exchange the middle factors of a product, using only structural routing. -/
def middleSwap (a b c d : Wire) :
    WireIso (.tensor (.tensor a b) (.tensor c d)) (.tensor (.tensor a c) (.tensor b d)) :=
  (WireIso.assoc a b (.tensor c d)).trans
    ((WireIso.tensor (.id a) (WireIso.assoc b c d).symm).trans
      ((WireIso.tensor (.id a) (WireIso.tensor (WireIso.swap b c) (.id d))).trans
        ((WireIso.tensor (.id a) (WireIso.assoc c b d)).trans (WireIso.assoc a c (.tensor b d)).symm)))

/-- Move one input qubit to the head of a register, preserving all other input qubits. -/
def focusRegister : (n : ℕ) → Fin (n + 1) →
    WireIso (register (n + 1)) (.tensor .qubit (register n))
  | 0, _ => .id _
  | n + 1, i => Fin.cases (.id _) (fun j =>
      (WireIso.tensor (.id .qubit) (focusRegister n j)).trans
        ((WireIso.assoc .qubit .qubit (register n)).symm.trans
          ((WireIso.tensor (WireIso.swap .qubit .qubit) (.id (register n))).trans
            (WireIso.assoc .qubit .qubit (register n))))) i

theorem focusRegister_selected (n : ℕ) (i : Fin (n + 1)) (x : (register (n + 1)).Basis) :
    ((focusRegister n i).basis x).1 = registerEquiv (n + 1) x i := by
  induction n with
  | zero =>
    have hi : i = 0 := Fin.eq_zero i
    subst i
    rfl
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · change ((focusRegister n j).basis x.2).1 = registerEquiv (n + 1) x.2 j
      exact ih j x.2

/-- Route an input control and the separate result target next to one another. -/
def variableRoute (n : ℕ) (i : Fin (n + 1)) :
    WireIso (.tensor (.tensor (register (n + 1)) .qubit) .unit)
      (.tensor (.tensor .qubit .qubit) (.tensor (register n) .unit)) :=
  (WireIso.tensor
      ((WireIso.tensor (focusRegister n i) (.id .qubit)).trans
        ((WireIso.assoc .qubit (register n) .qubit).trans
          ((WireIso.tensor (.id .qubit) (WireIso.swap (register n) .qubit)).trans
            (WireIso.assoc .qubit .qubit (register n)).symm)))
      (.id .unit)).trans
    (WireIso.assoc (.tensor .qubit .qubit) (register n) .unit)

def xorLeftRoute {n : ℕ} (e f : BoolExpr n) :
    WireIso (e.xor f).compiledWire (.tensor e.compiledWire f.work) :=
  (WireIso.assoc (.tensor (register n) .qubit) e.work f.work).symm

def xorRightRoute {n : ℕ} (e f : BoolExpr n) :
    WireIso (e.xor f).compiledWire (.tensor f.compiledWire e.work) :=
  (WireIso.tensor (.id (.tensor (register n) .qubit)) (WireIso.swap e.work f.work)).trans
    (WireIso.assoc (.tensor (register n) .qubit) f.work e.work).symm

def andLeftRoute {n : ℕ} (e f : BoolExpr n) :
    WireIso (e.and f).compiledWire
      (.tensor e.compiledWire (.tensor .qubit (.tensor .qubit f.work))) :=
  (middleSwap (register n) .qubit (.tensor .qubit e.work) (.tensor .qubit f.work)).trans
    (WireIso.tensor (WireIso.assoc (register n) .qubit e.work).symm
      (.id (.tensor .qubit (.tensor .qubit f.work))))

def andRightRoute {n : ℕ} (e f : BoolExpr n) :
    WireIso (e.and f).compiledWire
      (.tensor f.compiledWire (.tensor .qubit (.tensor .qubit e.work))) :=
  (WireIso.tensor (.id (.tensor (register n) .qubit))
    (WireIso.swap (.tensor .qubit e.work) (.tensor .qubit f.work))).trans
    ((middleSwap (register n) .qubit (.tensor .qubit f.work) (.tensor .qubit e.work)).trans
      (WireIso.tensor (WireIso.assoc (register n) .qubit f.work).symm
        (.id (.tensor .qubit (.tensor .qubit e.work)))))

def conjunctionRoute {n : ℕ} (e f : BoolExpr n) :
    WireIso (e.and f).compiledWire
      (.tensor (.tensor (.tensor .qubit .qubit) .qubit)
        (.tensor (register n) (.tensor e.work f.work))) :=
  (WireIso.tensor (.id (.tensor (register n) .qubit))
    (middleSwap .qubit e.work .qubit f.work)).trans
    ((middleSwap (register n) .qubit (.tensor .qubit .qubit) (.tensor e.work f.work)).trans
      ((WireIso.tensor (WireIso.swap (register n) (.tensor .qubit .qubit))
        (.id (.tensor .qubit (.tensor e.work f.work)))).trans
        (middleSwap (.tensor .qubit .qubit) (register n) .qubit (.tensor e.work f.work))))

theorem xorLeftRoute_diagram {n : ℕ} (e f : BoolExpr n) :
    (xorLeftRoute e f).basis.trans (Equiv.prodCongr e.stateEquiv (Equiv.refl f.work.Basis)) =
      (e.xor f).stateEquiv.trans (xorLeft e f) := by
  ext x <;> rfl

theorem xorRightRoute_diagram {n : ℕ} (e f : BoolExpr n) :
    (xorRightRoute e f).basis.trans (Equiv.prodCongr f.stateEquiv (Equiv.refl e.work.Basis)) =
      (e.xor f).stateEquiv.trans (xorRight e f) := by
  ext x <;> rfl

theorem andLeftRoute_diagram {n : ℕ} (e f : BoolExpr n) :
    (andLeftRoute e f).basis.trans (Equiv.prodCongr e.stateEquiv
      (Equiv.refl (Bool × (Bool × f.work.Basis)))) =
      (e.and f).stateEquiv.trans (andLeft e f) := by
  ext x <;> rfl

theorem andRightRoute_diagram {n : ℕ} (e f : BoolExpr n) :
    (andRightRoute e f).basis.trans (Equiv.prodCongr f.stateEquiv
      (Equiv.refl (Bool × (Bool × e.work.Basis)))) =
      (e.and f).stateEquiv.trans (andRight e f) := by
  ext x <;> rfl

def targetNot (a b : Wire) : Reversible (.tensor (.tensor a .qubit) b)
    (.tensor (.tensor a .qubit) b) :=
  (.par (.par (.id a) .not) (.id b))

def variablePhysical : (n : ℕ) → (i : Fin n) →
    Reversible (BoolExpr.var i).compiledWire (BoolExpr.var i).compiledWire
  | 0, i => Fin.elim0 i
  | n + 1, i => Reversible.routed (variableRoute n i) .cnot

/-- Source-recursive compiler with local arities retained in executable syntax. -/
def BoolExpr.physical {n : ℕ} : (e : BoolExpr n) → Reversible e.compiledWire e.compiledWire
  | .const false => .id _
  | .const true => targetNot (register n) .unit
  | .var i => variablePhysical n i
  | .not e => e.physical.seq (targetNot (register n) e.work)
  | .xor e f => (Reversible.routed (xorLeftRoute e f) e.physical).seq
      (Reversible.routed (xorRightRoute e f) f.physical)
  | .and e f =>
      ((((Reversible.routed (andLeftRoute e f) e.physical).seq
        (Reversible.routed (andRightRoute e f) f.physical)).seq
        (Reversible.routed (conjunctionRoute e f) .toffoli)).seq
        (Reversible.routed (andRightRoute e f) f.physical.dagger)).seq
        (Reversible.routed (andLeftRoute e f) e.physical.dagger)

theorem targetNot_inState {n : ℕ} (e : BoolExpr n) :
    (targetNot (register n) e.work).inState e.stateEquiv =
      targetXor (fun _ => true) := by
  apply Equiv.ext
  rintro ⟨⟨x, t⟩, s⟩
  change ((registerEquiv n ((registerEquiv n).symm x), !t), s) = ((x, t ^^ true), s)
  simp

theorem variablePhysical_basis (n : ℕ) (i : Fin (n + 1))
    (x : (register (n + 1)).Basis) (t : Bool) (u : Unit) :
    (variablePhysical (n + 1) i).basis ((x, t), u) =
      ((x, t ^^ registerEquiv (n + 1) x i), u) := by
  change (((focusRegister n i).basis.symm ((focusRegister n i).basis x),
    t ^^ ((focusRegister n i).basis x).1), u) = _
  rw [Equiv.symm_apply_apply, focusRegister_selected]

theorem variablePhysical_inState {n : ℕ} (i : Fin n) :
    (variablePhysical n i).inState (BoolExpr.var i).stateEquiv =
      targetXor (A := Assignment n) (S := Unit) (fun s => s.1 i) := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    apply Equiv.ext
    rintro ⟨⟨x, t⟩, u⟩
    change (BoolExpr.var i).stateEquiv
      ((variablePhysical (n + 1) i).basis (((registerEquiv (n + 1)).symm x, t), u)) = _
    rw [variablePhysical_basis]
    change ((registerEquiv (n + 1) ((registerEquiv (n + 1)).symm x),
      t ^^ registerEquiv (n + 1) ((registerEquiv (n + 1)).symm x) i), u) =
        ((x, t ^^ x i), u)
    simp

theorem conjunctionPhysical_inState {n : ℕ} (e f : BoolExpr n) :
    (Reversible.routed (conjunctionRoute e f) .toffoli).inState (e.and f).stateEquiv =
      targetXor (A := Assignment n) (S := (e.and f).work.Basis)
        (fun s => s.2.1.1 && s.2.2.1) := by
  apply Equiv.ext
  rintro ⟨⟨x, t⟩, ⟨u, a⟩, v, b⟩
  change ((registerEquiv n ((registerEquiv n).symm x), t ^^ (u && v)),
    ((u, a), (v, b))) = _
  simp [targetXor]

/-- Physical routing and local gates implement exactly the original reversible network. -/
theorem BoolExpr.physical_correct {n : ℕ} (e : BoolExpr n) :
    e.physical.inState e.stateEquiv = Network.run e.compile := by
  induction e with
  | const b =>
    cases b
    · apply Equiv.ext
      intro s
      change (BoolExpr.const false).stateEquiv ((BoolExpr.const false).stateEquiv.symm s) = s
      exact Equiv.apply_symm_apply _ s
    · rw [physical, targetNot_inState]
      rfl
  | var i => rw [physical, variablePhysical_inState]; rfl
  | not e ih =>
    rw [physical, Reversible.inState_seq, ih, targetNot_inState, compile,
      Network.run_append_perm]
    rfl
  | xor e f ih jh =>
    rw [physical, Reversible.inState_seq,
      Reversible.inState_routed _ _ _ _ (xorLeftRoute_diagram e f),
      Reversible.inState_routed _ _ _ _ (xorRightRoute_diagram e f), ih, jh,
      compile, Network.run_append_perm, Network.run_lift_perm, Network.run_lift_perm]
  | and e f ih jh =>
    simp only [physical, Reversible.inState_seq]
    rw [Reversible.inState_routed _ _ _ _ (andLeftRoute_diagram e f),
      Reversible.inState_routed _ _ _ _ (andRightRoute_diagram e f),
      conjunctionPhysical_inState,
      Reversible.inState_routed _ _ _ _ (andRightRoute_diagram e f),
      Reversible.inState_routed _ _ _ _ (andLeftRoute_diagram e f),
      Reversible.inState_dagger, Reversible.inState_dagger, ih, jh]
    simp only [compile, Network.run_append_perm, Network.run_lift_perm,
      Network.run_inverse_perm, Network.run]
    rfl

theorem BoolExpr.physical_basis {n : ℕ} (e : BoolExpr n) :
    e.physical.basis = Network.onWire e.stateEquiv (Network.run e.compile) := by
  apply Equiv.ext
  intro x
  apply e.stateEquiv.injective
  have h := congrArg (fun p => p (e.stateEquiv x)) e.physical_correct
  change e.stateEquiv (e.physical.basis (e.stateEquiv.symm (e.stateEquiv x))) =
    Network.run e.compile (e.stateEquiv x) at h
  rw [Equiv.symm_apply_apply] at h
  change e.stateEquiv (e.physical.basis x) =
    e.stateEquiv (e.stateEquiv.symm (Network.run e.compile (e.stateEquiv x)))
  rw [Equiv.apply_symm_apply]
  exact h

/-- Local-gate circuit realization; no full-register reversible gate is used by this backend. -/
def BoolExpr.physicalCircuit {n : ℕ} (e : BoolExpr n) :
    Circuit e.compiledWire e.compiledWire := e.physical.toCircuit

theorem BoolExpr.physicalCircuit_denote {n : ℕ} (e : BoolExpr n) (mode : Mode) :
    e.physicalCircuit.denote mode =
      MatrixMap.submatrix ℂ (Network.onWire e.stateEquiv (Network.run e.compile)).symm := by
  rw [physicalCircuit, Reversible.toCircuit_denote, physical_basis]

theorem BoolExpr.physicalCircuit_equiv {n : ℕ} (e : BoolExpr n) (mode : Mode) :
    e.physicalCircuit.denote mode = e.circuit.denote mode := by
  rw [physicalCircuit_denote, circuit_denote]

theorem BoolExpr.physicalCircuit_assertionFree {n : ℕ} (e : BoolExpr n) :
    e.physicalCircuit.AssertionFree := e.physical.toCircuit_assertionFree

/-- Structural routing introduces no additional elementary gates. -/
theorem BoolExpr.physical_gateCount {n : ℕ} (e : BoolExpr n) :
    e.physical.gateCount = e.gateCount := by
  induction e with
  | const b => cases b <;> rfl
  | var i =>
    cases n with
    | zero => exact Fin.elim0 i
    | succ n => rfl
  | not e ih => simp [physical, targetNot, Reversible.gateCount, gateCount, ih]
  | xor e f ih jh => simp [physical, Reversible.routed, Reversible.gateCount, gateCount, ih, jh]
  | and e f ih jh =>
    simp [physical, Reversible.routed, Reversible.gateCount, Reversible.gateCount_dagger,
      gateCount, ih, jh]

end LeanQWIRE.Oracle
