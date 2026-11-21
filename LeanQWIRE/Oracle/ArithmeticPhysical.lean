/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQWIRE.Oracle.Arithmetic
public import LeanQWIRE.Oracle.Reversible
public import LeanQWIRE.Oracle.Physical

/-! # Physical local-gate synthesis of the ripple adder

Carry computation, recursive addition, and carry uncomputation are retained in a typed
NOT/CNOT/Toffoli syntax. All context rearrangements are structural `WireIso` routes.
-/

@[expose] public section

namespace LeanQWIRE.Oracle.Arithmetic

namespace Routing

/-- A layout treats each register block as an atom while retaining its tensor association. -/
inductive Layout where
  | atom (w : Wire)
  | pair (left right : Layout)

def Layout.wire : Layout → Wire
  | .atom w => w
  | .pair a b => .tensor a.wire b.wire

def Layout.blocks : Layout → List Wire
  | .atom w => [w]
  | .pair a b => a.blocks ++ b.blocks

def tuple : List Wire → Wire
  | [] => .unit
  | a :: rest => .tensor a (tuple rest)

def append (a b : List Wire) : WireIso (Wire.tensor (tuple a) (tuple b)) (tuple (a ++ b)) :=
  match a with
  | [] => .unitLeft _
  | x :: xs => (WireIso.assoc x (tuple xs) (tuple b)).trans (WireIso.tensor (.id x) (append xs b))

def Layout.normalize : (l : Layout) → WireIso l.wire (tuple l.blocks)
  | .atom w => (WireIso.unitRight w).symm
  | .pair a b => (WireIso.tensor a.normalize b.normalize).trans (append a.blocks b.blocks)

def prefixed (xs : List Wire) (w : Wire) : Wire := xs.foldr Wire.tensor w

def under (xs : List Wire) {a b : Wire} (r : WireIso a b) :
    WireIso (prefixed xs a) (prefixed xs b) :=
  match xs with
  | [] => r
  | x :: rest => .tensor (.id x) (under rest r)

/-- Select one block and retain the order of all the other blocks. -/
def pick (pre : List Wire) (a : Wire) (post : List Wire) :
    WireIso (tuple (pre ++ a :: post)) (Wire.tensor a (tuple (pre ++ post))) :=
  match pre with
  | [] => .id _
  | x :: xs =>
    (WireIso.tensor (.id x) (pick xs a post)).trans
      ((WireIso.assoc x a (tuple (xs ++ post))).symm.trans
        ((WireIso.tensor (WireIso.swap x a) (.id _)).trans (WireIso.assoc a x (tuple (xs ++ post)))))

end Routing

open Routing

abbrev q : Layout := .atom .qubit
abbrev block (n : ℕ) : Layout := .atom (register n)
abbrev pair := Layout.pair

def fullLayout : Layout := pair (pair q (pair q q)) (pair q q)
def cnotLayout : Layout := pair (pair q q) (pair q (pair q q))
def toffoliLayout : Layout := pair (pair (pair q q) q) (pair q q)

def fullCnotRoute (select : WireIso (tuple [.qubit, .qubit, .qubit, .qubit, .qubit])
    (tuple [.qubit, .qubit, .qubit, .qubit, .qubit])) :
    WireIso fullAdderWire (Wire.tensor (Wire.tensor .qubit .qubit)
      (Wire.tensor .qubit (Wire.tensor .qubit .qubit))) :=
  fullLayout.normalize.trans (select.trans cnotLayout.normalize.symm)

def fullToffoliRoute (select : WireIso (tuple [.qubit, .qubit, .qubit, .qubit, .qubit])
    (tuple [.qubit, .qubit, .qubit, .qubit, .qubit])) :
    WireIso fullAdderWire (Wire.tensor (Wire.tensor (Wire.tensor .qubit .qubit) .qubit)
      (Wire.tensor .qubit .qubit)) :=
  fullLayout.normalize.trans (select.trans toffoliLayout.normalize.symm)

def sumCinRoute := fullCnotRoute
  (under [.qubit] (pick [.qubit, .qubit] .qubit [.qubit]))

def sumXRoute := fullCnotRoute
  ((pick [.qubit] .qubit [.qubit, .qubit, .qubit]).trans
    (under [.qubit] (pick [.qubit, .qubit] .qubit [.qubit])))

def sumYRoute := fullCnotRoute
  ((pick [.qubit, .qubit] .qubit [.qubit, .qubit]).trans
    (under [.qubit] (pick [.qubit, .qubit] .qubit [.qubit])))

def carryCinXRoute := fullToffoliRoute
  (under [.qubit, .qubit] (pick [.qubit, .qubit] .qubit []))

def carryCinYRoute := fullToffoliRoute
  ((under [.qubit] (pick [.qubit] .qubit [.qubit, .qubit])).trans
    (under [.qubit, .qubit] (pick [.qubit, .qubit] .qubit [])))

def carryXYRoute := fullToffoliRoute
  ((pick [.qubit] .qubit [.qubit, .qubit, .qubit]).trans
    ((under [.qubit] (pick [.qubit] .qubit [.qubit, .qubit])).trans
      (under [.qubit, .qubit] (pick [.qubit, .qubit] .qubit []))))

/-- Execute a local gate with an unchanged spectator block, then undo the route. -/
def routed {a b rest : Wire} (r : WireIso a (Wire.tensor b rest))
    (g : Reversible b b) : Reversible a a :=
  .seq (.relabel r) (.seq (.par g (.id rest)) (.relabel r.symm))

/-- Actual local-gate implementation of the full adder. -/
def fullAdderPhysical : Reversible fullAdderWire fullAdderWire :=
  .seq (routed sumCinRoute .cnot)
    (.seq (routed sumXRoute .cnot)
      (.seq (routed sumYRoute .cnot)
        (.seq (routed carryCinXRoute .toffoli)
          (.seq (routed carryCinYRoute .toffoli) (routed carryXYRoute .toffoli)))))

/-- The carry-only physical stage, whose dagger clears the temporary carry. -/
def carryPhysical : Reversible fullAdderWire fullAdderWire :=
  .seq (routed carryCinXRoute .toffoli)
    (.seq (routed carryCinYRoute .toffoli) (routed carryXYRoute .toffoli))

def stageSource (n : ℕ) : Layout :=
  pair (pair (pair (pair q (block n)) (pair (pair q (block n)) q))
    (pair (pair q (block n)) q)) (pair q (block n))

def stageTarget (n : ℕ) : Layout :=
  pair fullLayout
    (pair (pair (block n) (block n)) (pair (pair (block n) q) (block n)))

def tailTarget (n : ℕ) : Layout :=
  pair (pair (pair (pair (block n) (pair (block n) q)) (pair (block n) q)) (block n))
    (pair q (pair q (pair q q)))

def stageShuffle (n : ℕ) : WireIso
    (tuple [.qubit, register n, .qubit, register n, .qubit,
      .qubit, register n, .qubit, .qubit, register n])
    (tuple [.qubit, .qubit, .qubit, .qubit, .qubit,
      register n, register n, register n, .qubit, register n]) :=
  (pick [.qubit, register n, .qubit, register n] .qubit
    [.qubit, register n, .qubit, .qubit, register n]).trans
    ((under [.qubit, .qubit] (pick [register n] .qubit
      [register n, .qubit, register n, .qubit, .qubit, register n])).trans
      ((under [.qubit, .qubit, .qubit] (pick [register n, register n] .qubit
        [register n, .qubit, .qubit, register n])).trans
        (under [.qubit, .qubit, .qubit, .qubit]
          (pick [register n, register n, register n, .qubit] .qubit [register n]))))

def tailShuffle (n : ℕ) : WireIso
    (tuple [.qubit, register n, .qubit, register n, .qubit,
      .qubit, register n, .qubit, .qubit, register n])
    (tuple [register n, register n, .qubit, register n, .qubit,
      register n, .qubit, .qubit, .qubit, .qubit]) :=
  (pick [.qubit] (register n)
    [.qubit, register n, .qubit, .qubit, register n, .qubit, .qubit, register n]).trans
    ((under [register n] (pick [.qubit, .qubit] (register n)
      [.qubit, .qubit, register n, .qubit, .qubit, register n])).trans
      ((under [register n, register n]
        (pick [.qubit, .qubit, .qubit, .qubit, register n, .qubit] .qubit [register n])).trans
        ((under [register n, register n, .qubit]
          (pick [.qubit, .qubit, .qubit, .qubit] (register n) [.qubit, register n])).trans
          ((under [register n, register n, .qubit, register n]
            (pick [.qubit, .qubit, .qubit, .qubit] .qubit [register n])).trans
            ((under [register n, register n, .qubit, register n, .qubit]
              (pick [.qubit, .qubit, .qubit, .qubit] (register n) [])).trans
              (under [register n, register n, .qubit, register n, .qubit, register n]
                (pick [.qubit, .qubit] .qubit [.qubit])))))))

/-- Route the next full-adder stage out of the larger ripple state. -/
def rippleStepRoute (n : ℕ) : WireIso (rippleWire (n + 1))
    (Wire.tensor fullAdderWire
      (Wire.tensor (Wire.tensor (register n) (register n))
        (Wire.tensor (Wire.tensor (register n) .qubit) (register n)))) :=
  (stageSource n).normalize.trans ((stageShuffle n).trans (stageTarget n).normalize.symm)

/-- Route the recursive ripple registers, leaving the four processed bits as spectators. -/
def rippleTailRoute (n : ℕ) : WireIso (rippleWire (n + 1))
    (Wire.tensor (rippleWire n) (Wire.tensor .qubit (Wire.tensor .qubit (Wire.tensor .qubit .qubit)))) :=
  (stageSource n).normalize.trans ((tailShuffle n).trans (tailTarget n).normalize.symm)

set_option maxRecDepth 10000 in
theorem fullAdderPhysical_basis : fullAdderPhysical.basis = fullAdder := by
  ext ⟨⟨cin, x, y⟩, ⟨s, c⟩⟩
  cases cin <;> cases x <;> cases y <;> cases s <;> cases c <;> rfl

set_option maxRecDepth 10000 in
theorem carryPhysical_dagger_basis :
    carryPhysical.dagger.basis = Network.run (Network.inverse carryNetwork) := by
  ext ⟨⟨cin, x, y⟩, ⟨s, c⟩⟩
  cases cin <;> cases x <;> cases y <;> cases s <;> cases c <;> rfl

def stageRestEquiv (n : ℕ) :=
  Equiv.prodCongr (Equiv.prodCongr (registerEquiv n) (registerEquiv n))
    (Equiv.prodCongr (Equiv.prodCongr (registerEquiv n) (Equiv.refl Bool)) (registerEquiv n))

set_option maxRecDepth 10000 in
theorem rippleStepRoute_diagram (n : ℕ) :
    (rippleStepRoute n).basis.trans
      (Equiv.prodCongr (Equiv.refl fullAdderWire.Basis) (stageRestEquiv n)) =
      (rippleStateEquiv (n + 1)).trans (rippleStep n) := by
  apply Equiv.ext
  intro x
  rfl

set_option maxRecDepth 10000 in
theorem rippleTailRoute_diagram (n : ℕ) :
    (rippleTailRoute n).basis.trans
      (Equiv.prodCongr (rippleStateEquiv n) (Equiv.refl (Bool × Bool × Bool × Bool))) =
      (rippleStateEquiv (n + 1)).trans (rippleTail n) := by
  apply Equiv.ext
  intro x
  rfl

/-- The routed operation may use coordinate changes on both the active and spectator blocks. -/
theorem routed_inState {S T U : Type} {a b c : Wire}
    (e : a.Basis ≃ S) (f : b.Basis ≃ T) (h : c.Basis ≃ U)
    (r : WireIso a (.tensor b c)) (i : S ≃ T × U)
    (hr : r.basis.trans (Equiv.prodCongr f h) = e.trans i) (p : Reversible b b) :
    (routed r p).inState e = Network.liftGate i (p.inState f) := by
  have he : r.basis = (e.trans i).trans (Equiv.prodCongr f h).symm := by
    calc
      r.basis = (r.basis.trans (Equiv.prodCongr f h)).trans
          (Equiv.prodCongr f h).symm := by
        apply Equiv.ext
        intro x
        exact ((Equiv.prodCongr f h).symm_apply_apply (r.basis x)).symm
      _ = _ := by rw [hr]
  ext s
  simp [Reversible.inState, routed, Reversible.basis, WireIso.basis, he,
    Network.liftGate, Prod.map_map, Function.comp_def]
  rfl

def baseSource : Layout :=
  pair (pair (pair (.atom .unit) (pair (.atom .unit) q)) (pair (.atom .unit) q)) (.atom .unit)

def baseTarget : Layout :=
  pair (pair q q) (pair (.atom .unit) (pair (.atom .unit) (pair (.atom .unit) (.atom .unit))))

def rippleBaseRoute : WireIso (rippleWire 0)
    (.tensor (.tensor .qubit .qubit) (.tensor .unit (.tensor .unit (.tensor .unit .unit)))) :=
  baseSource.normalize.trans
    (((pick [.unit, .unit] .qubit [.unit, .qubit, .unit]).trans
      (under [.qubit] (pick [.unit, .unit, .unit] .qubit [.unit]))).trans
        baseTarget.normalize.symm)

/-- Physical ripple-carry synthesis with only local gates and structural routes. -/
def ripplePhysical : (n : ℕ) → Reversible (rippleWire n) (rippleWire n)
  | 0 => routed rippleBaseRoute .cnot
  | n + 1 => (routed (rippleStepRoute n) fullAdderPhysical).seq
      ((routed (rippleTailRoute n) (ripplePhysical n)).seq
        (routed (rippleStepRoute n) carryPhysical.dagger))

theorem inState_refl {w : Wire} (p : Reversible w w) :
    p.inState (Equiv.refl w.Basis) = p.basis := by
  apply Equiv.ext
  intro x
  rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem ripplePhysical_correct (n : ℕ) :
    (ripplePhysical n).inState (rippleStateEquiv n) = Network.run (rippleNetwork n) := by
  induction n with
  | zero =>
    apply Equiv.ext
    rintro ⟨⟨⟨x, y, cin⟩, ⟨s, cout⟩⟩, work⟩
    have hx : x = Fin.elim0 := Subsingleton.elim _ _
    have hy : y = Fin.elim0 := Subsingleton.elim _ _
    have hs : s = Fin.elim0 := Subsingleton.elim _ _
    have hw : work = Fin.elim0 := Subsingleton.elim _ _
    subst x; subst y; subst s; subst work
    cases cin <;> cases cout <;> ext i <;> first | exact Fin.elim0 i | rfl
  | succ n ih =>
    have hf : fullAdderPhysical.inState (Equiv.refl fullAdderWire.Basis) =
        Network.run fullAdderNetwork := by
      rw [inState_refl, fullAdderPhysical_basis]
      apply Equiv.ext
      rintro ⟨⟨cin, x, y⟩, ⟨s, c⟩⟩
      exact (fullAdderNetwork_run cin x y s c).symm
    have hc : carryPhysical.dagger.inState (Equiv.refl fullAdderWire.Basis) =
        Network.run (Network.inverse carryNetwork) := by
      rw [inState_refl]
      exact carryPhysical_dagger_basis
    simp only [ripplePhysical, Reversible.inState_seq]
    rw [routed_inState (rippleStateEquiv (n + 1)) (Equiv.refl fullAdderWire.Basis)
        (stageRestEquiv n) (rippleStepRoute n) (rippleStep n) (rippleStepRoute_diagram n),
      routed_inState (rippleStateEquiv (n + 1)) (rippleStateEquiv n)
        (Equiv.refl _) (rippleTailRoute n) (rippleTail n) (rippleTailRoute_diagram n),
      routed_inState (rippleStateEquiv (n + 1)) (Equiv.refl fullAdderWire.Basis)
        (stageRestEquiv n) (rippleStepRoute n) (rippleStep n) (rippleStepRoute_diagram n),
      hf, hc, ih]
    simp only [rippleNetwork, Network.run_append_perm, Network.run_lift_perm]
    rfl

/-- The physical local-gate syntax and the executable ripple network induce the same bijection. -/
theorem ripplePhysical_basis (n : ℕ) :
    (ripplePhysical n).basis =
      Network.onWire (rippleStateEquiv n) (Network.run (rippleNetwork n)) := by
  apply Equiv.ext
  intro x
  apply (rippleStateEquiv n).injective
  have h := congrArg (fun p => p (rippleStateEquiv n x)) (ripplePhysical_correct n)
  change rippleStateEquiv n
    ((ripplePhysical n).basis ((rippleStateEquiv n).symm (rippleStateEquiv n x))) = _ at h
  rw [Equiv.symm_apply_apply] at h
  change rippleStateEquiv n ((ripplePhysical n).basis x) =
    rippleStateEquiv n ((rippleStateEquiv n).symm
      (Network.run (rippleNetwork n) (rippleStateEquiv n x)))
  rw [Equiv.apply_symm_apply]
  exact h

/-- A circuit whose permutation gates are restricted to the local CNOT and Toffoli arities. -/
def ripplePhysicalCircuit (n : ℕ) : Circuit (rippleWire n) (rippleWire n) :=
  (ripplePhysical n).toCircuit

theorem ripplePhysicalCircuit_denote (n : ℕ) (mode : Mode) :
    (ripplePhysicalCircuit n).denote mode =
      MatrixMap.submatrix ℂ
        (Network.onWire (rippleStateEquiv n) (Network.run (rippleNetwork n))).symm := by
  rw [ripplePhysicalCircuit, Reversible.toCircuit_denote, ripplePhysical_basis]

/-- Initialize, execute the physical ripple adder, and clear its carry register. -/
def ripplePhysicalOracleCircuit (n : ℕ) : Circuit (rippleDataWire n) (rippleDataWire n) :=
  Circuit.withWorkspace (rippleDataWire n) (register n) (register_isQuantum n)
    (carryCleanBasis n) (ripplePhysicalCircuit n)

/-- Full quantum specification of the physical ripple adder, including valid scratch cleanup. -/
theorem ripplePhysicalOracleCircuit_denote (n : ℕ) (mode : Mode) :
    (ripplePhysicalOracleCircuit n).denote mode =
      MatrixMap.submatrix ℂ (rippleDataPerm n).symm :=
  Circuit.withWorkspace_denote (rippleDataWire n) (register n) (register_isQuantum n)
    (carryCleanBasis n) (ripplePhysicalCircuit n)
    (Network.onWire (rippleStateEquiv n) (Network.run (rippleNetwork n)))
    (rippleDataPerm n) (ripplePhysicalCircuit_denote n) (rippleNetwork_clean_action n) mode

theorem ripplePhysicalOracleCircuit_valid (n : ℕ) :
    (ripplePhysicalOracleCircuit n).ValidAncilla :=
  Circuit.withWorkspace_valid (rippleDataWire n) (register n) (register_isQuantum n)
    (carryCleanBasis n) (ripplePhysicalCircuit n)
    (Network.onWire (rippleStateEquiv n) (Network.run (rippleNetwork n)))
    (rippleDataPerm n) (ripplePhysicalCircuit_denote n) (rippleNetwork_clean_action n)

/-- Wire routing adds no gates; the local full-adder stage has exactly six gates. -/
theorem fullAdderPhysical_gateCount : fullAdderPhysical.gateCount = 6 := rfl

theorem carryPhysical_gateCount : carryPhysical.gateCount = 3 := rfl

/-- Exact physical gate count, excluding initialization and cleanup. -/
theorem ripplePhysical_gateCount (n : ℕ) : (ripplePhysical n).gateCount = 9 * n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [ripplePhysical, routed, Reversible.gateCount, Reversible.gateCount_dagger,
      fullAdderPhysical_gateCount, carryPhysical_gateCount, ih]
    omega

end LeanQWIRE.Oracle.Arithmetic
