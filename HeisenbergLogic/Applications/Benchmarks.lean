/-
Copyright (c) 2026 LeanQWIRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HeisenbergLogic.Applications.GraphStates
public import HeisenbergLogic.Symbolic.Examples

/-! # Source benchmark families and exact result certificates

These definitions cover the pinned GHZ, repeated-T, parallel-T and complete-graph benchmark
families. Finite result codes are injective, so a successful comparison supplies the universal
operator/Hoare guarantee. Large corpus computations run separately from closed kernel proofs;
their execution times are measurements rather than a complexity theorem.
-/

@[expose] public section

namespace HeisenbergLogic.Applications.Benchmarks

open SQIR Symbolic Stabilizer

/-- Complete finite codes for exact assertion terms; no coefficient or phase is quotiented. -/
def assertionCodes {n : Nat} (a : Assertion n) : List (Coeff × List Pauli) :=
  a.map (fun t => (t.1, List.ofFn t.2))

theorem assertionCodes_injective {n : Nat} : Function.Injective (@assertionCodes n) := by
  apply List.map_injective_iff.mpr
  intro a b h
  apply Prod.ext
  · exact congrArg (fun t : Coeff × List Pauli => t.1) h
  · exact List.ofFn_injective (congrArg (fun t : Coeff × List Pauli => t.2) h)

/-- Compare actual additive output with an exact expected assertion, without recollection. -/
def assertionCheck {n : Nat} (c : Circuit n) (a b : Assertion n) : Bool :=
  decide ((forward c a).map assertionCodes = some (assertionCodes b))

/-- Successful finite-code equality certifies the actual complete operator transport. -/
theorem assertionCheck_sound {n : Nat} {c : Circuit n} {a b : Assertion n}
    (h : assertionCheck c a b = true) : Intertwines c a.denote b.denote := by
  have he := of_decide_eq_true h
  cases hf : forward c a with
  | none => simp [hf] at he
  | some out =>
    have hc : assertionCodes out = assertionCodes b := by simpa [hf] using he
    have ho : out = b := assertionCodes_injective hc
    subst out
    exact forward_sound hf

/-- Compare actual generator outputs through injective phase/word codes. -/
def rowsCheck {n : Nat} (c : Circuit n) (rs ss : List (PhasedPauli n)) : Bool :=
  decide ((Automation.forwardRows c rs).map (List.map PhasedPauli.code) =
    some (ss.map PhasedPauli.code))

theorem rowsCheck_sound {n : Nat} {c : Circuit n} {rs ss : List (PhasedPauli n)}
    (h : rowsCheck c rs ss = true) :
    TripleAll c (rs.map PhasedPauli.matrix) (ss.map PhasedPauli.matrix) :=
  Automation.forwardRows_sound (optionRows_eq_of_codes (of_decide_eq_true h))

def ghzWidths : List Nat := [5, 10, 15, 20, 25, 30]
def repeatedTCounts : List Nat := [50, 100, 150, 200, 250, 300, 350]
def parallelTCounts : List Nat := [7, 8, 9, 10, 11, 12]
def graphVertexCounts : List Nat := [5, 6, 7, 8, 9, 10]
def graphRegisterWidths : List Nat := [5, 10, 15, 20, 25, 30]

def ghzCircuit (n : Nat) : Circuit n := SQIR.Examples.GHZ.circuit n n (Nat.le_refl n)

def ghzInput (n : Nat) : List (PhasedPauli n) :=
  List.ofFn fun q => PhasedPauli.atom q .z

def ghzOutput (n : Nat) : List (PhasedPauli n) :=
  List.ofFn fun q => ⟨0, Symbolic.Examples.ghzGenerator q⟩

def ghzCheck (n : Nat) : Bool := rowsCheck (ghzCircuit n) (ghzInput n) (ghzOutput n)

/-- Every accepted source-sized GHZ benchmark is a conjunction-level circuit theorem. -/
theorem ghzCheck_sound (n : Nat) (h : ghzCheck n = true) :
    TripleAll (ghzCircuit n) ((ghzInput n).map PhasedPauli.matrix)
      ((ghzOutput n).map PhasedPauli.matrix) := rowsCheck_sound h

/-- Closed even-power expectations cover every repeated-T count in the source corpus. -/
def repeatedTExpected (k : Nat) : Assertion 1 :=
  match k % 8 with
  | 0 => Assertion.atom 0 .x
  | 2 => Assertion.atom 0 .y
  | 4 => Assertion.scale (-1) (Assertion.atom 0 .x)
  | _ => Assertion.scale (-1) (Assertion.atom 0 .y)

def repeatedTCheck (k : Nat) : Bool :=
  assertionCheck (Symbolic.Examples.tPower k) (Assertion.atom 0 .x) (repeatedTExpected k)

def parallelTCircuit (k : Nat) : Circuit 12 :=
  ((List.finRange 12).filter (fun q => decide (q.val < k))).map Gate.T

def parallelTInput : Assertion 12 := Assertion.singleWord (fun _ => .x)

/-- The source result contains all 2^k X/Y choices, each with coefficient (1/√2)^k.
The first affected coordinate is the most significant enumeration bit. -/
def parallelTExpected (k : Nat) : Assertion 12 :=
  List.ofFn fun i : Fin (2 ^ k) => (Coeff.invSqrt2 ^ k,
    fun q : Fin 12 => if q.val < k ∧ i.val.testBit (k - 1 - q.val) then .y else .x)

def parallelTCheck (k : Nat) : Bool :=
  assertionCheck (parallelTCircuit k) parallelTInput (parallelTExpected k)

/-- Every GHZ prefix consists entirely of supported H/CNOT gates. -/
theorem ghzCircuit_supported (n : Nat) : ∀ g ∈ ghzCircuit n, Symbolic.supported g = true := by
  have prefix_support (k : Nat) (hk : k ≤ n) :
      ∀ g ∈ SQIR.Examples.GHZ.circuit n k hk, Symbolic.supported g = true := by
    induction k using Nat.twoStepInduction with
    | zero => simp [SQIR.Examples.GHZ.circuit]
    | one => simp [SQIR.Examples.GHZ.circuit, Symbolic.supported]
    | more k _ ih =>
      intro g hg
      rcases List.mem_append.mp hg with h | h
      · exact ih (by omega) g h
      · simp only [List.mem_singleton] at h
        subst g
        rfl
  exact prefix_support n (Nat.le_refl n)

/-- Every repeated-T and parallel-T gate lies in the exact supported domain. -/
theorem repeatedTCircuit_supported (k : Nat) :
    ∀ g ∈ Symbolic.Examples.tPower k, Symbolic.supported g = true := by
  intro g hg
  have he : g = Gate.T (0 : Fin 1) := (List.mem_replicate.mp hg).2
  subst g
  decide +kernel

theorem parallelTCircuit_supported (k : Nat) :
    ∀ g ∈ parallelTCircuit k, Symbolic.supported g = true := by
  intro g hg
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp hg
  simp [Symbolic.supported]

/-- A conjunction gets actual computed additive outputs, with the full circuit judgment. -/
theorem assertions_forward_exists {n : Nat} (c : Circuit n) (as : List (Assertion n))
    (hc : ∀ g ∈ c, Symbolic.supported g = true) :
    ∃ bs, List.Forall₂ (fun a b => Symbolic.forward c a = some b) as bs ∧
      TripleAll c (as.map Assertion.denote) (bs.map Assertion.denote) := by
  induction as with
  | nil => exact ⟨[], .nil, TripleAll.nil c⟩
  | cons a as ih =>
    obtain ⟨b, hb⟩ := Symbolic.forward_exists c a hc
    obtain ⟨bs, hs, ht⟩ := ih
    exact ⟨b :: bs, .cons hb hs, TripleAll.cons (Symbolic.forward_triple hb) ht⟩

/-- Closed placeholder theorem for every source GHZ width, including the actual run relation. -/
theorem ghz_computed_exists (n : Nat) :
    ∃ bs, List.Forall₂ (fun a b => Symbolic.forward (ghzCircuit n) a = some b)
      ((ghzInput n).map PhasedPauli.toAssertion) bs ∧
      TripleAll (ghzCircuit n) ((ghzInput n).map PhasedPauli.matrix)
        (bs.map Assertion.denote) := by
  simpa only [List.map_map, Function.comp_def, PhasedPauli.denote_toAssertion] using
    assertions_forward_exists (ghzCircuit n) ((ghzInput n).map PhasedPauli.toAssertion)
      (ghzCircuit_supported n)

/-- Repeated-T source placeholders are actual successful outputs with universal semantics. -/
theorem repeatedT_computed_exists (k : Nat) :
    ∃ b, Symbolic.forward (Symbolic.Examples.tPower k) (Assertion.atom 0 .x) = some b ∧
      Intertwines (Symbolic.Examples.tPower k) (Assertion.atom 0 .x).denote b.denote := by
  obtain ⟨b, hb⟩ := Symbolic.forward_exists _ _ (repeatedTCircuit_supported k)
  exact ⟨b, hb, Symbolic.forward_sound hb⟩

/-- Parallel-T placeholders are certified without normalizing exponentially large proof terms. -/
theorem parallelT_computed_exists (k : Nat) :
    ∃ b, Symbolic.forward (parallelTCircuit k) parallelTInput = some b ∧
      Intertwines (parallelTCircuit k) parallelTInput.denote b.denote := by
  obtain ⟨b, hb⟩ := Symbolic.forward_exists _ _ (parallelTCircuit_supported k)
  exact ⟨b, hb, Symbolic.forward_sound hb⟩

/-- All unordered edges among the first k coordinates, in source ascending vertex order. -/
def completeEdges (n k : Nat) : List (Edge n) :=
  (List.finRange n).flatMap fun a => (List.finRange n).filterMap fun b =>
    if h : a.val < b.val ∧ b.val < k then
      some ⟨(a, b), fun e => (Nat.ne_of_lt h.1) (congrArg Fin.val e)⟩
    else none

def graphCheck (n k : Nat) : Bool :=
  let edges := completeEdges n k
  rowsCheck (graphCircuit edges) (graphInitialRows n) (graphRows edges)

theorem graphCheck_sound (n k : Nat) (h : graphCheck n k = true) :
    TripleAll (graphCircuit (completeEdges n k))
      ((graphInitialRows n).map PhasedPauli.matrix)
      ((graphRows (completeEdges n k)).map PhasedPauli.matrix) := rowsCheck_sound h

end HeisenbergLogic.Applications.Benchmarks
