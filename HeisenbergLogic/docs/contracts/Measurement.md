# Measurement and classical branches

This layer reasons about finite programs that measure computational-basis wires, store results
and choose later SQIR circuits from classical conditions. It reuses the existing exact circuit
matrices and measurement projectors, with project-local representations for its clients.

## Stores, outcomes and execution

`Store` exposes lookup as `Nat → Option Bool`. An absent register differs from a register
containing false: both equality literals are false when lookup returns `none`. Conditions have
finite support, and writing outside that support preserves evaluation. Unlike the source's
finite map, this lookup representation imposes no finiteness invariant on arbitrary stores.

Source outcome `true` means the positive Z result, corresponding to SQIR's computational bit
false and projector P₀. Source outcome `false` means the negative Z result, corresponding to
bit true and P₁. All interfaces retain this distinction explicitly.

`CQState` pairs a store with an unnormalized full-register complex vector. `Program` supports
actual SQIR circuits, measurement, a condition selecting between two SQIR circuits, and
sequential composition. Measurement writes the destination register and retains both branches
in positive-then-negative order, including zero vectors. Execution neither samples, drops
impossible branches nor normalizes them.

Complex-vector execution is noncomputable in Lean's exact complex representation. The
computable path interface records actual unitary/projector operations and resulting stores.
A universal denotation theorem connects these paths to the same branch execution. Paths serve
inspection and export; they do not replace complex semantics with an unchecked evaluator.

## Projectors and generator updates

The signed local Z row satisfies its corresponding projected vector for every input vector.
A phased Pauli row whose measured label is I or Z commutes with the projector; projection
therefore preserves that row's +1-eigenvector assertion, including all scalar phases.

`update` prepares only the measured column using the existing pivot priority and left row
products. It discards the selected pivot only in the X/Y case, retains every other prepared
row and prepends the signed Z outcome. The prepared rows are stored in a vector before use.
The universal soundness theorem states that any input satisfying all original rows projects
to a vector satisfying all updated rows. It assumes neither pairwise commutation nor a nonzero
satisfying input. It does not characterize the exact image space or establish consistency.

The source rotates the measured wire to the front and performs a full normalization sweep.
This implementation uses one measured-column clearing step, so later normalization and output
order need not agree row for row. It also adds the outcome row for an empty input family,
where the active source `apply_MEAS'` returns an empty list. This is a sound strengthening:
the projected vector always satisfies the corresponding signed Z assertion.

## Branch assertions and Hoare rules

A branch assertion combines one classical condition with simultaneous quantum assertions.
A zero vector satisfies any single branch assertion. A list of branch assertions denotes
disjunction and still requires a witness; an empty list has none, even for a zero vector.
State-list satisfaction requires every retained branch to satisfy that disjunction.

`MTriple` constrains every output branch of every satisfying input branch. Its rules include
sequential composition, consequence, disjunction, unitary lifting, conditionals and measurement;
the list-execution theorem lifts this guarantee to whole classical-quantum states. The
measurement rule requires the written register to lie outside the old classical condition's
support. Overwriting a mentioned register can invalidate that condition, so the premise is
essential. Impossible outcomes are handled through their zero projected vectors.

These are sound forward rules. Reverse completeness, probabilities and normalized postselection
are outside this layer. [Automation](Automation.md) adds certified complete-program verification;
[stabilizer spaces](StabilizerSpaces.md) supplies the separate product-state characterization.

## Clients and independent evidence

[Examples](../../Measurement/Examples.lean) and the
[regressions](../../../Tests/HeisenbergLogic/Measurement.lean) exercise measured circuits,
classical feedback, repeated measurements, absent and overwritten registers, zero branches,
wire placement and phase-sensitive row updates.

The [exporter](../../../scripts/heisenberg/ExportMeasurementFixtures.lean) consumes actual
computed paths, stores and generator updates. The independent checker interprets small path
operators exactly and checks branch metadata and projected generator constraints. These are
finite external checks; the universal Lean theorems own general semantic soundness. See
[validation](../Validation.md#independent-measurement-checks) for commands and the exact scope.
