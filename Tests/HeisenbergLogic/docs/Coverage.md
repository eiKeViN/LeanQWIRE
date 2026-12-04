# Heisenberg logic regression coverage

[Basic](../Basic.lean) exercises the public [operator and logic contracts](../../../HeisenbergLogic/docs/Contracts.md):
phase-sensitive Pauli algebra and gate rules, register placement, vacuum strings, and the
semantic-triple boundary that prevents unrestricted algebraic Hoare rules.

[Symbolic](../Symbolic.lean) exercises exact coefficient and signed-product computation,
term collection and cancellation, repeated S/T transport, nonadjacent CNOT and spectator
placement, unsupported-phase rejection and the sound expected-output checker. The
[symbolic contract](../../../HeisenbergLogic/docs/contracts/Symbolic.md) states the executable
domain and semantic guarantees. Computed algorithm examples also live in the production
symbolic example module.

[Stabilizer](../Stabilizer.lean) exercises four-phase rows and checked decoding, distinct-row
operations and self-replacement rejection, source pivot priority/clearing/order, retained signed
identity rows, scalar-contradiction soundness and its incompleteness, first-wire certificates,
rectangular/empty tableaus, and actual symbolic-output normalization clients. The
[generator contract](../../../HeisenbergLogic/docs/contracts/Stabilizer.md) separates universal
semantic preservation from accepted structural certificates and physical code assumptions.

[Measurement](../Measurement.lean) exercises partial-store lookup and writes, outcome signs,
retained zero branches, repeated measurement and classical feedback, selected-wire generator
updates and the measured-program rules. The [measurement contract](../../../HeisenbergLogic/docs/contracts/Measurement.md)
distinguishes one-way projected-constraint soundness from image-space completeness.

[Predicate](../Predicate.lean), [WellFormed](../WellFormed.lean) and [Structure](../Structure.lean)
exercise the full predicate forms, tensor/wire transport, restricted reverse semantics and its
essential hypotheses, universal normalization-checker success, cyclic starts and annotated
output correspondence. See [predicate contracts](../../../HeisenbergLogic/docs/contracts/Predicates.md)
and [structural contracts](../../../HeisenbergLogic/docs/contracts/Stabilizer.md).

[Binary](../Binary.lean), [Dimension](../Dimension.lean) and [Separability](../Separability.lean)
exercise the binary/phase bridge, actual space dimensions, independent/commuting/real-phase
premises, closed product-state characterization and nonseparable underconstrained inputs.
The [stabilizer-space contract](../../../HeisenbergLogic/docs/contracts/StabilizerSpaces.md) owns these guarantees.

[Field](../Field.lean), [Equality](../Equality.lean), [Clifford](../Clifford.lean) and
[Automation](../Automation.lean) exercise exact inverse/division, order-independent checks,
direct phase-aware gate transport, three-state register lookup and certified full-program rules.
[Clifford](../Clifford.lean) also compares the local executor with the independent additive
reference over 704 phase-sensitive supported gate/row cases. Separate regressions cover
unsupported gates, empty rows, nonadjacent CNOT endpoints and spectator labels. Universal exact
equalities connect the local,
sparse and original factor executors.
[GraphPropagation](../GraphPropagation.lean) exercises arbitrary-width propagation, processed
prefixes, empty/reversed/repeated edges, disjoint edges and a 40-wire spectator.
[Checkpoints](../Checkpoints.lean) exercises literal branch-list checkpoint composition,
classical conditions and retained zero-branch multiplicity.
[Applications](../Applications.lean), [SourceToffoli](../SourceToffoli.lean),
[SteaneQEC](../SteaneQEC.lean), [Separation](../Separation.lean)
and [Benchmarks](../Benchmarks.lean)
instantiate the source clients and scale checks. The [automation](../../../HeisenbergLogic/docs/contracts/Automation.md)
and [application](../../../HeisenbergLogic/docs/contracts/Applications.md) contracts state evidence boundaries.

The [test aggregate](../../HeisenbergLogic.lean) is imported by the project axiom audit.
Use [validation](../../../HeisenbergLogic/docs/Validation.md) for focused and final checks.
