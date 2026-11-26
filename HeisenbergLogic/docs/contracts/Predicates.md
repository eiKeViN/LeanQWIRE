# Predicates and well-formed observables

This layer adds source predicate forms and the conditions under which eigenvector Hoare
semantics determines the corresponding Heisenberg operator equation.

## Predicate forms and wire partitions

`Predicate` supports arbitrary complex operator atoms, simultaneous operator constraints
(`cap`), disjunction (`cup`), partitioned local constraints (`sep`) and false (`bottom`).
Atomic and intersection predicates admit the zero vector. Bottom is false even on zero.
Semantic implication and equivalence quantify over every full-register vector. Predicate
Hoare validity reuses the actual SQIR circuit matrix, with explicit atom/`Triple` and
intersection/`TripleAll` bridges.

`WirePartition` identifies the complete finite wire type with a dependent family of block
coordinates. `SepSpec` assigns local operator constraints to those blocks. Global operators
use actual Kronecker insertion and basis transport, preserving spectator coordinates.
The separated predicate is equivalent to these padded global constraints. A product-state
characterization additionally requires sufficiently constraining local spaces; the separated
constructor alone does not assert that every satisfying vector is a simple tensor.

The interfaces provide consequence, sequential composition, intersection and disjunction
rules, partition insertion, operator tensor composition and wire-reindexing bridges. These
project representations retain their owning component rather than becoming upstream staging
merely because their interpretation is mathematical.

## Well-formedness and reverse semantics

`WellFormed A` states that A is Hermitian, A² = I and trace A = 0. It implies unitarity.
This semantic contract replaces the source's restricted-addition syntax; no equivalence with
an inductive syntactic parser is claimed.
Constructors cover nonidentity Pauli strings and signed atoms, normalized sums of
anticommuting well-formed observables, and actual unitary circuit conjugation. Pauli traces
are proved universally, including the identity trace and zero-width register.

For well-formed A and B, `Triple c A B` is equivalent to `Intertwines c A B`.
A stronger supporting theorem needs equal traces rather than requiring each trace to vanish.
The reverse proof uses the trace of a conjugate-transpose square to recover operator equality.
It does not assume the operator equation as a premise.

These premises are essential. Arbitrary operators can have empty nonzero fixed spaces, and
one fixed space can properly contain another. Existing unrestricted forward rules and their
counterexamples remain valid. Reverse recovery is restricted to the stated observable class.

## Evidence

[Predicate regressions](../../../Tests/HeisenbergLogic/Predicate.lean) exercise structural
interfaces, wire partitions and semantic bridges. [Well-formedness regressions](../../../Tests/HeisenbergLogic/WellFormed.lean)
exercise constructors, reverse recovery and failures when its premises are removed.
Use the component [validation guide](../Validation.md) for focused and whole-project checks.
