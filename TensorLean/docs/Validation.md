# TensorLean validation

Run commands from the repository root with the pinned toolchain and dependencies.

```sh
lake build TensorLean
lake build +Tests.TensorLean
```

The first command checks public implementations. The second checks tensor/expression/graph/APROP
regressions and independent public consumers indexed in
[Coverage](../../Tests/TensorLean/docs/Coverage.md). Those examples discriminate support from
the full carrier, raw multiplicity from no-duplicates sums, empty scopes from empty domains,
and structural transformations from changes to tensor values.

Universal semantic preservation is established by the Lean theorems described in
[Contracts](Contracts.md). Finite regression examples exercise consumers and edge cases;
they do not replace those theorems. These layers introduce no external executable checker.

Changes to library roots or regression facades require the existing generated audit wiring.
For final whole-project builds, axiom/coverage checks and Python regressions follow
[Whole-project validation](../../docs/Validation.md). Dated acceptance evidence belongs in
the repository's history directory.

## Finite gluing performance

After building the public import, run:

```sh
lake env lean --run scripts/tensorlean/BenchmarkGluing.lean
```

The script constructs chains of vertex identifications, enumerates their native quotients
with recursive or cached finite-relation decisions, asserts one resulting class and prints
CSV timing in milliseconds. The cached path also exercises larger chains. This measures
quotient enumeration, separately from elaboration and kernel checking; it does not benchmark
the graph comparison and matching workloads below. Timings depend on the host and concurrent work.

## Checked comparison and matching workloads

```sh
lake env lean --run scripts/tensorlean/BenchmarkComparison.lean
```

The public-import script generates renamed directed chains, parallel and scalar edges,
isolated vertices, ordered-port and label negatives, changed multiplicities, an actual
quotient-based closed loop and internal subgraph matches. Each row asserts the expected
acceptance and exhaustion result before printing CSV. Distinct-occurrence collection also
checks the selected host edge identities.

Supplied-map checks are timed separately from search. Search reports attempted edge pairings,
completed-candidate checks and exhaustion. The supplied-map and bounded occurrence APIs do
not return these counters, so those CSV counter fields are zero. A zero-millisecond timing
means the operation is below timer resolution. A known isomorphic budget-exhausted case and
an ambiguous bounded negative demonstrate why rejection is conservative.

These are execution measurements with existing imports, separate from elaboration, kernel
checking, cold builds, peak memory and any completeness claim. The
[comparison contract](contracts/Comparison.md) explains the meaning of each accepted result.

## Checked reconstruction workloads

```sh
lake env lean --run scripts/tensorlean/BenchmarkReconstruction.lean
```

The public-import script exercises actual term-to-graph construction and graph-to-term
extraction on serial, parallel, mixed-arity and wire-permutation cases. It times graph
construction, raw candidate generation and checked reconstruction separately; checked
reconstruction includes candidate generation and the full final isomorphism check. Expected
successes and conservative failures are asserted before CSV output, including a raw candidate
that loses a closed component and must be rejected by the checker.

These are execution measurements with existing imports, distinct from elaboration and kernel
checking. The [APROP contract](contracts/AProp.md) states the supported reconstruction fragment
and the universal correctness guarantee for accepted results.

## Context matching and checked rewriting workloads

```sh
lake env lean --run scripts/tensorlean/BenchmarkRewriting.lean
```

The public-import script separately measures incidence matching, supplied-occurrence context
cutting and complete checking, high-level occurrence selection and replacement graph
construction. Typed examples also measure context/result reconstruction and the full helper.
Each row checks independent acceptance, graph cardinality or selected-edge expectations before
printing CSV. The fixtures include the source crossing pattern, indexed serial families,
distinct occurrences, bypass wires, a valid nonconvex cut, dangling rejection, shared
boundaries and retained isolated/closed components.

Automatic reconstruction can fail on compact contexts. A supplied context/result pair is
also exercised through the same complete checker, preserving the closed component. Runtime
measurements use existing imports and are separate from elaboration, kernel checking, cold
builds and peak memory. [Rewriting contracts](contracts/Rewriting.md) state the independent
certificates and the proved local rule needed for semantic replacement.
