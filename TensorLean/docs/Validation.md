# TensorLean validation

Run commands from the repository root with the pinned toolchain and dependencies.

```sh
lake build TensorLean
lake build +TensorLean.Tactic +Tests.TensorLean
```

The first command checks the semantic core, generated theories and generic adapter exports.
The second checks the separate automation import and the public consumers indexed in
[Coverage](../../Tests/TensorLean/docs/Coverage.md). Those examples discriminate support from
the full carrier, raw multiplicity from no-duplicates sums, empty scopes from empty domains,
structural transformations from changes to tensor values, scalar-theory consequences from
graph isomorphism, and client relations from exact tensor equality.

Universal semantic preservation is established by the Lean theorems described in
[Contracts](Contracts.md). Finite regression examples exercise consumers and edge cases;
they do not replace those theorems. Native tactic computation proposes finite data; accepted
proofs use the kernel-checked interfaces described in [automation](contracts/Automation.md).

Changes to library roots or regression facades require the existing generated audit wiring.
For final whole-project builds, axiom/coverage checks and Python regressions follow
[Whole-project validation](../../docs/Validation.md). Dated acceptance evidence belongs in
the repository's history directory.

## Theory and automation consumers

The [coverage index](../../Tests/TensorLean/docs/Coverage.md) identifies the relevant focused
module for scalar theories, abstract models, structural tactics, rule rewriting, expression
constraints and generic clients. Build a selected module with `lake build +<Module>` when
developing that behavior; the aggregate commands above remain the component check.

Theory regressions exercise abstract consequences before choosing concrete entries, then
instantiate them in exact and quotient-valued models. Independent consumers distinguish a
valid scalar-theory equation from graph isomorphism. Automation consumers include deliberate
failure cases, real/complex labels and explicit forged-map payloads; failure to find a graph
certificate is not evidence of inequivalence.

Graph-based tactic proofs use the duplicate-free premise of the graph/direct interpretation bridge.
Expression constraint cleanup additionally requires support for the surrounding valuation.
The generic-client suite exercises the client's actual chosen relation, including rules
that do not imply exact tensor equality. These premises are part of the corresponding
universal theorems, rather than numeric tolerances or unverified assumptions of the test runner.

## Source examples and concrete VyZX

Build the separate example aggregate or the selected public client:

```sh
lake build +TensorLean.Examples +Tests.TensorLean.Examples
lake build +TensorLean.Adapter.VyZX +TensorLean.Tactic.VyZX
lake build +Tests.TensorLean.Examples.VyZXBridge +Tests.TensorLean.Examples.Acceptance
lake build +Tests.TensorLean.CoreImport
```

The algebraic example modules construct the source presentations and prove their derived
consequences. The concrete Clifford+T model discharges its one Hadamard rule; the native
VyZX bundle discharges every primitive certificate. Compiling these consumers checks actual
theorems and tactic-generated proofs, not a matrix simulator or numeric tolerance test.
`CoreImport` checks that importing the core and generic automation introduces no concrete
VyZX or ViCAR dependency.

For source fidelity, inspect the ten example-file rows and the sixteen concrete goal rows
in [Source map](SourceMap.md). Boundary consumers deliberately distinguish fixed-arity
Clifford+T extension from all-arity VyZX labels, input-first tensors from output-first
matrices, big-endian from little-endian indices, and exact equality from specified raw
factors. Both concrete teleportation theorems retain all natural outcome labels.

The abstract ZX presentation has a proved collapse on support with two distinct values.
Its abstract teleportation equation must be interpreted using the
[example contract](contracts/Examples.md#abstract-zx-boundary); build success does not turn
that collapsed presentation into concrete quantum correctness. The concrete native proofs
are independently checked against complex amplitude semantics.

On memory-constrained hosts, finish focused source-example builds before running the
serial heavy-certificate prerequisites from [whole-project validation](../../docs/Validation.md).
If an overlapping build is terminated by the operating system, retain the failed outcome
and rerun the affected prerequisite in isolation; do not record the terminated run as a pass.
Record expensive example timing, cache state and memory evidence, as actually measured, in
the [T9/T10 record](../../docs/history/2026-12-04-TensorLean-T9-T10.md).

## Automation phase measurements

After building the public automation import, run:

```sh
lake env lean scripts/tensorlean/BenchmarkAutomation.lean
```

This module executes its measurement commands during elaboration; it is not a `--run`
entry point. Parallel opaque-box families exercise structural units and local rule removal;
changed-label and retained-loop negatives exercise rejection. Expected acceptance or rejection
is checked before a workload is counted as successful.

| CSV phase | Measured work |
| --- | --- |
| `native_search` | Candidate generation, including graph construction and the native path's own checks. |
| `certificate_kernel` | Actual `Kernel.Environment.addDeclCore` admission of a closed ordinary decision proof for the supplied-map check; constructing that proof is outside this timer. |
| `tactic_elaboration` | Whole tactic proof elaboration, including repeated native search, proof generation and synchronous auxiliary-certificate checking. |
| `outer_kernel` | Additional admission of the resulting closed theorem, using auxiliary declarations already checked during elaboration. This is not the tactic's total kernel cost. |

Kernel admissions use a temporary environment and do not install benchmark declarations in
the project. No phase is inferred by subtracting other rows; the timings are not additive.
Negative rows establish rejection of a supplied structural check, without a successful
semantic-proof row or a claim of inequivalence.

The benchmark uses existing imports and caches. Its results do not measure a cold build,
peak memory, complete equation solving or semantic equality by matrix-entry enumeration.
Retain the actual rows, host conditions and validated expectations in dated acceptance evidence.
The [automation contract](contracts/Automation.md) owns the proof-generation trust boundary;
the source search's occurrence ordering and bounds remain conservative operational choices.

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
