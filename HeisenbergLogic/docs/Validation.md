# Heisenberg logic validation

Use the pinned toolchain and dependency cache described in
[whole-project validation](../../docs/Validation.md). Run commands from the repository root.

```sh
lake build HeisenbergLogic
lake build +Tests.HeisenbergLogic
```

The first command checks the public Pauli, logic, symbolic, generator-normalization, measurement and example
modules. The second checks the [regression responsibilities](../../Tests/HeisenbergLogic/docs/Coverage.md), including
phase-sensitive rules and the boundary between semantic triples and matrix intertwining.
The Lean checks cover exact matrix semantics and executable symbolic output through soundness
theorems and kernel reduction.

## Independent symbolic output checks

From the repository root, export actual computed assertions and run the standard-library checker:

```sh
lake env lean --run scripts/heisenberg/ExportFixtures.lean /tmp/heisenberg-fixtures.json
python -B -m scripts.heisenberg.check_fixtures /tmp/heisenberg-fixtures.json --self-test
```

The exporter consumes the actual SQIR circuits and symbolic `forward` results. Coefficients
are exported as four exact numerator/denominator pairs in the basis `(a+b√2)+i(c+d√2)`;
words name every register coordinate. The checker independently constructs matrices up to four
qubits and compares all entries of `U A` and `B U`, with tolerance `1e-9`. Coordinate zero is
the least significant computational-basis bit. Spectators and assertion phases are retained;
there is no pruning or phase quotient. The self-test must reject an incorrect T-output Y
sign, a wrong assertion scalar/phase, and a wrong or spectator wire.

This is finite numerical evidence. Larger GHZ examples use exact symbolic computation and
Lean soundness proofs instead of dense numerical expansion. Current fixture counts and errors
come from the checker output. The workflow owns which commands execute in CI.

## Independent generator normalization checks

Export actual normalization results and run the independent exact reference:

```sh
lake env lean --run scripts/heisenberg/ExportNormalizationFixtures.lean /tmp/heisenberg-normalization.json
python -B -m scripts.heisenberg.check_normalization /tmp/heisenberg-normalization.json --self-test
```

The exporter writes input rows, computed underlying tableaus, stable pivot wire/row IDs,
output indices and reordered rows. The checker independently replays the source pivot/update/
sorting specification and checks complete row counts and metadata. For registers up to four
qubits it forms all rows of each `(R - I) ψ = 0` constraint and compares exact reduced row spaces
over Gaussian rationals. This compares complete common-vector constraint spaces without
sampling, numerical tolerance or phase quotient. Coordinate zero is computational-basis bit zero.

The self-test must reject lost phases, deleted contradictory identity rows, unsafe pivot self
multiplication and wrong pivot metadata. It separately exercises dense-space detection of a
lost-sign error. Exact external checks remain finite executable evidence; the universal Lean
equivalence theorem supplies the general semantic guarantee. Larger GHZ clients are checked
symbolically in Lean, without dense matrix expansion. Counts come from current checker output.

## Independent measurement checks

Export actual measured-program paths, stores and row updates, then run the exact reference:

```sh
lake env lean --run scripts/heisenberg/ExportMeasurementFixtures.lean /tmp/heisenberg-measurement.json
python -B -m scripts.heisenberg.check_measurement /tmp/heisenberg-measurement.json --self-test
```

The computable paths record the actual selected circuits, projectors and store writes. Their
universal Lean denotation bridge connects them to the noncomputable complex-vector execution.
The checker independently replays the fixture programs and interprets their full path matrices
over Gaussian rationals Q(i), on one to three wires. Its exact fixture gate domain is X, Z,
CNOT and phase gates with half-integer coefficients of π; H and T are outside this checker's
matrix domain. It checks complete ordered branch metadata over the fixtures' observed classical
registers and retains zero branches. Exact row-space inclusion checks all input vectors against
the computed projected generator constraints, rather than comparing a few sample states. Coordinate
zero is computational-basis bit zero; outcome true selects P₀ and false selects P₁. There is no
sampling, tolerance, phase quotient or conditional normalization. Current fixture counts and
fault-detection results come from the checker output.

This is finite path/row evidence, not runtime evaluation of Lean's noncomputable complex
amplitudes. The [measurement contract](contracts/Measurement.md) states the general guarantees
and source adaptations.

## Source-scale workloads

Run the actual-output benchmark checks from the repository root:

```sh
lake env lean --run scripts/heisenberg/RunBenchmarks.lean
```

The runner exercises the pinned source sizes for GHZ, repeated and parallel T, and complete
graphs. It checks exact output data and forces word labels; its printed timings describe the
current run. Closed theorem coverage and runtime-scale evidence are distinguished in the
[application contract](contracts/Applications.md). They do not assert general running-time bounds.

## Whole-project acceptance

For final acceptance, follow the
[whole-project checks and cold-build guidance](../../docs/Validation.md#final-whole-project-checks).

The full default build includes this component, its regression aggregate and the transitive
axiom audit. The coverage guard independently verifies that all registered source modules are
loaded and selected by that audit. The workflow and the root validation guide own project-wide
procedures. The independent Heisenberg checkers use the Python standard library.

The [contracts](Contracts.md) state what the theorems establish. A successful Lean build does
not establish cross-language equivalence to the pinned Coq source.

## Isolated Clifford proof resource measurements

After building `HeisenbergLogic.Automation.CliffordLocal` and graph benchmark imports, run:

```sh
python -B -m scripts.heisenberg.benchmark_clifford --width 30 --output /tmp/clifford-resources.json
```

The Linux driver runs separate single-worker Lean processes with identical imports for the
original factor executor, sparse factor executor and local updater. Each proves the exact
phase/word image of one active and one spectator generator of the same five-vertex graph,
using ordinary kernel reduction and an axiom audit. All probes share the former closed graph
certificate limits (`maxHeartbeats = 4000000`, `maxRecDepth = 100000`); the production generic
proofs require neither override. Wall time includes process startup and imports; maximum child
RSS is measured in KiB,
not summed across concurrent processes. Dependency artifacts are reused. These finite
measurements neither establish asymptotic complexity nor predict whole-project speedups.
