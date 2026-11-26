# Heisenberg logic validation

Use the pinned toolchain and dependency cache described in
[whole-project validation](../../docs/Validation.md). Run commands from the repository root.

```sh
lake build HeisenbergLogic
lake build +Tests.HeisenbergLogic
```

The first command checks the public Pauli, logic, symbolic, generator-normalization and example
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

## Whole-project acceptance

For final acceptance run:

```sh
lake build
python -B -m scripts.check_audit_coverage
python -B -m unittest discover -s Tests/Project -p 'test_*.py'
```

The full default build includes this component, its regression aggregate and the transitive
axiom audit. The coverage guard independently verifies that all registered source modules are
loaded and selected by that audit. The workflow and the root validation guide own project-wide
procedures. Both independent Heisenberg checkers use the Python standard library.

The [contracts](Contracts.md) state what the theorems establish. A successful Lean build does
not establish cross-language equivalence to the pinned Coq source.
