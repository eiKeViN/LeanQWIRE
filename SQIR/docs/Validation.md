# SQIR validation

This guide separates Lean regression builds from independent numerical fixture execution.
Complete the prerequisites in [whole-project validation](../../docs/Validation.md) first.
Run every command below from the repository root. The Python checks require Python 3 and only
its standard library; their exporters require the configured Lean environment and dependencies.

## Lean checks

```sh
lake build SQIR +Tests.SQIR
```

This elaborates the SQIR implementation and regression modules. Final acceptance and the exact
current CI scope belong to [whole-project validation](../../docs/Validation.md), including the
transitive axiom audit. This component build does not invoke the Python fixture checks below.
Select regressions through the [coverage index](../../Tests/SQIR/docs/Coverage.md).

Implementation and test modules use matching families. For a focused decomposition change:

```sh
lake build SQIR.GateDecompositions.Basic Tests.SQIR.GateDecompositions.Basic
```

Complete-family facades are import entries; focused checks do not replace the final whole-project build.
Shor has separate [validation procedures](../Shor/docs/Validation.md).

## Export and execute fixtures

All three exporters write JSON during Lean elaboration through `run_cmd`. Invoke them as
shown, without `--run`, then pass the resulting JSON to the matching Python checker.
They reflect actual native U3/CNOT instruction lists or nested measured programs, including
angles represented exactly as rational `a*pi+b` before floating evaluation by the Python simulator.

For native decomposition changes:

```sh
lake env lean scripts/sqir/ExportDecompositionFixtures.lean
python -B -m scripts.sqir.check_decompositions /tmp/leanqwire-decomposition-fixtures.json
```

For algorithm/QEC example changes:

```sh
lake env lean scripts/sqir/ExportExampleFixtures.lean
python -B -m scripts.sqir.check_examples /tmp/leanqwire-example-fixtures.json
lake env lean scripts/sqir/ExportRemainingFixtures.lean
python -B -m scripts.sqir.check_remaining_examples /tmp/leanqwire-remaining-fixtures.json
```

| Exporter | Output environment variable | Default JSON path |
| --- | --- | --- |
| `ExportDecompositionFixtures.lean` | `LEANQWIRE_DECOMP_OUTPUT` | `/tmp/leanqwire-decomposition-fixtures.json` |
| `ExportExampleFixtures.lean` | `LEANQWIRE_EXAMPLE_OUTPUT` | `/tmp/leanqwire-example-fixtures.json` |
| `ExportRemainingFixtures.lean` | `LEANQWIRE_REMAINING_OUTPUT` | `/tmp/leanqwire-remaining-fixtures.json` |

If an override is set, pass that same output path to the corresponding checker.
The checkers assert required fixture families and print the corpus size, comparisons and
maximum observed error. Current corpus counts come from those outputs.

## Metrics and evidence limits

The independent simulator uses computational bit `q = (index >> q) & 1`: coordinate zero is
the least significant bit. Fourier integer labels are explicitly big-endian in the remaining
example checker. Comparisons retain global and relative phases and the exported operand order;
they execute the whole supplied register, including spectators and ancillas.

| Checker | Metric and tolerance | Additional checks |
| --- | --- | --- |
| `scripts.sqir.check_decompositions` | Maximum entrywise absolute amplitude error `< 1e-12`, over every basis input plus a normalized dense coherent input per fixture | Exact instruction counts, operand bounds/distinctness and required decomposition-family coverage. |
| `scripts.sqir.check_examples` | Maximum entrywise absolute amplitude error `< 1e-12` | Actual GHZ/Deutsch/BV words, three-qubit error/syndrome cases and double-flip failure; complete phase-/bit-flip workflow operators compared on every five-wire basis input plus a dense coherent input. |
| `scripts.sqir.check_remaining_examples` | Maximum entrywise absolute error `< 1e-11` on the selected vector, marginal-probability or flattened density entries | Exact Fourier/layout specifications, oracle/success laws, local-error recovery and teleportation branch/density sums. Wiesner's selected-outcome probability has a separate absolute error bound `< 1e-12`. |

Native state-vector execution is dense and does not prune amplitudes. The remaining checker's
teleportation branch interpreter retains unnormalized true/false paths and their multiplicities,
but omits a projected branch when its squared norm is at most `1e-24`. It claims no cumulative
pruning-error bound for arbitrary programs. Its finite fixtures check four teleportation branches
and their density sum with imaginary coherence; they do not replace the exact Lean branch theorem.
Logical recovery contracts involving ancilla partial trace remain defined by the
[example contracts](../Examples/docs/Contracts.md); vector and selected density fixtures supply
finite independent evidence appropriate to their actual comparisons.

Successful checks establish agreement for the emitted finite corpus under these metrics and
floating interpretation. They do not establish all-real executable extraction, cross-language
Coq/Lean equivalence, external platform conformance or theorem parity. Oracle promises,
initialization, error models and exact semantic domains remain in the
[contracts](Contracts.md) and [example contracts](../Examples/docs/Contracts.md).
Revision-bound observations are recorded in [historical validation results](../../docs/history/ValidationStages.md).
