# QWIRE validation

This guide covers component builds and independent QASM fixture execution. Complete
[whole-project setup](../../docs/Validation.md) first and run all commands from the repository
root. Use the [regression index](../../Tests/QWIRE/docs/Coverage.md) to select behavior-specific
checks and [architecture](Architecture.md#regression-locations-and-declaration-namespaces) to
distinguish import paths from declaration namespaces.

## Lean checks

```sh
lake build QWIRE +Tests.QWIRE
```

Successful completion checks the component and its Lean regression modules, including the
local transitive axiom audit. The regressions exercise arbitrary matrices, classical-coordinate
support, both assertion modes, correlations, off-diagonal entries and actual physical gates.
The [whole-project guide](../../docs/Validation.md) owns final acceptance and the project axiom
policy. Import/build checks do not execute the independent Python procedure below.

## Independent QASM checks

For QASM, frontend and oracle changes, generate actual compiler outputs and run the external
checker separately. This optional procedure requires Python with Qiskit and NumPy available.
Use the same shell for these commands; the first command selects an empty fixture directory.

```sh
qwire_fixture_dir="$(mktemp -d /tmp/leanqwire-qasm.XXXXXX)"
lake env lean --run scripts/qwire/ExportFixtures.lean "$qwire_fixture_dir"
python -B -m scripts.qwire.check_qasm "$qwire_fixture_dir"
```

The [exporter](../../scripts/qwire/ExportFixtures.lean) writes `.qasm` files to the supplied
directory and reports completion. The [checker](../../scripts/qwire/check_qasm.py) parses every
`.qasm` file, prints physical register/operation counts, requires its named compiler fixtures
and reports numerical-check success. Current fixture and comparison counts come from those
programs; dated observed counts and outcomes belong to the
[validation snapshots](../../docs/history/ValidationStages.md).

| Check | Inputs and established evidence | Limits |
| --- | --- | --- |
| External parser | Actual static Boolean/ripple and closed dynamic exports, including allocation, measurement, lifting and nested mixed controls, are accepted by Qiskit's OpenQASM parser. | Dynamic fixtures receive parser checks rather than external dynamic simulation. |
| Static physical simulation | Boolean and one-bit ripple bodies are compared with independently specified target-XOR permutations on every data basis input and one normalized complex coherent input per body. | Finite instances of the actual emitted gates; arbitrary-width correctness and assembled preparation/cleanup come from Lean theorems. |

The numerical metric is entrywise absolute complex-amplitude error, with `atol=1e-12` and
`rtol=0`. The coherent generator uses seed `20261121`. Data occupies low-order Qiskit basis
bits and all high-order scratch starts at zero. Comparisons retain the complete emitted
register, including workspace, and retain global phase without alignment; no numerical pruning
is used. These fixtures use the checker's explicit physical-bit layout. Returned logical
`outputPorts` and guarded dynamic output layouts remain part of the
[QASM contract](../QASM/docs/Contracts.md), with layout proofs and regressions checked in Lean.

Parser and numerical success supplies finite external evidence; it does not establish a general
OpenQASM execution theorem. Preserve the QASM contract and the
[source-symmetry counterexample](contracts/SourceSymmetry.md) when interpreting the results.
