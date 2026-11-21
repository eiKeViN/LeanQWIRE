# Validation

Checked on 2026-11-21 with Lean 4.36.0 and the pinned dependency manifest.

## Primary checks

```sh
lake build
```

The default targets are `QWIRE` and `QWIRETests`. The public aggregate imports the
implementation; the test aggregate imports all regression modules and the global axiom audit.
`QWIRETests/Axioms.lean` selects declarations by their defining project module, including
upstream staging modules and generated/private declarations, and checks their transitive axiom
dependencies. It rejects every axiom outside `propext`, `Classical.choice`, and `Quot.sound`.

Final result: `lake build` passed cleanly for both default targets (7881 build jobs including
cached upstream dependencies). The audit checked **4456 project declarations**; every transitive
axiom dependency was within the three-item whitelist. The default import graph covers all 66
implementation, regression and staging modules (8963 Lean lines). Source scans and the kernel
audit found no proof holes or new axioms. `git diff --check` also passed.

After renaming the implementation and test modules to `QWIRE` and `QWIRETests`, the full build
passed again (7881 jobs), including the same 4456-declaration axiom audit. All 61 renamed Lean
files were checked against their predecessors: only module and namespace references changed.
README relative links resolved, and the renamed export script generated all seven QASM fixtures.
The external Qiskit checks below were not repeated for this rename.

## Semantic checks

| Area | Checks exercised by definitions and regressions |
| --- | --- |
| Typed frontends | Duplicate names, absent/extra/mistyped resources, bounded positional selection, exact routing, fresh intervals, box composition, named/first-order lowering and injective renaming. |
| Quantum/classical semantics | Full-language CP, safe TP, CP failure residual, preservation of every classical coordinate, coherent mixed controls distinct from dynamic dephasing. |
| Ancillas | Incorrect assertions give safe weight one and asserted weight zero; validity iff asserted TP iff probability-one success; preparation/run/assertion wrappers preserve coherent data. |
| Rectangular amplitudes | Asserted semantics is `MρMᴴ`; dagger is matrix adjoint; postselection retains off-diagonal entries; mismatched cleanup is zero. |
| Boolean synthesis | Nested AND/NOT/XOR on the executable network, actual routed local gates, nonzero targets, scratch restoration, dagger, exact emitted gate list, and coherent off-diagonal wrapper input. |
| Arithmetic | Arbitrary-width arithmetic and carry equations; real local-gate ripple refinement; arbitrary sum/carry targets; overflow and zero-width cases; restored carry workspace; exact `9n+1` gate count and one-bit instruction order. |
| Examples | Coin/Bell matrix formulas, arbitrary-size local-gate GHZ and coherent share, Deutsch, teleportation identity on every matrix, superdense dephasing/identity on classical inputs, repeated-lift coin bias, typed Deutsch–Jozsa and QFT physicality. |
| Circuit equations | Composition/tensor/routing algebra; X/measurement and preparation equations; unitary-before-discard; HZH, phase-insensitive HSH and Hadamard-conjugated CNOT. |
| QASM | Exact syntax strings and rejected malformed syntax; output permutations; static operand bounds/distinctness; real Boolean/ripple gate sequences; dynamic branch histories/output layouts; nested quantum/classical controls; parameter domain certificates. |
| Source-symmetry correction | Concrete feedback-CNOT counterexample to the unrestricted source-noop claim; actual invalid cleanup; checked replacement control restriction. |

## Independent OpenQASM checks

The following commands export actual Lean compiler outputs and run a separate parser/numerical
check. Qiskit 2.6.2 was used for this run.

```sh
lake env lean --run scripts/ExportFixtures.lean /tmp/leanqwire-qasm-fixtures
python scripts/check_qasm.py /tmp/leanqwire-qasm-fixtures
```

The Python script requires Qiskit and NumPy; these are optional validation dependencies, not Lean
package dependencies. All seven fixtures parsed successfully: Boolean oracle, one-bit physical
ripple, coin, BNOT, branching allocation, two nested lifts, and nested mixed-control phase.

For the actual Boolean/ripple outputs, all 40 clean-workspace computational-basis inputs and two
normalized complex coherent inputs matched their independently computed target permutations.
The coherent-input generator uses seed `20261121`; comparison tolerance is `1e-12`.

## Evidence boundaries

The Lean results certify their stated source syntax, denotations, lowering passes and contracts.
They do not establish cross-assistant equivalence to Coq. The QASM parser/numerical checks are
finite external tests; they do not replace a Lean theorem for the execution semantics of emitted
text. Dynamic fixtures were parser-checked, not externally simulated by this script. Static
QASM checks supply clean scratch and arbitrary data inputs to the exported gate body; the full
Lean oracle wrappers separately prove initialization and cleanup.

Historical source discrepancies and exact coverage boundaries are collected at the ends of
`Sources.md`, `ParityReview.md` and `SourceSymmetry.md`. In particular, the QFT Fourier-matrix
correspondence and a promise-based Deutsch–Jozsa decision theorem are not claimed.
