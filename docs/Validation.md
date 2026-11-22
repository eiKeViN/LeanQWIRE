# Validation

Checked on 2026-11-22 with Lean 4.36.0 and the pinned dependency manifest.

## Primary checks

```sh
lake build
```

The default targets are `QWIRE`, `QWIRETests`, `SQIR`, `SQIRTests`, `VOQC`, `VOQCTests`, and
`ProjectTests`. Each implementation aggregate imports its implementation; each test aggregate
imports its regression modules. `ProjectTests/Axioms.lean` imports all three test packages and
selects declarations by their defining project module, including
upstream staging modules and generated/private declarations, and checks their transitive axiom
dependencies. It rejects every axiom outside `propext`, `Classical.choice`, and `Quot.sound`.

Current SQIR core result: **`lake build` passed cleanly for all seven default targets**
(**8076 build jobs** including cached dependencies). The whole-project audit checked
**7064 project declarations**, including all new general-program, projector, real-phase,
native-decomposition and extraction APIs and regressions. Every transitive axiom dependency
was within the three-item whitelist. Static import-graph checking covered **163 project modules**
with no orphan or missing module. Staging dependency directions, source scans for proof holes,
new axioms and `native_decide`, relative documentation links and `git diff --check` passed.
The native-decomposition exporter was rerun against the final sources; all independent checks
below passed again.

Previous unitary/GateCancellation result: **`lake build` passed cleanly for all seven default targets**
(**7998 build jobs** including cached dependencies). The audit checked **5850 project declarations**
across QWIRE, the completed SQIR unitary modules, VOQC GateCancellation, their regressions and
shared staging modules. Every transitive axiom dependency was within the three-item whitelist.
The audit now explicitly imports every public implementation aggregate as well as every test
aggregate, so API modules without dedicated test imports are also covered. Static import-graph
checking found no orphan implementation, regression or staging module. Source scans, relative
README links and `git diff --check` passed.

Previous result after the first SQIR and VOQC work packages: **`lake build` passed cleanly for all seven targets**
(7920 build jobs including cached dependencies). The whole-project audit checked **4783 project
declarations** across QWIRE, SQIR, VOQC, their regressions and the shared staging modules. Every
transitive axiom dependency was within the three-item whitelist. Source scans found no proof
holes or new axioms; `git diff --check` and relative README links also passed.

The original QWIRE baseline passed cleanly for its two targets (7881 build jobs including
cached upstream dependencies). The audit checked **4456 project declarations**; every transitive
axiom dependency was within the three-item whitelist. That baseline import graph covered all 66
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
| SQIR indexed core | Bounds and alias rejection; all valid programs round-trip exactly; nonadjacent CNOT basis/amplitude action; preservation of imaginary off-diagonal entries; Hadamard normalization/sign and XZ versus ZX execution order/global phase; exact phase laws, disjoint commutation, genuine dagger and CP/TP channel contracts. |
| VOQC cancellation | Nonadjacent unary and CNOT cancellation; cascading and interleaved pairs; overlap barriers and reversed CNOT operands; malformed inputs rejected before optimization; twelve actual gates reduce to identity. The inverse baseline retains a sublist theorem; the complete pass proves exact matrix/channel, gate-count and directed-connectivity contracts. |
| Rational phases | Canonical `[0,2)` normalization for negative/periodic coefficients; T²=S and not identity; exact S amplitudes and off-diagonal phases; X–S–X has the channel of S† but a different exact matrix. |
| General unitary programs | Arbitrary real U3 parameters and inverse; actual operand relabeling; parallel/register-extension embeddings; complete structural-to-native lowering; nested sequence/parallel/permutation/control emits an independently specified 21-gate list. |
| Native control | Six-instruction exact CU with its essential control phase; fifteen-instruction Toffoli on arbitrary positions and spectators; existing nonleading fresh control emits 27 gates for a mixed body at unchanged width; exact enabled/disabled row contracts. |
| Complete GateCancellation | Nine literal and nine gapped default-optimizer regressions, all nine matcher families, feedback and first-reference guard blockers, final-gap handling, canonical Z, true inverse cancellation and malformed zero phases rejected before simplification. |
| General measured programs | True-first unequal branch weights, unread Bell measurement with two half-weight branches, zero and unitary bridges, exact reset/set, arbitrary-matrix spectator coherence, finite repeat and while with the source skip cutoff. |
| Reachable pure branches | Nonzero projection equivalent to nonzero Euclidean norm, impossible branches, unnormalized complex amplitudes, zero-input skip/unitary versus measurement behavior; duplicate reset outputs count twice in the exact density sum. |
| Real phase and structured operations | Arbitrary-real phase equivalence and channel equality, exact phase propagation, preserved actual native support under nested dagger, and exact control/inverse/repetition compatibility. A negative regression shows why coherent control does not preserve global-phase equivalence. |
| Optimized named decompositions | Exact arbitrary-register semantics for all thirteen source families; scalar-sensitive CH and square-root-X, explicit negative/imaginary RC3X phases, nonadjacent coordinates and correlated spectators. |
| Extraction IR | All fourteen source constructors, separate elementary intended matrices, checked arity/bounds/distinctness, native lowering, genuine inverse, two decomposition stages, operand maps, parallel repetition and proved sufficient default control fuel. |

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

## Independent SQIR / VOQC checks

```sh
lake env lean --run scripts/ExportSQIRFixtures.lean /tmp/sqir-voqc-fixtures.json
python scripts/check_sqir.py /tmp/sqir-voqc-fixtures.json
```

The exporter checks external operands and runs the actual full `VOQC.cancelGates` pass.
The independent checker uses only Python's standard library, applying H/X/Z, rational phase
shifts and CNOT directly to complex amplitude vectors. It does not call the Lean evaluator or
reuse its matrices. Coordinate zero is the least significant bit of the numerical basis index.

The checked set comprises all 4681 old-alphabet two-qubit circuits of length at most four,
11155 short circuits including negative/zero/periodic rational phases, four baseline boundary
fixtures, eleven literal/gapped source-rule and blocker fixtures, and 128 forty-eight-gate
four-qubit mixed programs. All **15979 circuits** passed: **65515 basis columns** and
**15979 normalized complex coherent inputs**, with direct amplitude comparison at tolerance
`1e-12` retaining global phase. **10141 circuits** had fewer gates after optimization. Outputs
also retained valid operands and introduced no new directed CNOT edge. Phase fusion is not
checked as a source subsequence, since it constructs new parameters and can move instructions.

These finite external tests supplement the arbitrary-width Lean theorems; they are not numerical
proofs of complete semantics or Coq/Lean equivalence. The previous inverse-only baseline separately
passed 4685 circuits, 18759 basis columns and 4685 coherent inputs, with 1771 reductions and the
stronger deletion-only sublist property.

## Independent native-decomposition checks

```sh
lake env lean scripts/ExportDecompositionFixtures.lean
python scripts/check_decompositions.py /tmp/leanqwire-decomposition-fixtures.json
```

The exporter reflects the actual Lean `NativeCircuit` definitions into U3/CNOT instructions.
Real angle expressions are exported as exact rational affine expressions `a*pi+b`; the checker
evaluates U3 independently using Python's standard library. There is no second hand-written
copy of the emitted gate words. Set `LEANQWIRE_DECOMP_OUTPUT` to select another output path.

All **26 actual native words across 13 decomposition families** passed: CH, CU1/CU2/CU3,
CCU1, CSWAP, CCZ, C3X, RC3X, RTX/CRTX, C3SQRTX and C4X. The checker compared **734 basis
columns and 26 normalized complex coherent inputs**, with absolute complex-amplitude tolerance
`1e-12` and maximum observed error `2.73e-15`. Every family has a minimal-width and a
nonadjacent/spectator fixture; the largest uses seven qubits. Gate counts are checked against
the actual source words, including 31/18/55/105 for C3X/RC3X/C3SQRTX/C4X. RC3X's expected
phase is evaluated on the input bits, before its target permutation. No global-phase alignment
is used.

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
