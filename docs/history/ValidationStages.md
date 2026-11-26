# Validation snapshots

These are dated development snapshots, not the current capability specification.
Use the implementation READMEs for current contracts and local validation guides for commands.
Numerical counts, toolchain/dependency versions and statements about then-remaining work belong
to their recorded stage. Commands retain historical paths; use the
[current script index](../../scripts/README.md) for tool locations.

## Recorded stages and checks

The last stage recorded here is [Source-responsibility groups (2026-11-23)](#source-responsibility-groups-2026-11-23).
Its build and audit counts describe that snapshot, not the validation status of a later revision.
Earlier counts belong to their named stages; they are retained as historical evidence.

- [Primary checks](#primary-checks): QWIRE baseline and early SQIR/VOQC build and audit results.
- [Semantic checks](#semantic-checks): coverage recorded through the VOQC completion stage.
- [Independent OpenQASM checks](#independent-openqasm-checks).
- [Independent SQIR / VOQC checks](#independent-sqir--voqc-checks).
- [Independent native-decomposition checks](#independent-native-decomposition-checks).
- [Independent complete VOQC checks](#independent-complete-voqc-checks).
- [Evidence boundaries](#evidence-boundaries).
- [SQIR algorithm and QEC increment (2026-11-22)](#sqir-algorithm-and-qec-increment-2026-11-22).
- [Remaining non-Shor SQIR examples (2026-11-22)](#remaining-non-shor-sqir-examples-2026-11-22).
- [First Shor mathematical interfaces (2026-11-22)](#first-shor-mathematical-interfaces-2026-11-22).
- [Constructed Shor algorithm and executable circuits (2026-11-23)](#constructed-shor-algorithm-and-executable-circuits-2026-11-23).
- [Cross-source module ownership (2026-11-23)](#cross-source-module-ownership-2026-11-23).
- [Source-responsibility groups (2026-11-23)](#source-responsibility-groups-2026-11-23).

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

VOQC completion-stage result (2026-11-22): **`lake build` passed cleanly for all seven default targets**
(**8330 build jobs** including cached dependencies). The whole-project audit checked
**10709 project declarations**, including every new optimization, gate-conversion, measured-program,
graph/layout, routing, totality, embedding and workflow declaration and regression. Every transitive
axiom dependency was within `propext`, `Classical.choice` and `Quot.sound`. The public/default
import graph covers **259 project modules**, with no orphan or missing import.
Source scans found no proof holes, new axioms or `native_decide`. Staging dependency directions,
relative documentation links and `git diff --check` also passed. The independent complete VOQC
checks below were rerun from the final exporter source.

Previous SQIR core result: **`lake build` passed cleanly for all seven default targets**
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
| Complete unitary optimization | Finite pending-X frames; all Hadamard families and dnpm; adaptive affine-parity rotation merging across H blockers; independent H-free polynomial factorization; actual source Nam/light sequences and LCR output for every iteration count ≥ 2. |
| General one-qubit compilation | All 21 Full names and actual native gate words, exact IBM bridges, deterministic polar Euler/YZY with singular cases, source simplification branches and explicit nonprincipal-angle global phases. |
| Exact-domain repair | A formal impossibility theorem refutes total exact real→rational-angle conversion. Tests reject an irrational multiple of π in strict mode and prove its acceptance by the sound all-real fallback workflow. |
| Measured optimization | Actual canonicalization, first-measurement blockers and phase removal; all five classical-propagation source examples, known/disagreeing branches, reset continuation, H/target-CNOT knowledge loss and imaginary spectator coherence. |
| Graph, placement and mapping | Layout raw-check round trips and non-involutive permutations; sound/complete shortest search; four connected topologies; actual greedy allocations; support-scanned cleanup; 3/7-gate SWAP, 1/5-gate CNOT choices and independent frame-aware validation. |
| Mapping totality and register extension | Actual connected-graph existence/isSome for routing, decomposition and the all-real workflow; strict workflow domain iff; exact smaller→larger tensor embedding and physical routing with initial/final frames and directed-edge constraints. |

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

## Independent complete VOQC checks

```sh
lake env lean --run scripts/ExportVOQCFixtures.lean /tmp/voqc.json
python scripts/check_voqc.py /tmp/voqc.json
```

The exporter runs seven actual rational passes: cancellation, NOT propagation, Hadamard
reduction, dnpm, rotation merging, Nam light and the full Nam sequence. The corpus contains
7051 exhaustive short two-qubit inputs, 26 source-family/guard/boundary fixtures and 128 mixed
four-qubit 48-gate programs. It also exports actual LCR decompositions, evolving routing layouts,
intermediate SWAP words and directed decompositions. A meta exporter reflects four actual
`Full.mappingToNative` U3/CNOT words, without a second hand-written compiled sequence.

All **50435 actual optimized circuits** passed. The complete combined corpus checked
**221791 basis columns and 50969 normalized complex coherent inputs**, including **50 LCR
repetitions from 10 successful decompositions** at iteration counts 2/3/4/7/16, six explicit
LCR failures, **480 framed mapping words**, and four actual U3/CNOT outputs. **104 mapping
cases use non-involutive initial layouts**, checking the forward logical-to-physical direction
rather than relying on a swap's inverse coinciding with itself. Four hardware shapes and
unidirectional edges are included. All 35 malformed-input pass calls rejected their inputs;
disconnected, bad-endpoint and repeated-path routing failures are also checked.

The independent interpreter uses only Python's standard library. Exact passes and mapping
frames are compared directly. Phase-equivalent passes infer **one unit scalar for the entire
operator**, use it for every basis column, and reuse it for the coherent-input comparison.
An I-versus-Z negative self-check prevents accepting a different scalar for each column.
The maximum observed absolute amplitude error was **4.11e-15**, below tolerance **1e-12**.
Directed CNOT constraints and proved count bounds are checked where appropriate; dnpm's
intentional direction reversal and NOT/Nam gate-count growth are treated explicitly.

These finite external checks supplement the universal Lean theorems. They do not numerically
evaluate the noncomputable general Euler synthesis; that interface is covered by its all-real
kernel proofs, singular-case/trig regressions and exact emitted-parameter contracts.

## Evidence boundaries

The complete VOQC workflows additionally have explicit connected-graph success contracts and
cross-width tensor/padding bridges. Their Full constraints refer to the CNOT edges actually
emitted by native lowering. The false upstream exact real-to-rational postulate is refuted and
replaced with the proved accepted domain and all-real IBM fallback documented in the
[VOQC ledger](../../VOQC/docs/SourceMap.md).

The Lean results certify their stated source syntax, denotations, lowering passes and contracts.
They do not establish cross-assistant equivalence to Coq. The QASM parser/numerical checks are
finite external tests; they do not replace a Lean theorem for the execution semantics of emitted
text. Dynamic fixtures were parser-checked, not externally simulated by this script. Static
QASM checks supply clean scratch and arbitrary data inputs to the exported gate body; the full
Lean oracle wrappers separately prove initialization and cleanup.

Historical source discrepancies and exact coverage boundaries are collected at the ends of
`docs/References.md`, `docs/history/SourceReviews.md` and `QWIRE/docs/SourceSymmetry.md`. For the QWIRE examples specifically, the QFT Fourier-matrix
correspondence and a promise-based Deutsch–Jozsa decision theorem are not claimed.

## SQIR algorithm and QEC increment (2026-11-22)

The first [example increment](../../SQIR/Examples/docs/SourceMap.md) passed all seven default targets with
`lake build` (8354 jobs). The transitive audit checked **10928 project declarations**
and admitted only `propext`, `Classical.choice`, and `Quot.sound`. All **271** project
implementation/regression/staging modules are reachable from the default aggregates.
The new case-study and regression modules contain **1124 Lean lines**. Targeted builds
and the final whole-project build produced no warnings in this increment.

Independent source-responsibility review checked the actual GHZ cascade, both oracle contracts,
full interference proofs, literal coherent recovery sequence and decomposed Toffolis, exact
phase-code matrix correspondence, emitted native instructions, and arbitrary-matrix partial
trace. It found no remaining material gap in the first-increment contracts. Source intermediate
helpers are not copied lemma by lemma: syndrome-basis equations and exact physical basis-change
operators replace some source tensor-vector formulations.

```sh
lake env lean scripts/ExportExampleFixtures.lean
python -B scripts/check_examples.py /tmp/leanqwire-example-fixtures.json
```

The exporter reflects actual emitted U3/CNOT lists and exact rational affine expressions
`a*pi+b` for angles. It does not maintain a second hand-written copy of the gate words.
The standard-library Python checker independently simulates these instructions against
separate intended state specifications. **58 native fixtures and 226 amplitude comparisons**
passed at tolerance `1e-12`; the largest error was **1.49e-15**. Coverage includes:

- GHZ widths zero through seven, and prefix preparations with untouched zero spectators.
- All four Deutsch oracle words, including their different global signs.
- Every BV secret of widths zero through four, and three width-five secrets.
- Both three-qubit codes, all four supported errors, and five logical amplitude pairs, including
  imaginary and unnormalized inputs.
- Every basis column and a dense coherent input comparing the complete bit/phase workflows.
- An actual double-bit-flip circuit producing the expected logical X instead of false recovery.

These finite numerical checks supplement the arbitrary-width/arbitrary-amplitude Lean theorems.
`git diff --check`, source proof-hole/axiom scans and relative documentation links also passed.
At this stage the larger algorithm/QEC/Shor packages were outside the completed scope; later snapshots below record their implementation.

## Remaining non-Shor SQIR examples (2026-11-22)

All seven default targets passed `lake build` (**8428 jobs**) without warnings.
The transitive axiom audit checked **11643 environment declarations**, permitting only
`propext`, `Classical.choice`, and `Quot.sound`. Import-graph analysis found **308 project
modules**, all reachable from the default aggregates and none orphaned. The increment adds
**37 production/regression/staging modules and 4715 Lean lines** (excluding validation scripts).
These are environment and source counts, not counts of independent mathematical theorems.

```sh
lake env lean scripts/ExportRemainingFixtures.lean
python -B scripts/check_remaining_examples.py /tmp/leanqwire-remaining-fixtures.json
```

The exporter reflects actual native gate lists, real angles as exact rational expressions,
and the actual nested measured teleportation `Program`. A separate standard-library simulator
checks state amplitudes, density sums and physical marginals. **679 fixtures and 991 comparisons**
passed at tolerance `1e-11`, with maximum error **5.53e-15**:

- 585 Wiesner encoding/reading combinations, all strings/bases through width three.
- Four superdense messages and two concrete Simon oracles.
- All Fourier matrix columns through width five, both before/after reversal and the actual inverse.
- The actual teleportation measured/reset syntax on four complex logical inputs, all four branch
  vectors and the sum of their unnormalized outer products.
- 27 single X/Z/XZ errors across every physical position of the nine-qubit code, plus nine
  non-Pauli U3 errors; exact full logical/syndrome amplitudes, including imaginary coherences.
- Eight actual DJ constant/balanced/AND circuits, including nonpromise truth tables.
- Ten actual Grover phase-oracle circuits and four padded Boolean-oracle circuits at several
  iteration counts, retaining the complete global sign and kickback target amplitudes.
- Fourteen QPE circuits covering every dyadic phase through estimator width three, on both
  target eigenstates.

Independent review checked source scopes and actual semantic connections; the details and
QFT reversal correction are in [ParityReview.md](SourceReviews.md). Proof-hole/axiom scans,
`git diff --check`, relative document links and complete module reachability also passed.
The first-increment 58 fixtures/226 comparisons remain recorded above, giving 737 fixtures
and 1217 comparisons across the two example increments.

## First Shor mathematical interfaces (2026-11-22)

The new mathematical/consumer modules passed all seven default targets with `lake build`
(**8698 jobs**). The transitive audit checked **12168 environment declarations**, all
within the existing `propext`, `Classical.choice`, `Quot.sound` whitelist. All **361** project
modules are reachable, with no orphan implementation/test/staging modules. The increment
adds **53 production/regression/staging Lean modules, 5555 lines**, excluding scripts.
No new proof holes, axioms or module warnings were found; documentation links and
`git diff --check` passed. Dependency/toolchain manifests are unchanged.

Meaningful acceptance proofs include:

- Natural modular powers, actual unit-group order, arbitrary-exponent orbit collisions,
  positive/zero exponent behavior, and nontrivial gcd factors for squarefree/nonsquarefree inputs.
- Actual Boolean/BitVec/Fin/QFT value roundtrips, explicit BE/LE reversal, bounded-residue
  valid-image characterization and numerical CNOT/XOR update contracts.
- Exact non-dyadic nearest samples, finite range/injectivity, the signed half-open QPE interval,
  Legendre accuracy, source-sized `2m+2` candidate lists and exact validated minimum order recovery.
- `N=21,a=2`: nearest eight-bit `1/6` sample to actual convergents, exact order six and factor seven,
  also through the physical-register adapter. No correct-order oracle is assumed in that theorem.
- Actual native QPE(identity) output to normalized Born PMF, a uniform classical base and Option
  postprocessing, exact success one half and an independent retry bound `(1/2)^t`.
- Bad/noncoprime phase samples and accepted order multiples that can fail factor extraction;
  every reported factor still satisfies the unconditional checked-output contract.
- Actual nine-CNOT modular multiplication for `N=15,a=2`, all fifteen valid basis inputs,
  orthonormal orbit eigenstates and exact coherent input expansion. An actual extension with
  two clean workspace wires checks the data-first encoding and all 64 target coordinates.
- Actual non-dyadic U1 eigenphase `1/3` QPE, both signs of rounding error, zero width, and the
  general half-grid probability lower bound `1/4`. A centered finite Fourier sum proves the
  constant without dividing by the phase error.
- Native QPE/Born marginal, integer decoding and actual postprocessing succeed at least
  `1/16` in the real `N=15,a=2` multiplier example, with and without workspace. The proof
  supplies neither an eigenstate decomposition nor a probability premise.
- Euler-product totient density `phi(r)/r >= 1/(log2 N+1)` and the exact weaker source
  fourth-power estimate. Normalized convergent denominators are monotone for all natural
  sample ratios, proving earliest-success/minimum selection equality for every validator.
- Exact favorable-base half mass, including repeated-prime modulus 45. A checked modulus-65
  counterexample rules out an invalid arbitrary-involution pairing argument.
- Full uniform-base/gcd/native-QPE/Born/postprocessing body success at least
  `1/[8(log2 N+1)]`, amplified retry failure and unconditional proper-factor support.
  Its sole circuit premise is actual valid-input modular multiplication with clean scratch.
- Weak orbit-only replacement powers preserve actual native vectors and complete PMF laws;
  an actual U1 replacement fixture has different off-orbit action while preserving the input law.

```sh
lake env lean --run scripts/ExportShorMathFixtures.lean /tmp/shor-math-fixtures.json
python -B scripts/check_shor_math.py /tmp/shor-math-fixtures.json
```

The exporter executes actual nearest-grid, register conversion, convergent denominator,
modular validation and optimized factor APIs. The independent checker uses Python `Fraction`,
a forward numerator/denominator convergent recurrence, elementary modular order search and
source-style gcd extraction. **1406 exact fixtures passed**: 166 instances satisfying the
sufficient exact-order conditions, 218 proper-factor outputs and 232 noncoprime phase cases.
There is no numerical tolerance. Generic half-tie behavior is checked in the Lean regressions;
legal dyadic fixture grids have no exact half-integer cases.

Independent source/consumer review checked the twelve pinned Shor files and the actual
new APIs. Continued-fraction indexing agrees on legal samples; earliest/minimum selection is
now formally equal. Independent review of the final consumer found no semantic defect in its
encoding, coherent marginal, input domain, implementation premises or probability composition.
The conservative QPE constant and PMF-versus-entropy boundary are centralized in
[ShorMathematics.md](../../SQIR/Shor/docs/contracts/Mathematics.md). These results do not claim a general modular-arithmetic
circuit constructor, verified external entropy implementation, even/prime-power preprocessing,
the source sharp QPE constant or actual emitted resource bounds.

## Constructed Shor algorithm and executable circuits (2026-11-23)

This increment closes the implementation premises left in the mathematics stage. Actual
Cuccaro gates, comparison/subtraction, modular addition, weighted accumulation, physical
register swaps and inverse-constant cleanup construct the full clean modular multiplier.
The computable native plan is proved equal to the constructed QPE circuit, including the
complete Born law on the all-zero input. `Algorithm.success` and `legacy_success` consequently
have no caller-supplied program or implementation premise. The new source/implementation
ledger is [ShorCompletion.md](../../SQIR/Shor/docs/Contracts.md).

All seven default targets passed `lake build` (**8806 jobs**). The transitive audit checked
**13291 environment declarations**, permitting only `propext`, `Classical.choice`, and
`Quot.sound`. The increment adds **50 production/regression/staging Lean modules and 6004
Lean lines**, excluding scripts; all **411 project modules** are reachable, with no orphans.
No new warnings, proof holes or axioms were found. Python syntax, document links and
`git diff --check` passed. Dependency and toolchain pins remain unchanged. These declaration
and source counts are not counts of independent mathematical theorems.

Kernel-checked acceptance includes full-register cleanup and spectator preservation;
unreduced unit constants; the nonunit collision obstruction; odd and even exact orders;
period one; the `N=15` and non-dyadic `N=21` constructed samplers; uniform-base/gcd/quantum
body composition; original source-shaped success/retry bounds; unconditional proper-factor
output; exact symbolic/native and typed QASM roundtrips; and native resource bounds for
individual circuits and bounded sequential job lists. The generic exact-order event is
separate from factor extraction and requires no even-order or minus-one promise.

The independently simulated fixtures below use the **general arithmetic constructor**,
not the earlier specialized nine-CNOT example. Their precision overrides keep simulation
tractable; the default-width success theorems are checked separately in Lean.

| Modulus/base | Precision | Qubits | Actual U3/CNOT gates | Full-state L2 error |
| --- | ---: | ---: | ---: | ---: |
| 3 / 2 | 2 | 18 | 674047 | 2.51e-11 |
| 15 / 2 | 3 | 27 | 4031329 | 1.43e-10 |
| 21 / 2 | 3 | 31 | 8810440 | 3.06e-10 |

```sh
lake env lean --run scripts/ExportShorCircuit.lean 3 2 /tmp/shor-small 2
python -B scripts/check_shor_circuits.py --self-test --qasm /tmp/shor-small.json
python -B scripts/run_shor.py 15 --attempts 4 --base 2 --precision 3
```

The checker executes every emitted native gate and compares complete complex amplitudes,
including global phase, with direct modular-exponentiation/inverse-DFT amplitudes. All three
fixtures had zero workspace-error and invalid-residue mass. QASM instructions, rational-pi
angles, reversed classical measurement assignment, exact instruction counts and proved
resource budgets also matched. Acceptance tolerance is `1e-8`; sparse pruning uses `1e-14`
and a separately tracked cumulative L2 budget at most one quarter of that tolerance. The
largest observed pruning budget was `1.55e-10`. These numerical checks supplement exact
proofs and do not replace them.

The actual automated `N=15` experiment produced raw samples **0, then 2**; the same Lean
consumer used in the proof returned **null, then factor 3**, and the runner stopped after
the second attempt. It generated and simulated the actual 4031329-gate circuit on each
quantum attempt. This uses fixed-base/precision experiment modes, not an empirical check
of the default-width uniform-base success rate. Additional interface checks cover the gcd
shortcut, zero attempts, prime-input failure, rejected out-of-range samples, ignored
backend-supplied factors and consistent experimental precision at export and consumption.

The CI workflow now runs the small general-circuit/QASM check and the Lean receipt consumer
after the full default build. External randomness, physical/simulator Born conformance,
floating-point execution and text-parser correctness remain the explicit execution boundary;
the typed codec, generated native circuit, checked output and ideal discrete probability
laws are proved. The success domain remains odd non-prime-power `N>1`, as in the source.

## Cross-source module ownership (2026-11-23)

Five mixed implementation files were separated into twelve implementation leaves, retaining
their original public import facades and declaration namespaces. Syntax, unitary interpretation,
operations and density bridges now have distinct homes; QWIRE physical soundness precedes
ancilla characterizations. The [SQIR](../../SQIR/docs/Architecture.md) and
[QWIRE](../../QWIRE/docs/Architecture.md) records distinguish definitions, consumers and
similar basenames. Coherent syntax/gate interfaces were assigned one owner without duplication.

All eighteen moved source segments were checked byte-for-byte against the original declaration
and proof bodies. Other Lean edits only narrow imports or make the actual phase-conjugation
dependency explicit. All seven default targets passed (**8830 jobs**); the transitive audit
checked **13292 environment declarations** with only the existing three axioms. All **423 project
modules** are reachable and the import graph is acyclic. Dependency/toolchain pins are unchanged.

The actual native-decomposition exporter and independent checker passed again: **26 words,
13 families, 734 basis columns and 26 coherent inputs**, maximum amplitude error **2.73e-15**
at tolerance `1e-12`, retaining all phases. Documentation links and `git diff --check` passed.

## Source-responsibility groups (2026-11-23)

The remaining implementation and regression files were assigned one canonical group, with
**299 Lean file moves** and **55 public group entry points**. Existing semantic names such as
QWIRE Frontend/QASM/Oracle and Shor Arithmetic are retained explicitly; OrderFinding is the
descriptive Shor.v group. General foundations remain under their intended upstream paths.

Internal imports use concrete leaves, including `meta import` declarations. Group directories
describe ownership and navigation, not independent package layers. All **476 project modules**
are reachable and acyclic, with no production-to-test dependency or cache-only import target.
The test-only frontend regression now belongs to QWIRETests. Five previously promised import
facades are retained; public declaration namespaces are unchanged. Fine-grained module paths
follow the new layout.

Every baseline Lean file was compared with its canonical destination. Declaration and proof
tokens are unchanged; edits outside imports are declaration-free entry points and one removed
pre-existing trailing space. Dependency/toolchain pins remain unchanged. Project outputs were
rebuilt after the path migration; the final seven-target build passed **8936 jobs** and audited
**13292 environment declarations**, with only `propext`, `Classical.choice` and `Quot.sound`.

All sixteen selected export/check invocations passed on the reorganized source:

| Independent check | Rechecked coverage |
| --- | --- |
| Native decompositions | 26 actual words across 13 families; 734 basis columns and 26 coherent inputs |
| First algorithm/QEC examples | 58 fixtures and 226 comparisons |
| Remaining algorithm/QEC examples | 679 native/measurement fixtures and 991 comparisons |
| Rational cancellation | 15979 actual circuits, 65515 basis columns and 15979 coherent inputs |
| Complete VOQC | 50435 optimized outputs, 221791 basis columns, 50969 coherent inputs, 50 LCR repetitions and 480 framed mapping words, including four reflected native outputs |
| Shor mathematics | 1406 exact classical/bridge fixtures |
| General Shor native export | N=3, a=2, precision=2; 674047 actual gates, full-state L2 error 2.51e-11, zero workspace/invalid-residue mass, exact QASM parity |

The QWIRE exporter generated all seven QASM fixtures; the optional Qiskit parser was not rerun
because Qiskit was unavailable. The actual Lean receipt consumer returned factor 3 for the
modulus-15 receipt regression. These checks retain their existing phase, noise, external-parser
and simulation boundaries; this reorganization adds no new algorithmic correctness claim.

## 2026-11-24 VQO OQASM and classical arithmetic

Baseline: `c5da8b9747245dac3f34b371dd9e32e9b1f0055f`; source:
`inQWIRE/VQO@e57d3fcbe91265285cd6f75f03706f0366fe7bd2`.
The [current VQO contracts](../../VQO/docs/Contracts.md) distinguish closed OQASM correctness,
parameterized arithmetic results, independently checked late endpoints and deferred source groups.

The configured full `lake build` passed **9022 jobs**. The transitive audit checked
**14567 imported project declarations**, using only `propext`, `Classical.choice` and `Quot.sound`.
The fresh source-module coverage guard found **520 project source modules**, all loaded and
selected. The eight Python audit-coverage regressions also passed. Toolchain and dependency
pins were unchanged.

The actual-native exporter/checker passed **61 circuits and 4227 inputs**, with maximum
complete-vector L2 error **2.8808452835189828e-12** at tolerance `1e-8`. Checks retained scalar
phase and every scratch/spectator coordinate. They covered finite-word products, dirty
accumulators, source fixed-point truncation, quotient/remainder dirty-XOR outputs, moduli zero
through nine, nonunit modular accumulation, retained modular-doubling flags, and OQASM Fourier,
inverse, virtual-layout and controlled execution. Deliberately wrong comparison polarity,
an extra spectator X and an extra global scalar phase were each rejected by the checker.

Independent source review found and corrected repeated-halving truncation of oversized fixed
constants. Separate-output oracle cleanup now requires global output freshness/injectivity;
the multiply/add benchmark requires the swapped-input layout to be valid. The source's
modular multiplication input-to-output transfer is implemented by a real final exchange.
The source-history algorithm replacement and conservative finite-Phi precision restriction
are recorded in the current coverage contract. Numerical checks do not turn the remaining
tested whole-product or quotient assertions into universal arithmetic theorems.

## 2026-11-24 VQO Fourier arithmetic

Baseline: `72bd6414482617687aac674072dbaf7ce9254046`; source:
`inQWIRE/VQO@e57d3fcbe91265285cd6f75f03706f0366fe7bd2`, `RZArith.v`.
The [current contracts](../../VQO/docs/contracts/FourierArithmetic.md#arithmetic-guarantees) distinguish
universal arithmetic, checked literal constructions and source counterexamples.

The configured full `lake build` passed **9082 jobs**, auditing **15438 imported project
declarations** with only `propext`, `Classical.choice` and `Quot.sound`. The fresh coverage
guard found **550 project source modules**, all loaded and selected. All eight Python
audit-coverage regressions passed. Toolchain/dependency pins were unchanged.

The new actual-native exporter/checker passed **40 circuits and 605 input states**,
**five source bounds/mode rejections**, and **three deliberate polarity/global-phase/spectator
faults**. Maximum complete-vector L2 error was **2.7607047986406416e-13**, tolerance `1e-8`.
Every sample included nonzero scalar phases, a coherent Phi spectator, full workwire comparison
and reversed physical placement. The exported instructions came from checked literal recipes.
Python expectations used independent integer arithmetic and amplitude interpretation.

Checks included dirty-flag comparison, main/alternative modular sums and transfers, nonunit
unreduced constant accumulation, full small product/accumulator combinations, both benchmarks,
retained-prefix arithmetic and signed-payload exact/approximate divmod examples. A separately
labelled accepted source quotient counterexample checked literal XOR-by-two behavior for
width 3, divisor 3 and input 0; it did not validate a quotient specification.

Universal Lean results cover constant/variable add/sub, signed high-bit comparison, reduced
modular addition, every modular accumulation prefix and inverse-based full modular transfer.
Exact native arithmetic theorems use genuine source typing, precision and invariant premises.
Raw/bounded correspondence connects extraction recipes to these proofs. Late whole-product,
division and approximation properties retain their finite-evidence boundaries.

Independent review found no remaining blockers within the stated contracts. The pinned source's
late mode, allocation, complement, fixed-product cleanup and quotient-headroom defects are
preserved and regression-tested; see the [source issue guide](../../VQO/docs/contracts/FourierArithmetic.md#literal-source-issues).
The imperative front end and oracle examples remain a subsequent VQO milestone.

## 2026-11-24 VQO imperative and oracle mainline

Baseline: `dcc2108d937155db3a6d0686ee88e4ea8af32d88`; source:
`inQWIRE/VQO@e57d3fcbe91265285cd6f75f03706f0366fe7bd2`.
This milestone implements the remaining imperative, oracle and extraction responsibilities;
PQASM remains separate. The [current contracts](../../VQO/docs/contracts/ImperativeCompilation.md)
distinguish literal behavior, explicit program-assembly refinements and proof guarantees.

The full configured `lake build` passed **9164 jobs** without warnings in the new modules.
The transitive audit checked **17354 imported project declarations**, allowing only
`propext`, `Classical.choice` and `Quot.sound`. The fresh coverage guard checked **591 source
modules**, all loaded and selected. All eight audit-coverage regressions passed. Toolchain and
dependency pins were unchanged.

Fresh actual compiler export and independent checking passed:

| Check | Recorded result |
| --- | --- |
| Actual small native circuits | 29 circuits, 1528 complete complex input states |
| Native numerical error | Maximum L2 `6.084733993544419e-13`, tolerance `1e-8` |
| Actual 32-bit compiled classical ChaCha ASTs | One double round and ten double rounds, independent integer/RFC pre-feed-forward vectors, clean scratch |
| Source constants | All 64 round constants and eight SHA-224 initial words; exact integer prime-root reference and independent source-order comparison |
| Compile-time classical arithmetic | Four independently checked partial results, with no emitted circuit |
| Literal arithmetic counterexamples | Three separately labelled native fixtures |
| Rejections | Nine source/bounds/mode/diagnostic cases |
| Fault sensitivity | All three arithmetic/global-phase/spectator injections detected |

Every small native sample retained scalar phase, a coherent spectator, all scratch wires and
reversed physical placement. Full 32-bit cases used actual X/CU/shift AST Boolean execution,
rather than attempting a large full-state simulation. Checked end-to-end examples included
both backend flags, dirty targets, inverse history, scaled quarter rounds, no-argument
compute/copy/uncompute calls and complete programs through the executable assembly route.

Universal proofs include full interpreter soundness, classical partial evaluation/history
correspondence, actual unary selector arithmetic, actual raw-to-ripple correspondence,
pure/mixed condition comparison and exact native lifting. The pinned source has no full
statement/function/program compiler-correctness theorem; these checks add no such blanket claim.
Source compiler/example defects and the separately named assembly repairs remain explicit.

## 2026-11-24 VQO PQASM extension

Baseline: `2d0fb48c77b81eced38a1085b2f3d0d784107358` (merged PR #8); source:
`inQWIRE/VQO@e57d3fcbe91265285cd6f75f03706f0366fe7bd2`, `PQASM.v`.
The [PQASM guide](../../VQO/docs/contracts/PQASM.md) owns the current source and native contracts.
This completes the initial VQO source-group implementation; existing arithmetic and imperative
proof boundaries remain unchanged.

The final configured `lake build` passed **9196 jobs**. The transitive audit checked **17874
imported project declarations**, allowing only `propext`, `Classical.choice` and `Quot.sound`.
The fresh coverage guard checked **607 project source modules**, all loaded and selected.
All eight audit-coverage regressions passed. Toolchain and dependency pins were unchanged.

Fresh actual compiler export and independent checking passed:

| Check | Recorded result |
| --- | --- |
| Actual native circuits | 37 cases, 452 complete complex input states |
| Independent references | Direct DFT, literal partial-transform kernels, controlled phases and tensor H/RZ |
| Numerical error | Maximum L2 `4.952095633958572e-15`, tolerance `1e-8` with a separate pruning budget |
| Literal source inference | 19 accepted cases; rejected constructions retain the original register/prefix rules |
| Local symbolic execution domain | 35 cases safe on every sampled input; two source-inverse cases are checked only as physical circuits |
| Rejections | Three explicit bounds/unsafe-H domain cases; additional negative Lean regressions |
| Inverses | Separately compiled source inverse, actual native adjoint and a complete physical round trip |
| Fault sensitivity | All three global-phase, spectator and rotation-angle injections detected |

Samples retain scalar phases, a coherent spectator and noncanonical layouts; both canonical
and reversed layouts are included. The spectator is classified Had 0, permitting its arbitrary
relative phase within the extended source state invariant. Source typing acceptance and local
domain checks remain separately recorded.

Universal results include complete literal type inference, mode/Fourier invariant preservation,
source-typed derivation of every native execution premise, exact full-vector native lowering
and recovery by the actual native adjoint. The general-Phi symbolic inverse failure remains an
explicit regression. The source file contains no correctness lemmas; these Lean results do not
add an analytic approximation bound or a Coq-to-Lean equivalence claim.

Independent workers reviewed the source contracts, native proofs, numerical kernels and final
documentation without finding additional material gaps. The PQASM exporter/checker is included
in CI alongside the existing VQO suites.
