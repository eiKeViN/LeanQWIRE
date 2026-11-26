# Source-review snapshots

These are dated development snapshots, not the current capability specification.
Use the implementation READMEs for current contracts and local validation guides for commands.
Numerical counts and statements about then-remaining work belong to their recorded stage.

## Initial QWIRE review (historical)

Reviewed against inQWIRE/QWIRE revision
[`6cb3e5acdf3cc7351ac839c2339f5124a160cc31`](https://github.com/inQWIRE/QWIRE/tree/6cb3e5acdf3cc7351ac839c2339f5124a160cc31).
The review followed actual circuit construction through lowering and matrix denotation, rather
than treating similarly named Boolean functions or theorem names as implementation parity.

### Checked connections

| Source responsibility | Lean witnesses | What the connection establishes |
| --- | --- | --- |
| `Contexts.v`, `HOASCircuits.v`, `DBCircuits.v` | `Frontend/Pattern`, `Program`, `DeBruijn`, `Fresh`, `Renaming` | Named resources remain linear; patterns and routing retain wire kinds; host-binder elimination commutes with core lowering; injective renaming preserves the entire lowered circuit and both denotations. |
| `Denotation.v` | `Gate`, `Circuit`, `Soundness`, `Classical` | Arbitrary finite input matrices; safe semantics is CP and TP; asserted semantics and the safe-minus-asserted failure map are CP; classical coordinates stay diagonal, including correlated mixed tensor inputs. |
| Recursive `ctrl`/`bit_ctrl` and `trans` in `Contexts.v` | `ControlledUnitary`, `Unitary` | Quantum and classical controls can nest in either order; all controls retain their coherent matrix meaning. Recursive adjoint is the matrix inverse; sequential/parallel unitary circuits cancel in both directions. |
| `UnitarySemantics.v` | `Unitary`, `Amplitude` | General unitary dagger cancellation and actual rectangular amplitude operators; asserted channel equals matrix conjugation; initialization/assertion adjoint correspondence. |
| `Ancilla.v` | `Ancilla`, `Soundness`, `Prepare`, `Oracle/Ancilla` | Matching initialization/cleanup, joint compute–uncompute, and assembled workspace preparation/run/assertion; validity is equivalent to asserted trace preservation and probability-one success on every mixed state. |
| `Oracles.v` | `Oracle/Compiler`, `Physical`, `Ancilla` | Structural Boolean compilation, unchanged inputs, target XOR and restored scratch; the separate local NOT/CNOT/Toffoli implementation is connected to the compiled network and full density semantics. |
| `Arithmetic.v` | `Oracle/Arithmetic`, `ArithmeticPhysical` | Boolean/numerical ripple specification, recursive reversible network, clean-carry action, and assembled ancilla cleanup; local full-adder and routing structures are explicit. |
| `HOASExamples.v`, `HOASProofs.v`, `Deutsch.v`, `GHZ.v` | `Examples/*` | Concrete gate circuits and matrix formulas for the implemented examples; the algorithm definitions and theorems can be inspected separately. |
| `QASM.v`, `QASMPrinter.v` | `QASM/Syntax`, `Expression`, `Unitary`, `Export`, `Validation`, `Reversible`, `Dynamic` | Checked surface serialization; named static lowering; primitive dynamic-source reconstruction; executable closed dynamic compilation retains branch histories and conditional output layouts; static wire bounds and distinct controls are proved; recursive named controls retain scratch/guard metadata and exact phase-domain certificates. |

`Program.denote_lower` has a direct resource-routing denotation on its right-hand side.
`Program.lower_toDB` proves equality of the actual first-order lowering; thus its semantic
corollary is supported by a structural translation theorem. Oracle correctness likewise has
both an executable clean-workspace theorem and a matrix-denotation bridge. These results are
substantive connections, rather than correctness of a separately specified evaluator alone.

### Findings incorporated during review

1. **Output routing must survive export.** A terminal structural swap emits no physical gate.
   Returning only text lost its logical output order. `Exported.outputPorts` now retains this
   order, and `swap_outputPorts` checks the reversed interface. Consumers must use that interface.
2. **Clean scratch must be internal to the oracle interface.** The initial compiler circuit
   exposed all workspace wires. `BoolExpr.oracleCircuit` now assembles preparation, execution
   and assertions; `oracleCircuit_denote` and `oracleCircuit_valid` prove its external contract.
3. **Truth-table permutations alone do not establish gate synthesis.** The local `Reversible`
   representation and `BoolExpr.physical_correct`/`physicalCircuit_equiv` connect explicit routed
   NOT/CNOT/Toffoli syntax to the earlier network semantics.
4. **The source-symmetry claim needs a control restriction.** The admitted source fact
   `Symmetric.v:symmetric_gate_noop_source` allows a target to control a source update around
   an intervening target change. A feedback CNOT, target X, and feedback CNOT changes the source.
   `QWIRETests.SourceSymmetry.unrestricted_conjugation_changes_source` checks the finite
   counterexample, and `badCleanup_invalid` checks its actual safe/asserted circuit denotations.
   The replacement `SourceAction` restriction requires the conjugating source action to be
   independent of targets; its source-preservation and cleanup results are proved.

### Remaining parity and evidence boundaries

- This is a Lean reimplementation with explicit responsibility-level correspondence. There is
  no executable translation from the pinned Coq syntax, no cross-assistant semantic-equivalence
  theorem, and no claim that every source lemma or Ltac utility has a matching Lean declaration.
- Intrinsically typed dense live contexts and bounded variables replace the source's sparse
  optional contexts and extrinsic typing derivations. `Box.rename` proves equivalence of the
  concrete chosen input instantiation; it does not postulate naturality of arbitrary host
  functions on all possible patterns. The `.embed` frontend constructor is an explicit typed
  core escape, and is not a reconstruction of source HOAS syntax.
- Source symmetry is mathematically repaired, not a verbatim port of the original predicate or
  its admitted proof chain. An automatic procedure deriving a symmetry certificate for arbitrary
  circuits is not supplied.
- General `Network.toCircuit` remains an abstract permutation realization. Physical synthesis
  claims must use the explicit `Reversible`/`physicalCircuit` interfaces and their correspondence
  theorems. Logical gate counts do not establish depth, connectivity, native decomposition,
  hardware cost, or equality with the historical source's allocation strategy.
- QASM has distinct source/core correspondence and target-execution obligations.
  `Serializable.correct` connects a static input circuit to its named elaboration;
  `Dynamic.Checked.denote` connects a reconstructed dynamic source to its core circuit.
  Neither is a theorem about execution of the printed QASM text. Dynamic export accepts closed
  serializable circuits, implements assertions by safe discard, retains conditional output
  layouts and bounds whole-register guard expansion by an explicit budget. Opaque matrix gates
  require named metadata, rather than automatic recovery of gate decompositions or arbitrary
  real expressions. Rendering checks local syntax, not complete declaration/scope typing or a
  parser round trip. Static external input states, final port permutations and dynamic output
  guards must be interpreted through the returned interface records.
- Named phase constructors require closed expressions with domain certificates, so totalized Lean division/logarithm do not silently permit undefined external parameters. Raw surface expressions still represent syntax independently of such a semantic certificate.
- Example claims are the theorem statements actually present. In particular `Examples/QFT`
  builds the recursive gate network and proves typing/physicality; it does not yet prove equality
  to the discrete Fourier matrix or to the historical prototype with omitted early rotations. Deutsch–Jozsa supplies a typed network and resource contracts, not a decision theorem for arbitrary supplied oracles. Original example variants and historical optimization lemmas
  require individual correspondence work.
- Final whole-project build and transitive axiom-audit results belong to `docs/history/ValidationStages.md`.
  Targeted builds during development do not substitute for that final check. The historical Coq
  project was inspected as source; its proof gaps are not imported as Lean axioms.

## Initial SQIR / VOQC work-package review (2026-11-21)

The initial work packages at LeanQWIRE commit `414bf114` were reviewed against the selected responsibilities in
[`inQWIRE/SQIR@134fb942265091baa3e3972f78f72da41827351f`](https://github.com/inQWIRE/SQIR/tree/134fb942265091baa3e3972f78f72da41827351f).

| Connection inspected | Evidence |
| --- | --- |
| A local gate acts at the selected register coordinate | `Matrix.unitaryAt` splits that coordinate from the rest, tensors with identity, and transports back. Its entry formula and update-sum action expose the actual matrix, with a generic finite alphabet. |
| CNOT forwards basis vectors with the intended control and target | `Register.cnot` updates only the target; `Matrix.unitaryPerm` selects the inverse row. Independent three-position tests check the explicit expected basis assignment and matrix entry for a nonadjacent CNOT. |
| Matrix semantics retains coherence, gate signs and execution order | Tests transport an imaginary off-diagonal matrix unit, check Hadamard's negative normalized entry, and distinguish X-then-Z from Z-then-X by amplitudes -1 and +1. |
| Generic optimizer assumptions are discharged for actual gates | `cancel_matrix` instantiates `optimize_product` with `Gate.matrix`, proved primitive involutions, and `Gate.matrix_commute`. The public theorem leaves no commutation or semantic-preservation assumption for callers. |
| Optimizer output is executable and respects interference barriers | Kernel reduction checks separated/interleaved/cascading cancellations, overlapping blockers, reversed CNOT operands, and a twelve-gate network reducing to identity. A raw input is checked before any cancellation, so malformed pairs cannot disappear before validation. |
| Global audit includes every new implementation and regression package | `ProjectTests/Axioms.lean` imports all three test aggregates and checks implementation, test and staging module prefixes. This stage's results are recorded under [Primary checks](ValidationStages.md#primary-checks). |

No semantic correctness issue remained in that review. Its result was a checked H/X/Z/CNOT
fixed-register fragment and a conservative disjoint-support cancellation pass, with precise
coverage boundaries in the implementation READMEs and `docs/References.md`. This review does not expand
those boundaries to complete SQIR/VOQC parity or a Coq-to-Lean equivalence theorem.

## Unitary and GateCancellation completion review (2026-11-22)

The [completion checklist](UnitaryGateCancellation.md) for this increment was reviewed against actual code,
source responsibility and the final public/default import graph.

| Connection inspected | Evidence at this stage |
| --- | --- |
| Non-involutory phases have genuine adjoints | Rational phase addition, periodic normalization and inverse; T²=S rather than identity; X–S–X retains its explicit global phase. The old blanket involution assumption is absent from the full pass. |
| Full real U3 convention and controlled phase are retained | U3 entries and inverse match source angles. The six native CU factors include the leading control-phase correction, with exact matrix equality for all real parameters. |
| Controlled programs are connected to actual native instructions | `NativeGate` has only U3 and CNOT leaves. `UnitaryProgram.lower_correct` proves exact whole-program lowering, including parallel coordinate injections, permutations and nested controls. A concrete nested fixture verifies 21 emitted gates and their operand sequence. |
| Existing same-width fresh control is supplied | `NativeCircuit.controlAt` and `UnitaryProgram.controlAt` use an explicit existing `Fin n` coordinate absent from the native body. Actual CU/Toffoli emission is proved to be identity on false-control rows and the body operator on true-control rows. A nonleading control/spectator fixture checks 27 emitted gates. |
| Native Toffoli preserves phase and spectators | The exact fifteen instructions realize the full basis permutation on arbitrary registers. Independent tests use nonadjacent reordered controls and imaginary off-diagonal coherence. |
| Every GateCancellation family reaches the runnable pass | Nine literal and nine gapped optimizer-output tests, plus guard/feedback blockers, exercise the default deterministic pass. `SourceMove.correct` discharges all nine exact interleaved equations; no unproved commutation assumption remains at its public API. |
| Transformation-specific invariants are stated correctly | Full phase fusion preserves exact matrices/channels, gate-count bounds and directed CNOT constraints. Only the separate inverse-cancellation baseline claims output-sublist preservation. |
| Every source and regression module is audited | Both public and test aggregates are imported explicitly by `ProjectTests/Axioms.lean`; static import-graph checking reports no orphan project module. Final counts and independent amplitude checks are in `docs/history/ValidationStages.md`. |

Review found no remaining mathematical capability gap in this completion scope. The final
whole-project build and axiom audit passed. Exact real-angle synthesis remains a mathematical
noncomputable function; floating-point extraction, measurement/general programs, other optimizer
passes, hardware mapping and algorithm libraries remain separately identified work packages.
The correspondence is capability-level and does not claim identical source traversal output,
every helper lemma by name, or machine-checked equivalence to Coq.

## Remaining SQIR core completion review (2026-11-22)

The [eight-file ledger](../../SQIR/docs/SourceMap.md) limits this review to the pinned upstream
`SQIR/` directory. Its source definitions were inspected alongside the actual Lean syntax,
operators, emitted instructions and imported tests.

| Connection inspected | Evidence and outcome |
| --- | --- |
| General commands use the source measurement convention | `Program.measure q t f` selects `t` for true and `f` for false, with unnormalized full-register projector branches. The bounded-loop zero cutoff is skip. Unequal branch-weight and coherent-spectator tests exercise the convention. |
| Density and pure-branch semantics describe the same paths | The inductive nonzero-projection guard is equivalent to the source nonzero Euclidean-norm guard. `Program.outcomes` enumerates paths with duplicates; its exact density sum equals `Program.denote`. A reset fixture yields the same vector twice and density weight two. |
| All-real phase equivalence is available beyond rational gates | Review initially found this interface missing. `ProgramPhaseEquivalence` now provides unit-scalar witnesses, equivalence, sequence/context laws and the arbitrary-matrix channel bridge, plus real Rz equations. Coherent control is correctly excluded from phase congruence, with a counterexample regression. |
| Freshness survives the actual structured adjoint | Review initially found the high-level composition interface missing. `ProgramOperations` now proves equality of native operand support through nested dagger and exact same-width control/inverse/repetition laws. Tests include parallel, renaming and an inner coherent control. |
| Optimized higher gates retain their phases | C3X and C4X have exact complete-register permutation contracts. RC3X has its explicit input-relative phase, including negative and imaginary branches; it is not identified with C3X. C3SQRTX realizes the source phase-sensitive square root, with the native 31/18/55/105 instruction counts retained. |
| Extraction names have independent intended quantum actions | `ExtractionSemantics.intendedAppMatrix` uses elementary local operators, controlled operators, diagonals and basis permutations for all fourteen names. Its theorem connects actual native expansion to that separate specification, including the whole checked composition tree. |
| Native control fuel cannot silently drop behavior | Zero or insufficient explicit fuel returns failure. The default checked wrapper computes sufficient depth and is proved successful with a valid fresh control, with exact enabled/disabled amplitude blocks. Raw checks precede all transforms. |
| Actual parallel repetition equals a tensor power | Review initially found only a typing/literal-list theorem. `ExtractionParallelTensor` now proves the actual generated list equals an independent transported tensor product, with an entry-product formula and physical H specialization for every register width. |
| External symbolic operand maps reach the proved semantics | `ExtractionMap` preserves source gate names and real parameters, commutes with lossless checking and realizes exactly the native instructionwise operand map. Raw permutation denotation is proved to be matrix transport, rather than only a well-typing claim. |
| External checking exercises actual native definitions | The independent checker reflects actual Lean instruction lists and compares complete complex amplitudes against independent elementary gate specifications. It covers all thirteen decomposition families, spectators and reordered positions. |

These fixes close the material capability gaps found in the eight-file scope. Internal
natural-index padding, source traversal fuel, helper lemma names, OCaml extraction packaging
and cross-assistant equivalence remain subject to the explicit representation boundaries in
the ledger. Final whole-project build and axiom-audit evidence is recorded in `docs/history/ValidationStages.md`.

## Remaining VOQC completion review (2026-11-22)

Independent reviews inspected all [23 pinned Coq source files](../../VOQC/docs/SourceMap.md) against actual
Lean transforms, intended operators and their public contracts. Ready capabilities were checked
through targeted builds before the default whole-project build.

| Review responsibility | Result |
| --- | --- |
| Executed optimizer rules and phase handling | Actual finite X frames, all Hadamard families and dnpm, affine-parity/cone merging, generic U3 merging/simplification and Nam/light/LCR composition (LCR iteration counts ≥ 2) are present. Exact equality versus a witnessed scalar is preserved; no coherent-control phase congruence is assumed. |
| Native synthesis and Boolean compilation | Full/IBM/RzQ conversions and eager Boolean compilation reach actual instruction lists. Euler synthesis emits real U3 parameters, including singular cases. H-free phase factorization supplies a specification independent of the merge traversal. |
| Measured optimization | Known-bit assumptions are explicit selected-channel equations. Only the whole-program measurement pass obtains them unconditionally. True-first branches, equal/disagreeing branch knowledge and spectator coherences are retained; phase removal respects every intervening reference blocker. |
| Mapping and validation | Actual path SWAPs, cleanup and directed decompositions preserve explicit input/output layout frames. The validator independently removes SWAPs and compares through disjoint reorderings. Raw malformed inputs fail before transformation. |
| Missing totality interfaces found during review | Conditional mapping soundness and examples were insufficient for the connected-graph claim. New decomposition/routing/Main totality modules prove actual success on connected graphs, including all four standard topologies and arbitrary-real fallback workflows. |
| Missing cross-width interface found during review | Generic actual native operand-map/tensor laws, lossless widening and cast success now connect smaller Full inputs to actual larger physical outputs with identity spectators and layout frames. |
| Invalid source conversion assumption | The source itself warns that its universal exact real-to-rational postulate is mathematically invalid. The Lean implementation proves impossibility and replaces it with an explicit accepted domain and a sound total all-real IBM fallback. No such axiom is trusted. |

No remaining material semantic defect or capability gap was found within the documented scope
after these fixes. Source callback/tie-order adaptations, exact-real noncomputability and external
packaging boundaries are centralized in the ledger. The final seven-target build and transitive
axiom audit passed; counts and independent actual-output checks belong to `docs/history/ValidationStages.md`.

## SQIR algorithm and QEC example increment (2026-11-22)

The [example ledger](../../SQIR/Examples/docs/SourceMap.md) fixes this increment to GHZ, Deutsch,
Bernstein–Vazirani and the three-qubit bit/phase-flip codes. Independent review followed
actual instruction definitions through their matrix semantics and emitted native lists.

| Responsibility | Review outcome |
| --- | --- |
| GHZ | Actual adjacent-CNOT source cascade; arbitrary prefix and ambient width, zero spectators, exact state and linear gate count. |
| Deutsch | Complete reversible-oracle action, four concrete oracle words, exact signed amplitudes and probability-one answer. |
| Bernstein–Vazirani | Complete basis phase-oracle contract, actual tensor-H layers and concrete Z-word oracle; arbitrary-width exact hidden-string state, including width zero. |
| Three-qubit recovery | Literal five-wire source syndrome circuit; exact fifteen-gate Toffoli decompositions; supported errors, arbitrary complex amplitudes and explicit syndrome order. |
| Phase-flip recovery | Actual H/Z instructions reduce to the matching bit-flip workflow as an exact complete-register matrix equality. |
| Density and lowering | Both codes reach actual native instruction correctness and restore every logical matrix after tracing all four ancillas. |
| Error boundary | An actual double-bit-flip regression proves the resulting logical X. |

No material defect remained within these first-increment contracts. Source syndrome-vector
helpers can be recovered by linear extension from the syndrome-basis API; explicit source
`|+>`/`|->` intermediate formulas are represented through the physical basis-change operator.
Neither helper-name parity nor cross-assistant equivalence is claimed. Final build, axiom
audit and independent numerical results are recorded in [Validation.md](ValidationStages.md).

## Remaining non-Shor SQIR examples (2026-11-22)

Independent source-responsibility review covered all remaining rows in [SQIRExamples.md](../../SQIR/Examples/docs/SourceMap.md).

| Reviewed connection | Outcome |
| --- | --- |
| Deutsch–Jozsa | Actual standard/inductive oracle contracts, counted truth table, target-placement transport and nonpromise biased example; complete probability formula. |
| Teleportation and superdense coding | Source instruction order, physical measured/reset programs, density/ND correspondence and all branch weights; complete arbitrary-matrix density contract. |
| Nine-qubit code | Actual encoder and decoder with decomposed CCX; arbitrary same-block phase words, one X per block, arbitrary local matrix Pauli expansion, proved unitary syndrome normalization, actual logical measurement trace and partial trace. |
| QFT and QPE | Exact physical controlled-phase Fourier kernel, actual reversal operands and inverse; synthesized controlled powers, eigenvector promise and arbitrary-phase semantics, finite-binary success and source's weak variable-power equivalence. |
| Grover | Actual I-2uu† reflection and (-1)^i global sign; normalized good/bad subspaces, canonical angle; padded Boolean-oracle preparation/kickback, clean scratch and the unpostselected ancillary marginal. |
| Simon and Wiesner | Full source sampling/mismatch distributions under explicit promises; concrete Simon CNOT instances and actual measured Wiesner program. |

Review rejected a provisional QFT reversal using chosen transposition endpoints. Replacing it
with a deterministic coordinate-elimination SWAP generator made actual native operands evaluable;
width-three/four literal-list regressions and full numerical Fourier checks now verify it.
The source Grover negative-reflection convention is preserved exactly, rather than silently
discarding its iteration-dependent global sign. No material source-scope gap remained after
these fixes. Shor, its general-phase probability bounds and external extraction remain separate.

## VQO Fourier arithmetic (2026-11-24)

The pinned `RZArith.v` contains 107 definition/fixpoint/inductive items and 115 source lemmas
at `inQWIRE/VQO@e57d3fcbe91265285cd6f75f03706f0366fe7bd2`. Review mapped its source responsibilities.
The [current Fourier guide](../../VQO/docs/contracts/FourierArithmetic.md) owns detailed correspondence
and restrictions; extraction metadata is adapted to explicit checked finite schemas/layouts.

The main source proofs are represented by whole-state finite-word arithmetic, explicit endian
bridges, signed comparison bounds, modular flag cleanup and inverse-based product transfer.
The implementation uses actual Fourier instructions and native compilation. Literal raw and
bounded proof-oriented constructors have checked correspondence rather than unrelated recipes.
Executable source typing has both soundness and completeness proofs.

The late source definitions exposed several issues: missing Fourier transforms in `flt_mult`,
Phi controls in the full comparator and remainder copy, a complement subtractor computing
`M-x-1`, fixed-product cleanup reversing an input, an accepted quotient-headroom counterexample,
and incompatible swap/allocation bounds. These were retained, documented and checked, rather
than repaired under an unchanged source-equivalence claim. Partial-QFT `b` means retained
prefix length; finite checks supply no analytic approximation bound. Universal and tested-only
properties remain separate in the [coverage contract](../../VQO/docs/contracts/FourierArithmetic.md#arithmetic-guarantees).

Independent review found no remaining mathematical blockers after the explicit source
dispositions and documentation corrections. Build, audit and native-check results are recorded
in [Validation stages](ValidationStages.md#2026-11-24-vqo-fourier-arithmetic).

## VQO imperative and oracle mainline (2026-11-24)

Source responsibility review covered `OQIMP.v`, `OracleExample.v`, `Testing.v`,
`ArithTesting.v` and `ExtrOQASM.v` at `inQWIRE/VQO@e57d3fcbe91265285cd6f75f03706f0366fe7bd2`.
The [current guide](../../VQO/docs/contracts/ImperativeCompilation.md) owns the responsibility map and
literal/refinement distinctions. PQASM remains outside this milestone.

The implementation preserves source finite stores, C/Q types, expression/program forms,
partial evaluation, history semantics and both arithmetic compiler flags. The literal
interpreter is proved sound for the independent statement/loop/program relations. Actual
classical source circuits are connected to the existing verified ripple backend before
arithmetic or condition theorems are used. The source condition/unary proof responsibilities
are represented by explicit branch-specific contracts and genuine native lifting; no complete
OQIMP compiler theorem existed upstream or is inferred from these results.

Independent review identified binary-operand and global-tag semantic defects, discarded
function bodies, ignored call arguments/returns, frozen loop indices, allocation mismatch,
numeric alias-precheck failure, product/division routing errors, swapped conditional scratch
arguments and rotation-direction divergence. Oracle review additionally identified invalid
quarter-round/collision environments and incomplete DMC/DMQ schemas. These are exposed as
literal behavior, counterexamples or checked failures. Explicit executable assembly wrappers
repair body retention, coherent allocation and global initialization without silently changing
the statement compiler.

Source examples are represented directly, including all source constants and an explicit
π/4 parameter. The source initializer's eight initial words are SHA-224 data despite its
SHA-256 name. Checked compilation exposes original silent SKIP fallbacks as failures.
Independent actual-output checks cover finite native examples and full-word compiled classical
ChaCha execution; they do not establish Taylor error bounds or cryptographic security.

Review corrections included exact SHA constant extraction and correct threading of the
source function-history result. Final literal/executable documentation and actual selector
connections were independently checked. Build/audit/numerical results are recorded in
[Validation stages](ValidationStages.md#2026-11-24-vqo-imperative-and-oracle-mainline).

## VQO PQASM extension (2026-11-24)

Reviewed all active definitions and rules in `PQASM.v` at
`inQWIRE/VQO@e57d3fcbe91265285cd6f75f03706f0366fe7bd2`: syntax, inverse, symbolic semantics,
typing, well-formedness and the three constructions. The file contains no correctness lemmas.
The [current PQASM guide](../../VQO/docs/contracts/PQASM.md) owns the correspondence and proof contracts.

The source extends modes by an inclusive Had prefix. H advances that prefix in ascending order,
whereas the half K-graph recipe descends. The full approximate-QFT recipe can use a control in
a Had register, which the inherited OQASM whole-register rule rejects despite the control's
particular value remaining Nor. Positive cutoffs also omit initial Hadamards. These behaviors
and the syntax-sensitive standalone Had RZ/RRZ rules are retained and regression-tested.

The source H operation discards general Phi relative phases, so its symbolic inverse is not
valid on every source value. The native bridge explicitly checks Nor or exact Hadamard-image
inputs. Separate local readiness certificates support the source recipes without silently
broadening their literal typing rules. Typed state invariants derive readiness internally;
the native correctness theorem has no assumed body-correctness premise. Actual emitted native
adjoints recover certified forward inputs, while separately compiled source inverses require
their own execution-domain check.

Independent reviews checked the native contracts, source-only typing bridge, recipe ASTs,
cutoff/endian conventions and independent numerical kernels. The initial VQO implementation
now includes its final source group; existing arithmetic, imperative, approximation and
cryptographic proof boundaries remain explicit. Results are recorded in
[Validation stages](ValidationStages.md#2026-11-24-vqo-pqasm-extension).
