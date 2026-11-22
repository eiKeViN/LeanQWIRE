# Independent source and semantic review

Reviewed against inQWIRE/QWIRE revision
[`6cb3e5acdf3cc7351ac839c2339f5124a160cc31`](https://github.com/inQWIRE/QWIRE/tree/6cb3e5acdf3cc7351ac839c2339f5124a160cc31).
The review followed actual circuit construction through lowering and matrix denotation, rather
than treating similarly named Boolean functions or theorem names as implementation parity.

## Checked connections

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

## Findings incorporated during review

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

## Remaining parity and evidence boundaries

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
- Final whole-project build and transitive axiom-audit results belong to `Validation.md`.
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
| Global audit includes every new implementation and regression package | `ProjectTests/Axioms.lean` imports all three test aggregates and checks implementation, test and staging module prefixes. Current results are in `Validation.md`. |

No semantic correctness issue remained in that review. Its result was a checked H/X/Z/CNOT
fixed-register fragment and a conservative disjoint-support cancellation pass, with precise
coverage boundaries in the implementation READMEs and `Sources.md`. This review does not expand
those boundaries to complete SQIR/VOQC parity or a Coq-to-Lean equivalence theorem.

## Unitary and GateCancellation completion review (2026-11-22)

The current [completion checklist](CapabilityCompletion.md) was reviewed against actual code,
source responsibility and the final public/default import graph.

| Connection inspected | Current evidence |
| --- | --- |
| Non-involutory phases have genuine adjoints | Rational phase addition, periodic normalization and inverse; T²=S rather than identity; X–S–X retains its explicit global phase. The old blanket involution assumption is absent from the full pass. |
| Full real U3 convention and controlled phase are retained | U3 entries and inverse match source angles. The six native CU factors include the leading control-phase correction, with exact matrix equality for all real parameters. |
| Controlled programs are connected to actual native instructions | `NativeGate` has only U3 and CNOT leaves. `UnitaryProgram.lower_correct` proves exact whole-program lowering, including parallel coordinate injections, permutations and nested controls. A concrete nested fixture verifies 21 emitted gates and their operand sequence. |
| Existing same-width fresh control is supplied | `NativeCircuit.controlAt` and `UnitaryProgram.controlAt` use an explicit existing `Fin n` coordinate absent from the native body. Actual CU/Toffoli emission is proved to be identity on false-control rows and the body operator on true-control rows. A nonleading control/spectator fixture checks 27 emitted gates. |
| Native Toffoli preserves phase and spectators | The exact fifteen instructions realize the full basis permutation on arbitrary registers. Independent tests use nonadjacent reordered controls and imaginary off-diagonal coherence. |
| Every GateCancellation family reaches the runnable pass | Nine literal and nine gapped optimizer-output tests, plus guard/feedback blockers, exercise the default deterministic pass. `SourceMove.correct` discharges all nine exact interleaved equations; no unproved commutation assumption remains at its public API. |
| Transformation-specific invariants are stated correctly | Full phase fusion preserves exact matrices/channels, gate-count bounds and directed CNOT constraints. Only the separate inverse-cancellation baseline claims output-sublist preservation. |
| Every source and regression module is audited | Both public and test aggregates are imported explicitly by `ProjectTests/Axioms.lean`; static import-graph checking reports no orphan project module. Final counts and independent amplitude checks are in `Validation.md`. |

Review found no remaining mathematical capability gap in this completion scope. The final
whole-project build and axiom audit passed. Exact real-angle synthesis remains a mathematical
noncomputable function; floating-point extraction, measurement/general programs, other optimizer
passes, hardware mapping and algorithm libraries remain separately identified work packages.
The correspondence is capability-level and does not claim identical source traversal output,
every helper lemma by name, or machine-checked equivalence to Coq.
