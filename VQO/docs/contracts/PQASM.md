# PQASM extension

This contract covers literal Had-prefix typing, physical H execution domains and actual native correctness.

Reference: `PQASM.v` in the [pinned source map](../SourceMap.md#pqasm-responsibilities).
Public import: `VQO.PQASM`. The pinned source defines the extension and three constructions;
it contains no correctness lemmas. The Lean implementation adds the proof contracts below.

Natural-operand recipes elaborate through `Raw.Expr.elaborate`. Bounds failure is `none`;
nontrivial operands are never clamped or silently dropped. The source's dummy-wire SKIP is an
empty identity, as in the existing OQASM adapter.

## Source typing and invariants

`Mode.had b` describes an inclusive Phi prefix `0..b`, with Nor values after it. The first H
requires offset zero, and later H instructions require exactly the next prefix offset.
`State.Invariant` combines this per-coordinate mode condition with actual Boolean-word Fourier
consistency on whole Phi registers. `Typed.eval_invariant` and `Typed.output_wellFormed` prove
preservation, including embedded QFT/RQFT, rotations, controlled instructions and spectators.

The lifted OQASM rules retain their whole-register conditions. A control in a Had register
is rejected even if its particular offset lies in the Nor tail. RZ/RRZ in a Had register are
permitted only by the separate standalone PQASM rules: embedding a larger OQASM sequence does
not recursively apply those rules. `Expr.inferMode_eq_some_iff` and `inferMode_eq_none_iff`
connect both acceptance and rejection to this precise typing relation.

These restrictions reject several literal examples. The two-qubit full `appx_QFT` reaches a
Had-register control, positive cutoffs may omit the required initial H at zero, and
`half_k_graph` of width greater than one starts at the highest offset. Their ASTs and these
source rejections are preserved. A separate local execution check supports such examples when
their actual input values meet the physical semantic conditions.

## Native lowering and execution domain

`Compiler.compile` threads the actual OQASM layout and emits rational-angle U3/CNOT gates.
H is the genuine native Hadamard, using the existing Physlib matrix identity. Its proof is
`OQASM/Hadamard`, reusing the existing product-state local-transition bridge and `Qubit.H_sq`.

`PQASM.Ready` embeds the [OQASM local execution certificate](OQASM.md#local-execution-certificates)
and adds H on a Nor value or an exact Hadamard image of a Nor value. Sequencing uses actual
symbolic execution. Untouched Phi spectators may have arbitrary relative phases. The finite
`Domain.check_iff` theorems decide exactly these certificates; they do not characterize every
program for which a native circuit could happen to agree with symbolic execution.

`Ready.compile_exists` proves that the ordinary executable compiler returns a circuit.
For any returned circuit, `Ready.compile_correct` proves exact complex-vector equality:

\[
\operatorname{matrix}(\operatorname{compile}(e,L))\,
  \operatorname{denote}(L,s)
=\operatorname{denote}(L_{\rm out},\operatorname{eval}(e,s)).
\]

This retains all scalar phases, workwires and spectators. No premise supplies compiled-body
correctness or a desired intermediate output. `Typed.ready` derives the entire local execution
certificate from literal source typing, `ModeEnv.WellFormed`, `Expr.Precise` and
`State.Invariant`. `Typed.compile_correct` therefore closes the source-to-native theorem
from those source premises alone.

The source H rule converts arbitrary Phi values to Nor by retaining only their leading phase
bit. A physical H cannot implement that rule for arbitrary relative phases. The checked domain
admits only the two exact Hadamard images for this branch and rejects other Phi inputs.
There is no blanket symbolic H² or semantic inverse theorem over all values.
`Ready.compile_dagger_correct` instead proves that the actual emitted native adjoint recovers
every certified forward input. A separately compiled source inverse needs its own domain check.

## Validation and scope

The [validation guide](../Validation.md#pqasm-extension) covers source-rule regressions, exact
native theorem instances and independent actual-circuit checks. The latter use direct Fourier,
phase and H kernels, retaining positive-cutoff behavior and complete complex amplitudes.

Native compilation correctness does not supply a universal approximation-error bound or an
additional graph-state theorem for these examples. The [coverage scope](../SourceMap.md#scope-and-evidence)
defines the initial implementation stage and source-correspondence boundary; the other
capability guides retain their own arithmetic and imperative proof limits.

Canonical interfaces are the [public facade](../../PQASM.lean), [source-to-domain theorem](../../PQASM/SourceSoundness.lean),
[local domain/checker](../../PQASM/Domain.lean) and [native/dagger correctness](../../PQASM/Correctness.lean).
For regressions, use [PQASM tests](../../../Tests/VQO/docs/Coverage.md#pqasm).
