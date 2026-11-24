# Shor execution contracts

These contracts connect computable exact-angle native plans, typed OpenQASM export and checked
external measurement receipts to the constructed Lean distribution. They also state the
remaining execution assumptions. Use [validation](../Validation.md#export-and-receipt-procedures)
for commands, inputs and outputs; the [source map](../SourceMap.md) owns source correspondence.

## Exact-angle plan and assembly

`ExtrShor/*` generates a computable rational-times-pi U3/CNOT list with exact realization equal
to the constructed circuit and equality of its complete Born/grid laws. No real-number
reflection is used in code generation. Angles are exact signed integer numerator/positive
denominator coefficients of pi; generation performs no decimal approximation.

The adapter reuses `QWIRE.QASM.Syntax` and its checked printer. Typed gate encoding has a
proved inverse (`Assembly.decode_encode_gate/circuit`), preserving every angle and operand.
Estimator quantum wire `q[i]` is measured into classical `c[m-1-i]`; the ordinary little-endian
classical register integer therefore equals the proved BE `QFT.value`. Scratch is neither
measured for acceptance nor postselected.

Canonical declarations are in [ExecutablePlan.lean](../../ExtrShor/ExecutablePlan.lean),
[SymbolicNative.lean](../../ExtrShor/SymbolicNative.lean),
[SymbolicQPE.lean](../../ExtrShor/SymbolicQPE.lean) and [QASM.lean](../../ExtrShor/QASM.lean).
`SymbolicQPE` reuses the actual Fourier/QPE leaves in `SQIR/Examples/QPE/`.

## Checked receipts

[Main/Execution.lean](../../Main/Execution.lean) proves `receipt_process_law`, mapping raw
receipts through the checker to `classicalBody`, and `receipt_retry_law` for independent
first-success retries. `Algorithm.receipt_law` in [Main/Algorithm.lean](../../Main/Algorithm.lean)
specializes this equality to the constructed body distribution. `Execution.process` rejects invalid bases and out-of-range
measurements and runs the same Lean factor consumer used by the success proof, including the
source-sized continued-fraction budget. `runMeasured` returns the first checked factor.
`Execution.process_sound` and `runMeasured_sound` give input-independent checked-output
soundness: incorrect supplied receipts cannot make the interface report a false proper factor.
This is stronger than the `N>1` premise of the [constructed body's output-soundness theorem](../Contracts.md#constructed-factoring-body).

Factor soundness holds at every precision. Export and receipt processing must use matching
precision; the default uses the computed width in the success theorem. Fixed bases and
precision overrides are debugging/experiment modes. The success lower bound uses fresh uniform
bases and default precision. A noncoprime valid base yields a checked classical gcd factor
instead of a quantum job; backend-reported factors are ignored.

## Correspondence and execution boundary

The execution model uses fresh independent discrete samples. This is a maintained counterpart
to the source's uniform-real entropy/remainder implementation, with complete receipt/body law
proved; seed-by-seed identity with the Coq real sampler is not asserted. The PMF interface
models the same sequential base/outcome distribution shape. Equivalence to the real-entropy
implementation would be a separate representation theorem.

External OpenQASM parsing, hardware/simulator Born conformance, randomness, noise and
floating-point realization remain execution assumptions. The source extraction README also
leaves these external components unverified. Incorrect receipts can reduce success frequency
but cannot make the checked interface report a false factor. No physical-noise theorem is
claimed, and automatic prime/even/prime-power preprocessing is outside the source theorem.

The default sparse backend simulates actual native gates for small experiments and marginalizes
over every data/workspace result. It substitutes no modular gate, computes no order, and
postselects no clean-workspace event. Its floating arithmetic and OS randomness remain external
assumptions. The [independent amplitude checker](../Validation.md#native-circuit-and-qasm-checks)
is finite numerical evidence; it does not extend the exact Lean theorem's domain or certify
an external backend.

[Execution regressions](../../../../Tests/SQIR/Shor/docs/Coverage.md#resources-and-execution)
cover typed assembly, rejected receipts and the final checked consumer.
