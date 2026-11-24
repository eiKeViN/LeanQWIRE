# Shor contracts

These contracts describe the constructed factoring body and its relationship to reusable
mathematical interfaces, arithmetic, emitted resources and checked execution. Precise Lean
types and theorem statements remain authoritative. The [source map](SourceMap.md) records
source scope and adaptations separately from the guarantees below.

## Representations and detailed contracts

The arithmetic data register has `n=arithmeticWidth N=Nat.log2(2*N)` bits; the estimator has
`m=estimatorWidth N=Nat.log2(2*N^2)` bits. These are natural floor-logarithms. Internal arithmetic
uses LE coordinates; estimator decoding and the public data interface use explicit BE
coordinates. The full target retains separate, clean trailing workspace.

| Topic | Owning contract and canonical declarations |
| --- | --- |
| Conditional mathematical interfaces | [Mathematics](contracts/Mathematics.md): `Orbit.ImplementsCleanModularMultiply`, orbit/QPE/Born interfaces, executable recovery, `verifiedBody` and its premises. |
| Constructed reversible arithmetic | [Arithmetic](contracts/Arithmetic.md): actual gate action, complete workspace cleanup, endian transport and rejected nonunit multiplication. |
| Quantum resource counts | [Resources](contracts/Resources.md): actual exported U3/CNOT instructions, exact allocation and sequential job bounds. |
| Export, receipts and external execution | [Execution](contracts/Execution.md): exact-angle realization, checked assembly/measurement map, receipt law and external trust boundary. |

## Constructed factoring body

`SQIR.Shor.Algorithm.body N hN` uniformly selects a base in `[1,N)`, takes the immediate
gcd branch when possible, otherwise measures the **generated native gate list on all zeroes**,
and runs the existing executable continued-fraction/modular-validation/factor consumer.
No program, modular-implementation contract, spectrum or probability bound is an input to
`Algorithm.success`.

For `1<N`, `Odd N` and `¬ IsPrimePow N`, it proves

\[
 \Pr[\text{reported factor}]\ge\frac{1}{8(\operatorname{log2}N+1)}.
\]

`Algorithm.retry_failure` bounds failure after `t` fresh independent attempts by
`(1-1/[8(log2 N+1)])^t`. `output_sound` and `retry_output_sound` prove that every supported
reported number is a proper divisor. Output soundness needs `N>1`, without the odd/non-prime-power
success promises. Raw external receipts have the stronger input-independent checked-output
contract in `Execution.process_sound` and `runMeasured_sound`.

`Main/SourceBounds` also proves exact quantitative correspondence to the original Main theorem:
`Algorithm.legacy_success` gives `kappa/[2(log2 N)^4]` with
`kappa=4*exp(-2)/pi^2`, and `legacy_retry_failure` gives the original amplified failure bound.
They follow from the stronger bound above, without importing the source's sharper point-QPE
constant or assuming any new estimate.

## Constructed exact-order recovery

Exact order recovery has a separate contract: `Constructed.orderRecovery_success` proves
probability at least `phi(r)/(4*r)` for `N>1`, `N<2^n`, a coprime base `a<N`,
`r=orderOf(a mod N)` and `r^2<2^m`. At default widths, `orderRecovery_default_success` gives `1/[4(log2 N+1)]` and
`orderRecovery_legacy_success` gives `kappa/(log2 N)^4`. Neither needs an even-order or
minus-one condition. Regressions include the odd order three of two modulo seven and
period one, where successful order recovery need not yield a proper factor.

## Evidence and execution scope

The guarantees above are universal Lean theorems under their stated premises. The conditional
mathematical body takes an actual circuit contract; `Algorithm.success` discharges that
premise with the constructed arithmetic and generated circuit. A successful finite regression
or independent exported-circuit comparison supplies additional evidence for its tested inputs.
Neither kind of evidence asserts Coq/Lean proof-term translation or cross-language equivalence.

The success domain is odd, non-prime-power `N>1`. Automatic prime/even/prime-power preprocessing
is outside the source theorem; the upstream runtime also leaves it open. No unrestricted-input
factoring guarantee or physical-noise theorem is claimed. Fresh independent sampling, source
real-entropy correspondence and unverified backend behavior are stated in the
[execution contract](contracts/Execution.md#correspondence-and-execution-boundary).

Canonical consumers are [Main/Algorithm.lean](../Main/Algorithm.lean),
[Main/SourceBounds.lean](../Main/SourceBounds.lean) and
[OrderFinding/OrderRecovery.lean](../OrderFinding/OrderRecovery.lean).
Find other leaves in the [architecture](Architecture.md); select regressions in
[coverage](../../../Tests/SQIR/Shor/docs/Coverage.md) and run them using
[validation](Validation.md).
