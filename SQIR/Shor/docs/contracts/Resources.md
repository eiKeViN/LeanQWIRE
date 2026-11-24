# Shor resource contracts

These are bounds on actual native/exported instruction lists and allocated quantum wires.
They count every cleanup/control operation; source extraction-gate constants are not reused
as native counts. The [source map](../SourceMap.md) locates `Resource.v` / `ResourceShor.v`
responsibilities; [arithmetic](Arithmetic.md) specifies the circuits being counted.

## Native gate and qubit bounds

Let `n=arithmeticWidth N=Nat.log2(2*N)` and `m=estimatorWidth N=Nat.log2(2*N^2)`.
The actual exported list satisfies

\[
 B(n)=276424n^2+554805n+8,\qquad
 G(m,n)\le 1+15mB(n)+3m^2+4m.
\]

These are conservative native U3/CNOT upper bounds, not estimates of an optimized hardware
implementation. `Modular.symbolicProgram_length_bound` proves the quadratic multiplier bound;
`ResourceBounds.circuit_bound` applies it to every actually emitted controlled power and counts
the Fourier circuit and preparation. The executable JSON also records exact gate counts.

The exact allocated width is `m+4n+8`. `estimatorWidth_le_twice_arithmeticWidth` proves `m≤2n`
for positive N. Thus `default_circuit_bound` is cubic in the arithmetic bit width, and
`default_qubits_bound` bounds allocation by `6n+8`. Classical big-integer planning time is not
silently included in these quantum gate/qubit counts.
`exported_jobs_bound` and `bounded_jobs_bound` sum actual emitted instruction counts over a
sequential schedule, giving at most `t*G(m,n)` for at most t quantum jobs; gcd-skipped jobs can be omitted.

## Declarations and checks

Canonical declarations are in [Resources.lean](../../Resources.lean), the arithmetic
`*Resources.lean` leaves beside their implementations, and
[CompleteResources.lean](../../CompleteResources.lean). The
[regression index](../../../../Tests/SQIR/Shor/docs/Coverage.md#resources-and-execution)
locates resource consumers; [validation](../Validation.md#native-circuit-and-qasm-checks)
checks exported count/budget metadata against the actual lists.
