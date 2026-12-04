# Applications and source-scale checks

These clients instantiate the certified interfaces on actual SQIR circuits and measured
programs. Circuit and error definitions follow the pinned source map, with explicit bridges
where existing project circuits use a different decomposition or parallel grouping.

## Closed application theorems

Graph-state clients include the signed CZ Pauli rules and concrete graph preparations with
spectator wires. `graphCircuit_forward` proves the exact reference-executor
result for arbitrary width and arbitrary edge lists. Repeated and reversed edges are counted
modulo two; every spectator remains in the complete returned word. The prefix variant also
supports continuing from an already processed edge list. These are execution equalities,
including phase, rather than only conditional semantic transport. Toffoli clients retain the
exact additive images of its six Pauli generators
and connect the supported source decomposition to the existing actual native Toffoli circuit.

Shor9 and Steane7 encoder clients cover logical Z and X inputs, the computed generator rows
and the conventional source code specifications. The Shor circuit is connected to the existing
SQIR encoder rather than assigned a second unrelated matrix semantics.
Exact matrix bridges also connect the literal source Shor and Toffoli gate orders to the
reused circuits; their source-order triples follow from the same checked generator images.

The four- and seven-wire separability clients prove actual circuit triples to the source local
constraint families on their wire partitions. Checked independence, commutation, real signs
and full local rank also give actual product-vector decompositions, including interleaved wires.

The measured Steane7 corpus follows the eight source basis/error pairs: logical Z with Id,
Z₀, X₁ or Y₂, and logical X with Z₃, X₄, Y₅ or Y₆. Programs include encoding, six syndrome
measurements, ancilla reset and classical X/Z correction. Closed `MTriple` certificates retain
all unnormalized outcomes, including zero branches. These are the specified source cases;
they do not assert correction of arbitrary noise or circuit-level fault tolerance.
The two shared encoder snapshots contain literal complete row data and are kernel checked
against the actual encoder. Source cases reuse these execution equalities while retaining
the original postcondition check; their original whole-program Boolean certificate
statements and `MTriple` conclusions remain the public guarantees.

## Benchmark interpretation

The source benchmark families exercise larger GHZ preparation, repeated T gates, parallel
T gates on an all-X word and complete-graph workloads. The runner forces actual symbolic
output and checks the specified exact values, counts and word support. Timings are measured
execution evidence, with no claim of reproducing Coq timings or polynomial complexity.

Generic successful-computation soundness, closed application certificates, closed benchmark
existence theorems and runtime checks are distinct evidence. In particular, a runtime Boolean
check alone is not a kernel proof of a fully reduced expected output. The definitions and
theorem statements specify which guarantee each benchmark provides.

GHZ and both T benchmark families have universal successful-output existence theorems,
matching the source placeholder goals. The two graph families instead have closed triples to
their explicit graph-generator postconditions at every source size. The original Boolean
`generatorCheck` conclusions now follow from the universal exact execution theorem instead
of repeating a full evaluator reduction for each concrete register coordinate. The runtime
benchmark still executes the implementation and checks the actual phase/word data.

For commands and current result interpretation see [validation](../Validation.md). Counts and
timings come from the current runner output rather than a manually maintained benchmark table.
