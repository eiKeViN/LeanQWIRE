# VQO validation

Run the pinned whole-project build and audit coverage checks described in
[Project validation](../../docs/Testing.md). The public source and test aggregates include the
VQO modules, so the ordinary transitive axiom audit checks their declarations.

## Lean regressions

`Tests.VQO.OQASM` checks actual native instruction lists, rejected invalid controls, virtual
layout changes, mixed normal/Fourier states, finite-precision boundaries, complete
`Typed.compile_sound` composition, source inversion and the actual OQASM/RCIR operator bridge.
It includes the 16-gate Fourier adder and separately source-inverted 32-gate exact roundtrip.

`Tests.VQO.CLArith` checks noncontiguous/permuted words, carries and overflow, source strict
comparison polarity, dirty flags/spectators, constant truncation, clean modular arithmetic,
nonunit/unreduced multiply-accumulation, retained doubling flags and division/oracle cleanup.
Generic remainder results cover natural modulus zero and oversized divisors explicitly.

Some concrete Boolean-syntax checks materialize intermediate states in a Vector. The local
executor is proved equal to the actual circuit evaluator; its output is compared with
independently supplied numeric results. No native-decide axiom is used.

## Independent actual-native check

From the repository root:

```sh
lake env lean --run scripts/vqo/ExportFixtures.lean /tmp/vqo-fixtures.json
python -B -m scripts.vqo.check_fixtures /tmp/vqo-fixtures.json
```

The exporter consumes actual implementation outputs, not copied gate recipes. The checker
reuses the existing sparse U3/CNOT interpreter, with independent Python integer specifications
for arithmetic and a separate product-amplitude interpretation for symbolic states. It
compares complete vectors, including scalar phase and every scratch/spectator coordinate.
It does not identify states only up to global phase.

Fixtures cover complete two-bit product operand/dirty-accumulator combinations, three-bit
division inputs with moduli zero through nine, dirty XOR quotient/remainder outputs,
out-of-place and fixed-point products, multiply/add benchmarks, nonunit modular accumulation,
modular doubling, source QFT/RQFT and virtual/control contexts. Fixed-point reference results
respect the source's per-step finite-word truncation, rather than substituting ideal real
multiplication. Numerical tolerance defaults to `1e-8`; the checker independently rejects
excessive pruning. Its JSON summary gives current fixture/input counts and maximum vector error.

These numerical checks supplement the declared exact proofs. They do not promote a tested
whole-product or quotient property to a universal theorem. The [coverage contract](Coverage.md)
is authoritative for guarantee levels, source adaptations and remaining VQO groups.

The [dated validation snapshot](../../docs/history/ValidationStages.md#2026-11-24-vqo-oqasm-and-classical-arithmetic)
records the initial milestone's build, audit and independent-check results.
