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

`Tests.VQO.RZArith` checks big/little-endian arithmetic, wraparound, partial constant loops,
borrow, dirty local phases and spectators, variable controls, signed comparison, modular
flag cleanup and half-multiplier accumulation. It instantiates the universal
numeric and exact native theorems on noncanonical layouts. The OQASM mode-checker suite checks
sound/complete acceptance and distinct freshness, neutrality, mode and bound failures.

Late-family regressions preserve the literal source behavior, including the complement
subtractor's off-by-one result, the fixed-point multiplier's changed input, the accepted
wrong-quotient example and rejected Phi controls, bad swaps and inconsistent allocations.
These cases are explained in the [Fourier source guide](FourierArithmetic.md#literal-source-issues).

## Independent actual-native check

From the repository root:

```sh
lake env lean --run scripts/vqo/ExportFixtures.lean /tmp/vqo-fixtures.json
python -B -m scripts.vqo.check_fixtures /tmp/vqo-fixtures.json
lake env lean --run scripts/vqo/ExportRZFixtures.lean /tmp/vqo-rz-fixtures.json
python -B -m scripts.vqo.check_rz_fixtures /tmp/vqo-rz-fixtures.json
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

The Fourier exporter uses checked literal recipes and their actual emitted U3/CNOT lists.
Its independent reference uses Python integers, without taking expected values from the Lean
source evaluator. Every sample includes nonzero scalar phases, a coherent Phi spectator and
a reversed physical placement. Comparisons retain the complete output vector and workwires.
Main/alternative modular arithmetic, dirty product accumulators, source fixed-point behavior,
signed-payload divmod and retained-prefix arithmetic are covered. The wrong-quotient fixture
deliberately checks the recorded literal counterexample, rather than validating division.
Source bounds/mode rejection cases are recorded separately. Polarity, global-phase and
spectator-phase fault injections must all be detected. CI runs both VQO exporters/checkers.

These numerical checks supplement the declared exact proofs. They do not promote a tested
whole-product or quotient property to a universal theorem. The [coverage contract](Coverage.md)
is authoritative for guarantee levels, source adaptations and remaining VQO groups.

The [dated validation snapshot](../../docs/history/ValidationStages.md#2026-11-24-vqo-oqasm-and-classical-arithmetic)
records the initial milestone's build, audit and independent-check results.
The [Fourier milestone snapshot](../../docs/history/ValidationStages.md#2026-11-24-vqo-fourier-arithmetic)
records the subsequent arithmetic proofs, source counterexamples and native checks.
