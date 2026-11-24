# VQO validation

Use [project validation](../../docs/Testing.md) for the pinned build and transitive axiom/coverage
audit. For selecting Lean regressions, use [test responsibilities](../../Tests/VQO/docs/Coverage.md).
This guide owns the independent actual-output procedures and their interpretation.

## Independent circuit checks

Run the commands below from the repository root. Exporters consume actual implementation
outputs. Python checkers use independent integer, amplitude or matrix references and compare
complete complex vectors, retaining scalar phases and every scratch/spectator coordinate.
States are not identified only up to global phase. Numerical tolerance defaults to `1e-8`;
checkers reject excessive pruning independently and report current counts and maximum errors
in their JSON summaries. Numerical evidence supplements the exact [capability contracts](Coverage.md).

### OQASM and classical arithmetic

```sh
lake env lean --run scripts/vqo/ExportFixtures.lean /tmp/vqo-fixtures.json
python -B -m scripts.vqo.check_fixtures /tmp/vqo-fixtures.json
```

The checker reuses the sparse U3/CNOT interpreter, with independent Python integer specifications
for arithmetic and a separate product-amplitude interpretation for symbolic states. Fixtures
cover complete two-bit product operand/dirty-accumulator combinations, three-bit division
inputs with moduli zero through nine, dirty XOR quotient/remainder outputs, out-of-place and fixed-point products,
multiply/add benchmarks, nonunit modular accumulation, modular doubling, source QFT/RQFT and
virtual/control contexts. Fixed-point references retain per-step finite-word truncation.

### Fourier arithmetic

```sh
lake env lean --run scripts/vqo/ExportRZFixtures.lean /tmp/vqo-rz-fixtures.json
python -B -m scripts.vqo.check_rz_fixtures /tmp/vqo-rz-fixtures.json
```

Checked literal recipes produce the actual U3/CNOT lists. Independent Python integer references
do not take expected values from the Lean source evaluator. Every sample has nonzero scalar
phases, a coherent Phi spectator and reversed physical placement. Coverage includes main and
alternative modular arithmetic, dirty product accumulators, source fixed-point behavior,
signed-payload divmod and retained-prefix arithmetic. The wrong-quotient fixture checks the
recorded literal counterexample; it does not validate division. Bounds/mode rejections are
separate, and polarity, global-phase and spectator-phase fault injections must be detected.
See [literal source issues](FourierArithmetic.md#literal-source-issues) for their contracts.

### Imperative compilation and oracles

```sh
lake env lean --run scripts/vqo/ExportOQIMPFixtures.lean /tmp/oqimp-fixtures.json
python -B -m scripts.vqo.check_oqimp_fixtures /tmp/oqimp-fixtures.json
```

The exporter invokes the actual imperative compiler, checks its raw OQASM output and emits
the native list. Small native samples retain nonzero scalar phases, a coherent spectator,
reversed physical placement and complete workwires. Cases include both arithmetic flags,
dirty targets, constant folding, inverse history, scaled quarter rounds, no-argument
compute/copy/uncompute calls, complete executable programs and division under valid schemas.

Full 32-bit ChaCha checks execute the actual compiled classical X/CU/shift AST on Boolean
arrays for one and ten double rounds. Independent integer arithmetic and RFC 8439
pre-feed-forward vectors, including clean scratch, are compared. These are distinct from
small full-state quantum simulation. All 64 SHA round constants and eight SHA-224 initial
words are checked against exact integer prime roots. Partial results, literal arithmetic
counterexamples and source/bounds/mode rejections are counted separately. Phase, spectator
and arithmetic fault injections must be detected. [Imperative contracts](ImperativeCompilation.md)
state the program refinements and cryptographic/analytic proof boundaries.

### PQASM extension

```sh
lake env lean --run scripts/vqo/ExportPQASMFixtures.lean /tmp/pqasm-fixtures.json
python -B -m scripts.vqo.check_pqasm_fixtures /tmp/pqasm-fixtures.json
```

Actual PQASM native outputs are compared to independent direct Fourier/phase/H kernels,
including positive-cutoff source behavior, partial transforms, separately compiled source
inverses and actual emitted native adjoints. Inputs retain scalar phases, a coherent spectator
and noncanonical placement. Fault injections must be detected. Literal source inference is
reported separately from local-domain acceptance: an inferred mode alone does not establish
an input Fourier-consistency invariant. The [PQASM contract](PQASM.md) specifies the physical
H/inverse domain and source restrictions; finite checks add no analytic approximation bound.

## Automation and recorded results

The [Lean workflow](../../.github/workflows/lean.yml) determines which checks run in CI and
owns their exact CI inputs and assertions. The procedures above can also be run independently.
Dated records are evidence for their recorded revisions, not the current validation status:

- [OQASM and classical arithmetic](../../docs/history/ValidationStages.md#2026-11-24-vqo-oqasm-and-classical-arithmetic)
- [Fourier arithmetic](../../docs/history/ValidationStages.md#2026-11-24-vqo-fourier-arithmetic)
- [Imperative compilation and oracles](../../docs/history/ValidationStages.md#2026-11-24-vqo-imperative-and-oracle-mainline)
- [PQASM](../../docs/history/ValidationStages.md#2026-11-24-vqo-pqasm-extension)
