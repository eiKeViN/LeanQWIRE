# Heisenberg proof and build performance

This run follows TensorLean T9/T10 at `b347726f646e42a8d7f4d9ff075d3091cff0d862`.
It optimizes the Heisenberg prerequisite certificates identified during that acceptance,
then adds compatible project-artifact caching to the two existing manual CI entries.
Toolchain and dependency pins are unchanged. Hosted CI was deliberately left off.
The checked implementation is commit `eb8fb5f8fb75afcc47ace11a6375d2d6a42da498`,
tree `777b3c9f1908d0a7061f3e147eeefb219db6a622`; subsequent changes record evidence and
clarify the per-gate snapshot documentation.

## Changes and preserved guarantees

1. `Clifford.imageFactors` skips identity factors. `CliffordLocal` updates only the one or
   two gate coordinates and the exact finite phase, then materializes the complete row.
   Universal execution equalities preserve the original factor executor's result, rejection,
   spectators and phase. The measured-program fast path uses the local executor, preserving
   the original additive fallback and empty-row support check exactly.
2. Generic graph propagation proves exact returned-row equality for arbitrary width and
   arbitrary edge lists, including repeated/reversed edges and already processed prefixes.
   It implies the original `generatorCheck` Boolean, whose definition is unchanged. All
   eleven source certificate leaves instantiate this theorem, replacing 155 repeated
   private row reductions. Public certificate and triple statements are unchanged.
3. Two literal Steane encoder snapshots are kernel checked once and reused in all eight
   source error cases. The exact execution-prefix bridge retains the original outer merge,
   recovery, classical conditions, branch order, zero witnesses and final postcondition
   check. Original whole-program Boolean and `MTriple` statements remain unchanged.
   The import chain and `Elab.async = false` keep the large leaf computations sequential.
4. Manual CI restores and saves `.lake/build` separately from Mathlib artifacts. Compatibility
   includes the runner platform, pins/build configuration and embedded JS bundle bytes.
   This last boundary is necessary because the pinned `include_str` does not register that
   external input in the Lean module trace. Full/component saves have separate keys;
   compatible restoration never skips selected checks. Saves follow all selected checks.

The current [automation](../../HeisenbergLogic/docs/contracts/Automation.md),
[application](../../HeisenbergLogic/docs/contracts/Applications.md) and
[cache](../Validation.md#project-build-cache) contracts own maintained behavior.

## Measurements and rejected approaches

Linux, pinned Lean 4.36.0, approximately 9.7 GiB visible RAM, dependency artifacts reused.
Wall times include process startup and imports. RSS is the maximum single child/descendant
resident set in KiB, not the sum of concurrently running processes. Different targets and
cache conditions must not be treated as controlled speedup comparisons.

The isolated Clifford driver uses identical imports and fresh single-worker Lean processes.
It checks full phase/word output through kernel reduction and audits the resulting theorem.
Fixed reference/sparse/local ordering can introduce operating-system page-cache effects.
See [the reproducible command](../../HeisenbergLogic/docs/Validation.md#isolated-clifford-proof-resource-measurements)
and [resource data](data/HeisenbergPerformance.json).

| Thirty-wire, five-vertex graph input | Original factor | Sparse factor | Local updater |
| --- | ---: | ---: | ---: |
| Active generator: wall seconds | 13.396 | 7.271 | 5.710 |
| Active generator: maximum child RSS, KiB | 3,303,524 | 2,569,648 | 2,442,260 |
| Spectator generator: wall seconds | 11.582 | 6.119 | 5.852 |
| Spectator generator: maximum child RSS, KiB | 3,281,676 | 2,478,176 | 2,441,588 |

Graph propagation's generic module build passed in 36.274 s with 1,741,788 KiB maximum child
RSS. The eleven-leaf chain plus its new regression passed in 75.937 s with 2,065,124 KiB,
including about 40 s recompiling the unchanged graph example proofs after extracting their
data definitions. Individual certificate leaves took 1.0–2.4 s; the 30-wire leaf took 1.9 s.
The earlier full graph prerequisite took 813.656 s and 7,217,232 KiB; its target and artifact
conditions differed, so this is historical context rather than a controlled timing ratio.

Four Steane `z_id` proof probes used the same imports, current local executor, single-worker
execution and original heartbeat/recursion limits. All proved the original Boolean statement.
These were development-time probes; the two rejected finalizer variants used temporary
APIs that were subsequently removed and cannot be rerun through the current public API.

| Proof strategy | Wall seconds | Maximum child RSS, KiB | Decision |
| --- | ---: | ---: | --- |
| Original monolithic proof | 42.529 | 5,386,688 | Comparison baseline |
| Shared encoder prefix | 29.179 | 5,327,576 | Adopted |
| Quantum-first final check with exact Boolean bridge | 31.421 | 5,534,528 | Not adopted |
| Encoder prefix and quantum-first final check | 39.774 | 5,310,388 | Not adopted |

The prefix probe is about 31% faster on this case, with little RSS change. This excludes
the once-only encoder proof and does not establish the same percentage for every case.
The later complete `z_id` leaf comparison, including its `MTriple`, was more modest:
33.273 s / 5,522,744 KiB for the original proof and 30.437 s / 5,341,912 KiB with the prefix.
Both imported the same finalized `Encoding` module and used the same single-worker/async
settings and original budgets. This one warm pair gives about 8.5% less wall time and 3.3%
less maximum child RSS; the 31% proof-probe result must not be reported as the full-leaf gain.
For reproduction, import `HeisenbergLogic.Applications.SteaneQEC.Encoding`, retain
`maxHeartbeats = 0`, `maxRecDepth = 100000`, `Elab.async = false`, and prove
`certificate false [] = true`. Compare `by decide +kernel` with:

```lean
by
  exact (certificate_eq_afterEncoding false []).trans (by decide +kernel)
```

An earlier attempt froze every recovery stage and composed all checkpoints. Its first
production leaf failed with exit 137 after 89.243 s, reaching 7,879,024 KiB maximum child RSS.
That approach and its unused support code were removed. Shorter computations did not by
themselves produce a cheaper combined proof; only the measured encoder prefix was retained.

No proof budgets were raised. Existing Steane heartbeat/recursion overrides remain local
to their source certificate leaves; new generic execution and encoder proofs use defaults.

## Acceptance

The generated wiring check, serial Steane/graph prerequisites and default `lake build`
passed. The default build completed all 10,324 jobs in 170.300 s, with 2,820,760 KiB maximum
child RSS, after the source certificates had already been built. This is an incremental
acceptance run, not a clean-build timing comparison.

The transitive audit checked 28,321 imported project declarations with only `propext`,
`Classical.choice` and `Quot.sound`. Fresh coverage loaded and selected all 1,080 project
source modules. All 46 project Python regressions passed. Source Clifford regressions include
704 independent additive-reference comparisons; all six isolated resource probes passed
their own kernel checks and axiom audits. All eight Steane leaves and checkpoint regressions
passed; the heaviest retained source leaf reached 5,962,804 KiB maximum child RSS. The
encoder prefix reduces repeated work but leaves substantial recovery/checking pressure.

Actual-output export and independent checks passed: 146 symbolic fixtures (143 accepted,
3 rejected), 12,185 complete operator entries with maximum error `6.67e-16` against tolerance
`1e-9`; 18 exact normalization fixtures; 13 measured programs with 26 ordered branches,
including 9 retained zero branches, and 16 update fixtures. All specified fault injections
were detected. All 31 exact source-scale benchmark output checks passed. These external
finite checks supplement the universal Lean soundness and exact execution theorems.

Changed documentation links/anchors, YAML structure and whitespace checks passed. Independent
static review found no unresolved preservation, import reachability or cache-boundary issues.
Cache key/workflow regressions pass locally; online upload, restore and hit-rate behavior
remain unmeasured because hosted CI was not dispatched.
