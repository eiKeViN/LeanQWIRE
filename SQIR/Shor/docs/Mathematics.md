# Shor mathematics: representations, consumers and proof interfaces

Reference: `inQWIRE/SQIR@134fb942265091baa3e3972f78f72da41827351f`, the twelve
`examples/shor/*.v` files. These reusable mathematical interfaces prove the spectral, sampling and classical
recovery chain for an actual circuit satisfying an explicit valid-subspace multiplication
contract. The [constructed implementation](Implementation.md) supplies that circuit and
discharges the contract inside the final `Algorithm.success` theorem.

## Final consumer and mathematical forms

The source takes natural `0 < a < N`, a minimal positive modular order `r`,
widths satisfying `N < 2^n <= 2*N` and `N^2 < 2^m <= 2*N^2`, and clean arithmetic
workspace. Its extraction convention is `n=Nat.log2(2*N)` and `m=Nat.log2(2*N^2)`.
Natural floor-logarithms must not be confused with real logarithms.

The quantum consumer needs a family of actual modular multiplication circuits
on clean inputs, not a global equality to a permutation on every bit pattern:

- `|x<N>|0 workspace>` maps to `|(a^(2^i)*x)%N>|0 workspace>`.
- Arithmetic uses little-endian coordinates internally; the measured estimator and
  existing `QFT.value` use explicitly big-endian coordinates.
- Replacement controlled powers need agree on the relevant eigenvectors. The existing
  QPE weak variable-power theorem supports this; a stronger all-input equality is unnecessary.
- The measured integer feeds continued fractions and a modular validator. Only a
  checked proper gcd is returned. A bad sample must never produce a false factor.

The classical source uniformly chooses `a` from `[1,N)` (including one), then samples
the circuit. Its real-entropy implementation uses leftover randomness. Our PMF interface
models the same sequential base/outcome distribution shape; equivalence to that entropy
implementation is a separate representation theorem, not an implicit assumption.

## Implemented interfaces

| Consumer boundary | Canonical form and public API | Established contract |
| --- | --- | --- |
| Register / integer | `SQIR.Register.toFinBE`, `ofNatBE`, `ofNatLE`, `ofFinBE` | Exact agreement with existing `QFT.value` and binary fractions, width-zero/leading-zero preservation, modulo-`2^n` roundtrips, explicit bit reversal, exact image of the valid residue subspace. |
| Computed widths | `arithmeticWidth_bounds`, `estimatorWidth_bounds`, `order_sq_lt_estimator` | The executable natural floor-log widths satisfy the exact source intervals, including powers of two, and discharge the true-order precision requirement. |
| Arithmetic / residues / order | `ZMod.natCast_pow_eq_one_iff_mod`, `pow_mod_eq_one_iff_orderOf_dvd`, `orderOf_natCast_eq_iff` | Executable natural modular powers, `ZMod`, units and existing `orderOf` agree; minimal positive source order is characterized, including exponent-zero behavior. |
| Periodic orbit | `ZMod.pow_mod_eq_pow_mod_iff`, `pow_mod_injective`, `orderOf_natCast_lt`, `Orbit.modularOrbit` | Orbit collisions are equality modulo the true period; one full period injects into actual computational registers and fits below N. |
| Fourier eigenstates | `ZMod.fourierCoefficient_inner`, `Orbit.orthonormal`, `initial_decomposition`, `eigenvector`, `modular_eigenvector` | Normalized negative-character Fourier columns are orthonormal, reconstruct the actual orbit-zero basis state, and have positive forward-shift eigenphase `j/r`. Only action on valid orbit basis states is required. |
| Clean workspace | `Orbit.cleanEncoding`, `cleanModularOrbit`, `ImplementsCleanModularMultiply`, `OrderFinding.clean_modular_default_success` | Data-first encoding is explicitly `\|y> tensor \|0 scratch>`, with BE value `(y%2^n)*2^w`, rather than encoding y across the whole target. The valid-input compiler contract derives the spectrum and full per-base recovery guarantee. |
| Good-order factor reduction | `Nat.gcd_sub_one_proper_of_sq_mod`, `ZMod.gcd_half_order_sub_one_proper` | Nontrivial modular square roots give proper gcd factors; a positive even true order supplies the square-root/nonidentity facts. No squarefree-modulus assumption is needed. |
| Closest QPE grid | `SamplingGrid.nearest`, `sample`, `sample_injective`, `phase_error`, `legendre_approximation` | Exact rational computation with upward ties, a genuine injective `Fin r -> Fin Q` sample map, signed error `[-1/(2Q),1/(2Q))`, and strict Legendre accuracy for `r^2<Q`. |
| Executable convergents / Legendre | `Rat.convergentOfNat`, `convergentOfNat_eq_real`, `denominator_mem_precision_budget` | Natural Euclidean computation equals Mathlib real convergents; reused Legendre theorem reaches actual finite candidate denominators. |
| Efficient finite budget | `Nat.euclidSteps_le_of_le_two_pow` | A denominator at most `2^m` terminates in at most `2*m+1` Euclidean divisions. The source-sized `2*m+2` candidate positions suffice; no exponential search bound or caller fuel oracle is used. |
| Reduced / true period | `ContinuedFraction.reducedPeriod`, `recoverOrder_of_nearest_sample`, `firstAcceptedAtPrecision_validatesOrder_eq_recoverOrder` | The recovered rational denominator is `r/gcd(j,r)`. Coprimality gives exact r; actual modular validation proves exact-order recovery. Normalized denominator monotonicity proves the source earliest-success scan equals minimum selection for all natural samples. |
| Checked factor consumer | `factor`, `factorMod`, `postprocess`, `postprocessRegister`, `processBase` | Reported factors are checked; optimized modular exponentiation equals source factor extraction on positive inputs. The gcd precheck is sound on `[1,N)`. On intended odd inputs, short-circuiting failed recovery equals source's zero-exponent fallback. |
| Physics / probability | `ProbDistribution.toPMF`, `ofPMF`, `Born.pmf`, `circuitPMF` | Lossless finite-distribution conversion; real Born weights agree with actual PMF masses. Output normalization follows from the actual unitary circuit and input norm, rather than being assumed anew. |
| Partial quantum measurement | `estimator_probability` | PMF marginal over the measured estimator equals the existing QPE partial Born sum, with all target/workspace coordinates summed. |
| General QPE approximation | `inverse_phase_normSq_lowerBound`, `variable_nearest_probability`, `native_nearest_probability` | The actual inverse-QFT finite sum gives probability at least `1/4` for any phase within half a grid spacing. This includes width zero and both endpoints. The sharper source `4/pi^2` constant is not claimed. |
| Coherent orbit measurement | `Complex.sum_normSq_linearCombination_of_orthonormal`, `OrderFinding.outcome_probability`, `gridSampler_nearest` | Actual coherent input expansion, unitary QPE output and physical target summation give the exact equal-weight eigenphase mixture. Each selected grid point has mass at least `1/(4r)`. |
| Quantitative coprime density | `Nat.le_totient_mul_log2_add_one`, `one_div_log2_add_one_le_totient_div_of_le`, `exp_neg_two_div_log2_pow_four_le_totient_div` | Euler's product and distinct-prime counting prove `phi(r)/r >= 1/(log2 N+1)`, including `r=1`, and imply the weaker source fourth-power estimate. No density estimate is assumed. |
| Actual per-base recovery | `OrderFinding.postprocess_success`, `postprocess_default_success`, `modular_default_success` | The actual native-circuit Born sampler, integer decoding and executable postprocessor succeed with mass at least `phi(r)/(4r)`, or `1/[4(log2 N+1)]` at the computed width, from the implementation's modular action contract. |
| Constructive favorable bases | `Nat.exists_coprime_factors_of_not_isPrimePow`, `GoodBases.crtRoot`, `two_le_card_favorable` | Coprime prime-power splitting and CRT construct actual nontrivial involutions for every odd non-prime-power input, with proper-factor and positive sampling-mass consequences. |
| Half of source bases | `IsCyclic.two_mul_card_orderOf_multiplicity_eq_le`, `GoodBases.card_interval_le_two_mul_card_favorable`, `uniform_favorable_probability_half` | A fixed two-adic order stratum occupies at most half an even cyclic group. Prime-power unit cyclicity, CRT local-order mismatch and all nonunit gcd cases give actual favorable mass at least `1/2` on `[1,N)`. No counting premise is supplied by callers. |
| Efficient replacement powers | `OrderFinding.ImplementsOrbitPowers`, `variableCircuitPMF_eq`, `variableGridSampler_eq`, `variable_postprocess_default_success` | Agreement on orbit basis states alone gives equality of actual native outputs and full measurement laws with the literal-power reference. Replacement powers inherit the complete postprocessing bound, including arbitrary clean-workspace embeddings. |
| Success / counting / retries | `PMF.toOuterMeasure_toReal_ge_injective`, `sampleAndPostprocess_success_lowerBound`, `PMF.firstSuccess_failure_bound` | Distinct favorable samples contribute distinct probability; sequential base/outcome event bounds multiply; the actual independent first-success sampler has exact failure `p(None)^t` and amplified real upper bounds. |
| Complete mathematical body | `verifiedBody`, `verifiedBody_success`, `verifiedBody_retry_failure`, `verifiedBody_retry_sound` | Uniform base selection, gcd precheck, actual native clean-QPE sampling and executable postprocessing compose. Only the actual modular implementation contract remains a circuit premise; outputs and amplified failure satisfy the final contracts below. |

Application declarations live in `SQIR/Shor/`. Missing project-independent lemmas
are staged under the corresponding Mathlib/Physlib namespace and mirrored directory.
The [implementation layout](Implementation.md#module-layout-and-imports) locates source groups,
shared interfaces and public import facades. Names in the API column are declaration names,
not module paths; they are unchanged by the directory grouping.
The [Mathlib](../../../ForMathlib/docs/UpstreamPlacement.md) and
[Physlib](../../../ForPhyslib/docs/UpstreamPlacement.md) placement records document the reuse searches and selected paths.

## Final mathematical consumer

For `1<N`, odd N and N not a prime power, `verifiedBody_success` proves

\[
 \Pr[\text{reported proper factor}]\ \ge\
 \frac{1}{8(\operatorname{log2}N+1)}.
\]

The caller supplies actual programs `U i : UnitaryProgram (arithmeticWidth N+w)`
for the source bases `a=i+1`. For unit bases, the only implementation premise is
`Orbit.ImplementsCleanModularMultiply U a N`: on every `y<N`, the actual matrix sends
the basis vector `|y data>|0 scratch>` to `|(a*y)%N data>|0 scratch>`. No behavior on
invalid residues is prescribed. No eigenstate, normalization, probability, order-recovery,
totient or base-counting theorem is assumed from the caller.

The actual `PMF.firstSuccess` sampler has failure at most
`(1-1/[8(log2 N+1)])^t`. `verifiedBody_sound` and `verifiedBody_retry_sound` prove that
every supported reported result is a proper factor even for incorrect supplied programs;
correct modular action is needed for the success lower bound. The QPE reference uses literal
powers of U. `OrderFinding/OrbitPowers` proves exact physical-law preservation for efficient variable
replacements from weak orbit-basis agreement, so their arithmetic implementation can reuse
these mathematics without proving global all-input matrix equality.

## Accepted representation refinements

1. **Use existing order, not a second definition.** `orderOf (a : ZMod N)` is authoritative;
   the source natural-power minimality property is a proved interface.
2. **Finite sampling has a typed range.** Native Boolean registers are transported to
   `Fin (2^m)`, and favorable eigenphase labels to `Fin r`. Exact rational rounding is
   executable, while real/complex expressions remain semantic specifications.
3. **Minimum and first validated denominator agree.** `recoverOrder` takes the minimum
   validated denominator in the source-sized list. Coq takes the first accepted entry.
   `Rat.monotone_convergentOfNat_den` proves monotonicity of the actual normalized
   denominators. `firstAcceptedAtPrecision_eq_minimum` proves equality for every natural
   ratio, precision and Boolean validator; good-sample exact recovery is available for both.
4. **No convergent-index offset on legal samples.** For `0<=y<Q`, source step zero and our
   real convergent zero both give `0/1`; subsequent fraction/denominator positions align.
   This responsibility correspondence is not a Coq/Lean proof-term translation.
5. **Different moduli stay distinct.** Register truncation uses `2^n`; arithmetic residues
   use N; Fourier phases use r or `2^m` as specified. The `mulModBE` function is an arithmetic
   reference on valid inputs, not a verified reversible circuit or a restriction on invalid states.
6. **Proved bounds feed general composition.** General PMF lemmas take explicit quantitative
   premises. `OrderFinding` discharges the QPE, mixture, coprime counting, precision and
   classical recovery premises from the circuit implementation contract. No estimate is an axiom.
7. **Zero fallback is input-sensitive.** `postprocess_eq_factor_default` proves equality to
   source-style recovery defaulting to exponent zero on positive odd inputs. On even moduli,
   source's zero fallback can itself return factor two while the short-circuiting interface
   returns `None`; arbitrary-modulus output identity is not claimed.

## Proof support and acceptance

Canonical conversion lemmas support existing Lean automation rather than introducing a parallel
arithmetic tactic framework. Register roundtrips, PMF/Born evaluations and validator equations
have simplification interfaces; `omega` handles finite widths/ranges, `norm_num` handles casts
and exact numerical side conditions, and `field_simp`/`linarith` bridge real approximation
inequalities under explicit nonzero-denominator hypotheses. Bounded modular exponentiation and
rational convergents are executed directly in regression guards. General correctness is proved
in the kernel; runtime guards are additional implementation checks.

`Tests/SQIR/Shor/ContFrac/Integration.lean` proves a single composed result in consumer form:
for `N=21,a=2`, the nearest eight-bit sample of the non-dyadic `1/6` phase passes through
actual convergent computation and modular validation to return factor seven. The same theorem
accepts the actual big-endian measured-register representation. Tests also exercise the lost
period from a noncoprime phase numerator and a positive order multiple that fails factor extraction.

`Tests/SQIR/Shor/Probability.lean` feeds an actual emitted QPE output through the physical Born
sampler, a uniform classical choice and an Option postprocessor, then proves the independent
retry bound. `Tests/SQIR/Shor/OrderFinding/Orbit.lean` verifies an actual nine-CNOT modular multiplier at `N=15,a=2`
on all fifteen valid inputs and its two-workspace-wire extension. `Tests/SQIR/Shor/OrderFinding/Abstract.lean`
then proves actual QPE/Born/postprocessor success at least `1/16`, with no spectral or
probability premise. The half-count regressions cover repeated prime factors (`N=45`) and
an explicit `N=65` counterexample to the tempting but invalid arbitrary-involution pairing.

## Implementation-stage correspondence

The [constructed implementation](Implementation.md) now supplies the modular arithmetic,
efficient variable-power code generation, complete sampling body, resource bounds and external
execution interfaces. The following distinctions locate the boundary of the mathematical APIs.

| Contract | Required statement and consumer |
| --- | --- |
| Sharp source QPE constant | The proved universal constant is `1/4`, rather than `4/pi^2`. Actual per-good-base recovery still has the proved inverse-logarithmic lower bound above. No source sharp constant is inherited by declaration. |
| Actual modular arithmetic | `Arithmetic/ModularMultiply.lean` proves `SQIR.Shor.Arithmetic.Modular.program_implements`; `mulModBE` remains only the older reference function. Actual gates and complete scratch cleanup are proved. |
| Final sampling / resources | `Main/Algorithm`, `Main/Execution`, `ExtrShor/ExecutablePlan` and `CompleteResources` prove the actual body/export/receipt laws and emitted-list resource bounds. Fresh independent sampling is the documented execution adaptation; source seed-by-seed real-entropy identity is not asserted. |

The original contract-based mathematical consumer remains reusable. The constructed algorithm
instantiates it with proved arithmetic, while external backend and source-domain boundaries
are centralized in the implementation ledger.
