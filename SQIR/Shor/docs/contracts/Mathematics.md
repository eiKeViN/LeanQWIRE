# Shor mathematical contracts

These reusable interfaces prove the spectral, sampling and classical recovery chain for an
actual circuit satisfying an explicit valid-subspace multiplication contract. The
[constructed algorithm](../Contracts.md#constructed-factoring-body) supplies the circuit and
discharges that contract inside `Algorithm.success`. The [source map](../SourceMap.md) owns
the pinned reference and source scope; [regression coverage](../../../../Tests/SQIR/Shor/docs/Coverage.md)
and [validation](../Validation.md) describe the available checks. Canonical application leaves
include [Registers](../../Registers.lean), [Widths](../../Widths.lean),
[OrbitStates](../../OrderFinding/OrbitStates.lean), [Abstract](../../OrderFinding/Abstract.lean),
[ClassicalRecovery](../../ContFrac/ClassicalRecovery.lean) and
[VerifiedBody](../../Main/VerifiedBody.lean).

## Representations and consumer inputs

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
| Quantitative coprime density | `Nat.le_totient_mul_log2_add_one`, `one_div_log2_add_one_le_totient_div_of_le`, `exp_neg_two_div_log2_pow_four_le_totient_div` | For `0<r<=N`, Euler's product and distinct-prime counting prove `phi(r)/r >= 1/(log2 N+1)`, including `r=1`, and imply the weaker source fourth-power estimate. No density estimate is assumed. |
| Per-good-base factor recovery | `OrderFinding.postprocess_success`, `postprocess_default_success`, `modular_default_success` | Under the [per-base premises](#per-base-factor-recovery), the actual native-circuit Born sampler, integer decoding and executable factor postprocessor succeed with mass at least `phi(r)/(4r)`, or `1/[4(log2 N+1)]` at computed width, from the modular action contract. |
| Constructive favorable bases | `Nat.exists_coprime_factors_of_not_isPrimePow`, `GoodBases.crtRoot`, `two_le_card_favorable` | Coprime prime-power splitting and CRT construct actual nontrivial involutions for every odd non-prime-power input, with proper-factor and positive sampling-mass consequences. |
| Half of source bases | `IsCyclic.two_mul_card_orderOf_multiplicity_eq_le`, `GoodBases.card_interval_le_two_mul_card_favorable`, `uniform_favorable_probability_half` | A fixed two-adic order stratum occupies at most half an even cyclic group. Prime-power unit cyclicity, CRT local-order mismatch and all nonunit gcd cases give actual favorable mass at least `1/2` on `[1,N)` for odd non-prime-power `N>1`. No counting premise is supplied by callers. |
| Efficient replacement powers | `OrderFinding.ImplementsOrbitPowers`, `variableCircuitPMF_eq`, `variableGridSampler_eq`, `variable_postprocess_default_success` | Agreement on orbit basis states alone gives equality of actual native outputs and full measurement laws with the literal-power reference. Replacement powers inherit the complete postprocessing bound, including arbitrary clean-workspace embeddings. |
| Success / counting / retries | `PMF.toOuterMeasure_toReal_ge_injective`, `sampleAndPostprocess_success_lowerBound`, `PMF.firstSuccess_failure_bound` | Distinct favorable samples contribute distinct probability; sequential base/outcome event bounds multiply; the actual independent first-success sampler has exact failure `p(None)^t` and amplified real upper bounds. |
| Complete mathematical body | `verifiedBody`, `verifiedBody_success`, `verifiedBody_retry_failure`, `verifiedBody_retry_sound` | Uniform base selection, gcd precheck, actual native clean-QPE sampling and executable postprocessing compose. Only the actual modular implementation contract remains a circuit premise; outputs and amplified failure satisfy the final contracts below. |

Application declarations live in `SQIR/Shor/`. Missing project-independent lemmas
are staged under the corresponding Mathlib/Physlib namespace and mirrored directory.
The [module layout](../Architecture.md#module-layout-and-imports) locates source groups,
shared interfaces and public import facades. Names in the API column are declaration names,
not module paths; they are unchanged by the directory grouping.
The [Mathlib](../../../../ForMathlib/docs/UpstreamPlacement.md) and
[Physlib](../../../../ForPhyslib/docs/UpstreamPlacement.md) placement records document the reuse searches and selected paths.

## Per-base factor recovery

`OrderFinding.postprocess_success` requires `r=orderOf(a mod N)`, `a>0`, `N>1`,
`a.Coprime N`, `r^2<2^m`, `Even r` and `a^(r/2)%N != N-1`, together with an injective
orbit and an actual program that shifts every orbit basis state once. Its reported-factor
mass is at least `phi(r)/(4r)`. The default-width wrapper discharges precision and density
to give `1/[4(log2 N+1)]`; it retains the favorable-order conditions.

The modular and clean-workspace wrappers replace the orbit/injectivity/shift inputs by
`N<=2^n` and the corresponding valid-residue modular-multiplication contract, retaining
`a>0`, `N>1`, coprimality, even order and the minus-one exclusion. The clean version uses
`|1 data>|0 scratch>` as its target input. These factor guarantees differ from the
[constructed exact-order recovery theorem](../Contracts.md#constructed-exact-order-recovery),
which also applies to odd orders and period one without factor-extraction conditions.

The general QPE interfaces require a normalized target eigenvector and the specified
phase/power action. Coherent orbit measurement derives those facts from a nonzero finite
period, an injective physical orbit and actual orbit-shift action, starting at orbit exponent
zero with zero estimators. No spectrum or normalization oracle is supplied to the modular
consumer.

## Conditional mathematical consumer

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

## Proof support

Canonical conversion lemmas support existing Lean automation rather than introducing a parallel
arithmetic tactic framework. Register roundtrips, PMF/Born evaluations and validator equations
have simplification interfaces; `omega` handles finite widths/ranges, `norm_num` handles casts
and exact numerical side conditions, and `field_simp`/`linarith` bridge real approximation
inequalities under explicit nonzero-denominator hypotheses. Bounded modular exponentiation and
rational convergents are executed directly in regression guards. General correctness is proved
in the kernel; runtime guards are additional implementation checks.

## Constructed consumers and limits

The [arithmetic contract](Arithmetic.md) supplies `Arithmetic.Modular.program_implements`,
with actual gates and complete scratch cleanup. `mulModBE` remains an arithmetic reference
function. The [constructed factoring body](../Contracts.md#constructed-factoring-body) closes
the modular-implementation premise, while the [resource contract](Resources.md) counts the
actual emitted lists and the [execution contract](Execution.md) states export/receipt laws
and external assumptions.

The universal point-QPE constant here is `1/4`; the sharper source `4/pi^2` is not claimed.
The inverse-logarithmic per-base bound and the constructed source-rate corollaries are
proved without assuming the sharper constant. Fresh independent sampling is the execution
adaptation; source seed-by-seed real-entropy identity is not asserted.
