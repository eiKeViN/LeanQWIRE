# VQO regression responsibilities

Choose the suite for the behavior being changed. [Tests.VQO](../../VQO.lean) selects the public
test aggregates; implementation guarantees belong to the [VQO contract guides](../../../VQO/docs/Contracts.md).
For build/audit commands, use [project validation](../../../docs/Validation.md); independent
actual-output procedures are in [VQO validation](../../../VQO/docs/Validation.md).

## OQASM

[Tests.VQO.OQASM](../OQASM.lean) checks actual native instruction lists, rejected invalid controls, virtual
layout changes, mixed normal/Fourier states, finite-precision boundaries, complete
`Typed.compile_sound` composition, source inversion and the actual OQASM/RCIR operator bridge.
It includes a Fourier adder and its separately source-inverted exact roundtrip.

## Classical arithmetic

[Tests.VQO.CLArith](../CLArith.lean) checks noncontiguous/permuted words, carries and overflow, source strict
comparison polarity, dirty flags/spectators, constant truncation, clean modular arithmetic,
nonunit/unreduced multiply-accumulation, retained doubling flags and division/oracle cleanup.
Remainder regressions include natural modulus zero and oversized divisors.

Some concrete Boolean-syntax checks materialize intermediate states in a Vector. The local
executor is proved equal to the actual circuit evaluator; its output is compared with
independently supplied numeric results. No native-decide axiom is used.

## Fourier arithmetic

[Tests.VQO.RZArith](../RZArith.lean) checks big/little-endian arithmetic, wraparound, partial constant loops,
borrow, dirty local phases and spectators, variable controls, signed comparison, modular
flag cleanup and half-multiplier accumulation. It instantiates the universal
numeric and exact native theorems on noncanonical layouts. The OQASM mode-checker suite checks
sound/complete acceptance and distinct freshness, neutrality, mode and bound failures.

Late-family regressions preserve the literal source behavior, including the complement
subtractor's off-by-one result, the fixed-point multiplier's changed input, the accepted
wrong-quotient example and rejected Phi controls, bad swaps and inconsistent allocations.
These cases are explained in the [Fourier source guide](../../../VQO/docs/contracts/FourierArithmetic.md#literal-source-issues).

## Imperative compilation

[Tests.VQO.OQIMP](../OQIMP.lean) checks finite maps/types, partial evaluation against arbitrary runtime histories,
literal/corrected execution, binary-source and global-tag counterexamples, array bounds,
inverse/history behavior, loop indexing and function calls. Actual statement compiler checks
cover C/Q cases, both flags, source failures, quantum comparisons and explicit executable
program refinements. The compiled circuit is checked separately from source arithmetic intent.

## Oracle examples

[Tests.VQO.OracleExamples](../OracleExamples.lean) checks literal source constants, recipe ASTs, entry-point failures
and RFC word vectors. Independent actual-native and full-word classical checks have separate
[execution procedures and evidence limits](../../../VQO/docs/Validation.md#imperative-compilation-and-oracles).

## PQASM

[Tests.VQO.PQASM](../PQASM.lean) includes exact source type inference and rejection, prefix-mode and Fourier
invariant preservation, source-typed native correctness, mixed spectators, layout changes,
controls, QFT/SR/RQFT, valid H images and rejected arbitrary Phi inputs. Literal recipe ASTs,
cutoffs, zero widths and bounds failures have separate regressions.

The source recipe/type restrictions and physical H/inverse domains are specified in the
[PQASM contract](../../../VQO/docs/contracts/PQASM.md). Rejection regressions exercise those contracts;
finite successful examples do not extend their universal guarantee levels.
