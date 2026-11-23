# Shor mathematical interfaces

This directory prepares the mathematical representations and proof interfaces needed by the
Shor algorithm: finite registers, residues/orders, orbit Fourier eigenstates, general QPE
bounds, quantitative totient estimates, exact sampled grids, executable continued fractions,
checked factor recovery, physical Born sampling and PMF composition/retries.

The [mathematics ledger](../../docs/ShorMathematics.md) records concrete public APIs,
source correspondence, accepted representation refinements, tested consumers and remaining
construction/execution obligations. It is the completion boundary for this first stage.

`verifiedBody_success` proves single-round success at least `1/[8(log2 N+1)]` for odd,
non-prime-power `N>1`, assuming only actual modular multiplication on valid data with clean
workspace. `verifiedBody_retry_failure` and `verifiedBody_retry_sound` complete the sampling
and checked-output interfaces. Efficient variable powers have an exact physical-law bridge.

Import `SQIR` and build with `lake build`. The `SQIRTests/Shor*.lean` modules exercise both
individual bridges and the composed register-to-factor/probability interfaces.
