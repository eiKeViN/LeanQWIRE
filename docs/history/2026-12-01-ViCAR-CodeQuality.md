# ViCAR code-quality experiment

Starting revision: `a7f2a4ec29543cefd1a30313eb8b82841e6f06fa`.
Scope: existing ViCAR C1/C2, its shared categorical/setoid foundations and their consumers.
The three reviews follow [Lean code quality](../LeanCodeQuality.md) in order;
C3–C8 remain outside this experiment. Toolchain and dependency pins are unchanged.

## Design and API standards

- Broadened the native search beyond setoid-specific names and found `RelHom`/`RelHomClass`.
  The setoid wrapper now implements that class, has representative-preserving conversions,
  and reuses native identity/composition. A native `RelHom.ofLE` quotient consumer exercises
  the bridge. The wrapper keeps the established named `respects` constructor field;
  the placement record corrects the original narrower search rather than claiming that
  no native relation-morphism concept exists.
- Changed shared `Setoid.Hom.comp` to function-composition order, with coercion,
  identity and associativity lemmas. ViCAR's wrapper retains source-first execution.
  Inspected existing call sites and migrated both direct wrapper dependencies.
- Moved dependent-sum injection/descent into `Setoid.Hom`. ViCAR reuses that
  construction rather than repeating equivalence-closure induction. The interface
  provides application, beta and uniqueness for both equality and the target relation.
- Added independent consumers for noncommuting parity maps, heterogeneous composition
  and descent of an infinite family of differently sized finite setoids. Existing
  same-map composition tests could not distinguish argument order.
- Reviewed the pair-specific exponential and Cat quotient interfaces; retained their
  existing assumptions and representations because no redesign was justified.

Validation: `lake build +Tests.ForMathlib.Setoid +Tests.ViCAR`, generated-audit wiring
check and `git diff --check` pass. The new consumers are development/regression examples,
not a held-out comparison with TauCeti. No speedup or general review-effectiveness claim
is made from these checks.
