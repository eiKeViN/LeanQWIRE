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

## Proofs and automation

- Reused `DFunLike.ext` for setoid-map extensionality instead of destructing structures
  and simplifying their generated equality theorem.
- Marked exponential transpose/uncurry cancellation as simp rules. Two equality-detection
  consumers now use `simpa` after applying the opposite operation to an equality.
- Removed the full-file transparency escape in raw monoidal classes. Explicitly normalizing
  four native-adapter arrow types lets existing Mathlib proofs apply at the intended boundary.
- Narrowed the native relation-tensor file's global exception to carrier-type transparency.
  Five declarations still need local full exceptions because `RelCat` is a type synonym;
  blanket removal failed elaboration probes and was not retained.
- Replaced five source/native tensor compatibility proofs with native identity/tensor laws
  after explicit boundary normalization, avoiding repeated existential relation calculations.

Validation: the ViCAR and ForMathlib regression aggregates pass. The focused tensor suites
also pass independently. An additional consumer, importing only `ForMathlib.Order.Setoid.Map`,
proved postcomposition naturality of `sigmaDesc` using public uniqueness, associativity and
beta rules, then instantiated `Fin (n + 1) → Nat → Int`. It needed no implementation unfolding
and compiled without warnings. This was a new downstream check, not a controlled benchmark.

## Mathlib conventions

- Removed 36 redundant public imports across 14 leaves, after isolated compilation probes;
  retained facade exports and checked actual public consumers after the removals.
- Sorted leaf imports, normalized module-doc delimiters and spacing, and wrapped the eight
  remaining code lines exceeding 100 columns in the reviewed scope.
- Added separate hover documentation for the second product projection and right sum
  injection. Added short declaration navigation to the setoid model and both relation-category
  foundation modules. Existing names and explicit signatures did not need a broad migration.

Validation: `lake build ViCAR +Tests.ViCAR +Tests.ForMathlib` passes without warnings;
the scoped import/header/line-width checks and `git diff --check` pass. These are structural
and usability improvements, without a measured compilation-speed claim.

An independent static comparison found identical code after stripping imports, comments and
whitespace in all 34 touched Lean files. Facade export order and each touched module's transitive
public import closure are unchanged. Targeted `simpNF` linting also passes for the setoid-map and
pair-specific exponential modules, including their generated declarations; this is a check of
that linter on those modules, not a claim that every Mathlib linter was run across the project.

## Whole-project validation context

The initial concurrent default build exited with code 137 in two unchanged HeisenbergLogic
modules (`Symbolic.Examples` and `Applications.Toffoli`). Both compiled successfully when an
external `flock` wrapper serialized invocation of the original pinned Lean binary. The wrapper
does not change source, compiler arguments or dependency pins. Subsequent graph-certificate
checks use the same arrangement. See [PR #20](https://github.com/eiKeViN/LeanQWIRE/pull/20) for
the whole-project validation status at the final commit.
