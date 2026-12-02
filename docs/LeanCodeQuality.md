# Lean code quality

Shared standards for LeanQWIRE implementations, reusable foundations and Lean tests, adapted
from library-quality research and Mathlib.

[Foundation placement](FoundationPlacement.md) covers placement;
[Validation](Validation.md) covers commands and trust policy;
[Documentation](Documentation.md) covers documentation roles and format.

## Start from a mathematical use

For a new capability or substantial redesign, identify the objects, premises, result and relevant
computation requirements a consumer needs. An existing contract, theorem or example can express
these. Distinguish implemented uses from proposed applications.

Choose representations by their obligations for that use. For a consequential choice, compare
a concrete alternative using an inspected or compiled example. Localize complexity and avoid
machinery that adds no mathematical or consumer benefit.

## Design and API standards

1. **Prove the intended statement.** Check definitions, quantifiers, premises and conclusions
   against the intended relation, domains and failure behavior. Discharge the laws of claimed
   concrete instances; conditional reusable theorems may take them as premises. Check for premises
   that already assume the advertised result.

2. **Extend native interfaces.** Search pinned dependencies and neighboring APIs first. Reuse
   structures, morphisms, equivalences and universal properties that express the mathematics.
   Source notation alone does not justify a parallel hierarchy. Explain alternative
   representations through their uses and prove bridges to existing results.

3. **Generalize for meaningful uses.** Remove incidental hypotheses and section parameters;
   inspect universes, finiteness, decidability and typeclasses. Check that clients can supply
   assumptions and Lean can infer arguments. Separate data properties from chosen witnesses
   where useful, retaining choices needed for computation, normalization or comparison.

4. **Expose a sufficient public API.** Provide the constructors, characterization/elimination
   lemmas, extensionality, map/coercion rules and universal properties consumers need. Test
   ordinary notation, `rw`, `simp` and inference. Repeated casts, transparency overrides or
   implementation unfolding suggest a missing interface lemma or a representation problem.

5. **Make representations compose.** Specify each equality or equivalence. Bridges must preserve
   relevant operations and laws, including composition and naturality. Name alternative
   structures or use local instances when global choices are ambiguous. Inspect unconstrained
   fields that obstruct extensionality or uniqueness; justify extra data by its representation
   role or useful definitional contract.

6. **Keep the theorem family coherent.** Follow neighboring names, argument order and normal
   forms. Orient simplification predictably and avoid rewrite cycles. Add parallel, dual or
   function-level variants when they improve use or search: definitional equality alone does
   not ensure discoverability. Derive conveniences from one mathematical implementation.

7. **Preserve useful work through change.** Inspect consumers before changing public names,
   imports, representations or instances. Migrate them through the API and check bridges.
   Retain aliases, adapters or deprecations while source correspondence or project compatibility
   commitments need them; remove redundant ones afterward.

## Proofs and automation

- Organize proofs around mathematical steps. Reuse structural lemmas and factor repeated or
  independently meaningful arguments; keep one-off steps local.
- Choose predictable tactics with clear intent: direct terms, `simpa using`, rewriting and
  suitable automation. Avoid generated local names, accidental context and habitual broad search.
- Use `change`, `show`, `rfl` and definitional equality for intentional representation contracts.
  Explain non-obvious dependencies; investigate repeated `erw` or transparency workarounds.
- Choose terminal `simp` or a controlled `simp only` rule set for the normalization needed.
  Select `[simp]`, `[ext]` and other attributes for tested consumer behavior.
- Keep instances, notation, options and exceptional resource limits local. Diagnose expensive
  inference or simplification before raising budgets or disabling transparency checks; explain
  necessary exceptions.
- Before adding a local instance, check existing inference and explicit arguments. Use `have`
  for proposition-valued evidence and `let` for data: both participate in Lean 4 instance
  synthesis. `haveI`/`letI` additionally inline the value; reserve this for demonstrated
  data/definitional requirements. Declarations sharing a selected structure can use a narrow
  section-local instance. Preserve explicit choices when structures coexist; replacing `letI`
  with `let` does not remove an instance or narrow its scope. See the pinned
  [Mathlib linter](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Tactic/Linter/HaveILetI.lean).
- Check consumers and likely failure paths when imports, instances, simplification or tactics
  change. Measure suspected regressions and claimed speedups under stated versions, workloads
  and cache conditions.

## Mathlib conventions to apply locally

Follow the linked Mathlib guides and closest native modules in touched code:

- Use predictable namespaces and names: types/propositions in `UpperCamelCase`, proofs in
  `snake_case`, other data in `lowerCamelCase`; function names follow their return values.
  Prefer established structural names such as `ext`, `ext_iff`, `map_*` and `*_inj`.
- Use conventional formatting, normally within 100 columns, consistent indentation and explicit
  public statement types. Preserve authorship and source attribution.
- Use module docstrings and document definitions and major results. Explain critical hypotheses,
  notation and interface decisions rather than narrating tactics.
- Import concrete dependencies and follow the pinned toolchain's visibility/export conventions.
  Verify public imports from a separate consumer. Expose bodies needed for unfolding or
  computation; otherwise provide lemmas.
- Resolve relevant linter warnings and inspect generated declarations and attributes.

## Existing examples

| Case | Quality lesson and discriminating check |
| --- | --- |
| [Exponentials in infinite types](../Tests/ForMathlib/Exponential.lean) | Pair-specific exponentials coexist with `no_terminal`. A global cartesian-closed assumption would exclude this consumer. |
| [Parity setoid maps](../Tests/ForMathlib/Setoid.lean) | `shift_is_not_identity` and `shift_has_identity_semantics` distinguish representative equality from quotient semantics. Tests also exercise composition and naturality. |
| [Native categorical adapters](../Tests/ViCAR/Native.lean) | Tests exercise equivalence bridges and representative maps through public APIs, checking semantic behavior beyond conversion names or object types. |
| [Shared mathematical consumers](../Tests/ForMathlib/README.md) | Suites import no ViCAR implementation and exercise general interfaces independently of source wrappers. |

## Reviewing a change

Scale review to the change and record it in the existing contract, PR or relevant test.

1. Identify the intended result, changed premises, public behavior and computation requirements.
2. Inspect native reuse, the theorem family and consumer path. Explain consequential
   representation choices against a relevant alternative.
3. Exercise public interfaces and semantic bridges. Use boundary examples to detect plausible
   over-strong assumptions or collapsed distinctions.
4. Run applicable [validation checks](Validation.md). Report commands, results and gaps,
   distinguishing inspection, compilation and measured performance.

Assess mathematical meaning, API usability, coherence and maintainability separately from kernel
acceptance and executable behavior. Builds, linter passes, proof length, lemma/line counts and
reviewer approvals alone do not establish these qualities; proof length is not a performance metric.

For library-quality experiments, fix the version and visible materials before an independent
trial and withhold tasks from API design. Once a task guides repair, success on it is regression
evidence. Observe search, instance setup and conversions as well as proofs; documentation or
discoverability may be the needed improvement.

## Sources

Research links use the revision read for this guide:

- [Quality framework](https://github.com/eiKeViN/lean-library-quality-research/blob/dec04c53563b94c5fed58d593c28bc8841ed7027/research/lean-library-quality-research-spec.md): quality dimensions.
- [API and coherence](https://github.com/eiKeViN/lean-library-quality-research/blob/dec04c53563b94c5fed58d593c28bc8841ed7027/research/qualities/api-coherence.md) and [composition/scale](https://github.com/eiKeViN/lean-library-quality-research/blob/dec04c53563b94c5fed58d593c28bc8841ed7027/research/qualities/composition-scale.md): interfaces, consumer checks, locality and cost.
- [Conditional design heuristics](https://github.com/eiKeViN/lean-library-quality-research/blob/dec04c53563b94c5fed58d593c28bc8841ed7027/research/heuristics/heuristics.md): representation tradeoffs.
- [TauCetiReview baseline and local policy](https://github.com/eiKeViN/lean-library-quality-research/tree/dec04c53563b94c5fed58d593c28bc8841ed7027/baselines/tauceti-review): adapted review guidance.
- [Exercises, examples and declaration search](https://github.com/eiKeViN/lean-library-quality-research/issues/113): held-out tasks, user effort and documentation.
- Mathlib's [style](https://mathlib.org/contribute/style.html), [naming](https://mathlib.org/contribute/naming.html) and [documentation](https://mathlib.org/contribute/doc.html) guides; use pinned dependencies for declarations.
