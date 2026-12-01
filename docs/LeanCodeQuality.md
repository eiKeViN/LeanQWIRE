# Lean code quality

This guide applies to LeanQWIRE implementations, reusable foundations and their Lean tests.
It selects practical standards from our library-quality research and Mathlib's guidance.
Review a piece of mathematics together with its intended consumers: a successful build,
shorter proof or larger theorem inventory alone does not establish library quality.

[Foundation placement](FoundationPlacement.md) owns where content belongs;
[Validation](Validation.md) owns commands and the trust policy;
[Documentation](Documentation.md) owns documentation roles and format.

## Start from a mathematical use

For a new capability or substantial redesign, identify the objects, premises and result a
consumer needs. State computation requirements when relevant. A theorem, example or existing
contract can express this; routine edits do not need a separate design report. Keep proposed
applications distinct from uses that have actually been implemented.

Choose a representation by the obligations it creates for that use. For a consequential
choice, compare a concrete alternative and inspect or compile an example that distinguishes
them. Localize necessary complexity without passing repetitive conversions or proof work
to every consumer. Stop adding machinery when it has no clear mathematical or consumer benefit.

## Design and API standards

1. **Prove the intended statement.** Inspect the definitions, quantified objects, assumptions
   and conclusion as well as the proof. Preserve the intended relation, domains and failure
   behavior. A reusable theorem conditional on laws is useful; a claimed concrete instance
   must discharge those laws. Check for premises that already assume the advertised result.
   Kernel acceptance, semantic fidelity and executable behavior are separate obligations.

2. **Extend native interfaces.** Search the pinned dependencies and local neighboring APIs
   before defining an object or proving a parallel theorem. Prefer an existing structure,
   morphism, equivalence or universal property when it expresses the mathematics. Source
   notation alone does not justify a second hierarchy. If another representation serves a
   real use, explain its role and prove the bridges that let consumers reuse existing results.

3. **Generalize for meaningful uses.** Remove incidental hypotheses and section parameters;
   inspect universes, finiteness, decidability and typeclass requirements. Check that intended
   clients can supply the remaining assumptions and Lean can infer the arguments. Neither
   the weakest-looking signature nor the most general hierarchy wins automatically. Separate
   properties of supplied data from chosen witnesses when useful; retain choices needed for
   computation, normalization or comparison.

4. **Expose a sufficient public API.** Supply the constructors, elimination/characterization
   lemmas, extensionality, map/coercion rules and universal properties needed by the intended
   uses. These are candidate responsibilities, not a demand to enumerate every corollary.
   A consumer should normally use mathematical lemmas rather than unfold implementation
   details. Test the interface with ordinary notation, `rw`, `simp` and inference. Repeated
   casts, transparency overrides or wrapper unfolding are reasons to inspect the API boundary.

5. **Make representations compose.** State what each equality or equivalence means. A bridge
   should preserve the relevant operations and laws; an object-level bijection can leave
   essential composition or naturality obligations unresolved. Give alternative structures
   explicit names or local instances when a global choice would be ambiguous. Inspect
   structure fields for unconstrained data that obstructs intended extensionality or
   uniqueness. Extra data can be justified by a chosen representation or a useful definitional
   contract; its role must be explicit.

6. **Keep the theorem family coherent.** Follow neighboring names, argument order and normal
   forms. Orient simplification toward a predictable form and avoid competing rewrite cycles.
   Add parallel, dual or function-level variants when they improve actual use or search;
   definitional equality does not ensure that rewriting and theorem search find both forms.
   Keep one mathematical implementation and derive conveniences through its interface.

7. **Preserve useful work through change.** Inspect consumers before changing public names,
   imports, representations or instances. Migrate them through the new API and check the
   bridges. Keep aliases, adapters or deprecation paths when source correspondence or a real
   compatibility commitment needs them; remove redundant ones when that reason ends. Choose
   migration scope from this project's contracts rather than importing another project's
   blanket rule about compatibility.

## Proofs and automation

- Write proofs around the mathematical steps. Reuse structural lemmas and factor repeated
  or independently meaningful arguments; keep genuine one-off steps local. A short proof
  can supply a valuable interface, and a long proof need not be split into arbitrary helpers.
- Choose tactics for predictable behavior and clear intent. `simpa using` a relevant theorem,
  a direct term, rewriting and suitable automation are all legitimate. Avoid generated local
  names, broad accidental context and repeated implementation unfolding.
- Use `change`, `show`, `rfl` and definitional equality when they express an intentional
  representation contract. Explain a non-obvious dependency. Repeated `erw` or transparency
  workarounds should trigger investigation for a missing lemma or a representation problem.
- Ordinary terminal `simp` is often appropriate; `simp only` is useful for controlled
  normalization or a deliberately limited rule set. Neither form is universally preferred.
  Select `[simp]`, `[ext]` and other attributes for an intended consumer behavior, and test
  that behavior. Do not annotate every lemma or replace a clear proof with broad search by habit.
- Keep instances, notation, options and exceptional resource limits as local as their use
  permits. Diagnose expensive inference or simplification before raising budgets or disabling
  transparency checks. Explain necessary exceptions; do not treat them as a substitute for
  fixing a shared interface problem.
- Before introducing a local instance, check whether existing inference or an explicit
  argument already supplies it. Use `have` for proposition-valued evidence and `let` for
  data when a local binding is needed: both participate in Lean 4 instance synthesis.
  `haveI`/`letI` additionally inline the value; do not use them merely to register an
  instance. Reserve that inlining for a demonstrated data/definitional requirement.
  Several declarations using one selected structure can share a narrow section-local
  instance. Preserve explicit choices when different tensors or other structures coexist;
  replacing `letI` by `let` alone does not remove an instance or reduce its scope.
  See the pinned [Mathlib linter](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Tactic/Linter/HaveILetI.lean).
- For changes affecting imports, instances, simplification or tactics, check the relevant
  consumers and likely failure paths. Measure suspected regressions and claimed speedups
  under stated versions, workloads and cache conditions. Proof length is not a performance metric.

## Mathlib conventions to apply locally

Use the linked Mathlib guides and the closest native modules as references:

- Use predictable namespaces and names: types/propositions in `UpperCamelCase`, proof names
  in `snake_case`, and other data in `lowerCamelCase`, following the return value for functions.
  Use established structural names such as `ext`, `ext_iff`, `map_*` and `*_inj` where appropriate.
- Keep Lean formatting conventional, normally within 100 columns, with consistent indentation
  and explicit types for public statements. Preserve genuine authorship and source attribution.
- Use module headers/docstrings and meaningful documentation for definitions and major results.
  Explain critical hypotheses, notation and interface decisions rather than narrating tactics.
- Import concrete dependencies, use the module visibility/export conventions of the pinned
  toolchain, and verify intended public imports from a separate consumer. Expose bodies when
  intended unfolding or computation requires it; otherwise provide the needed lemmas.
- Resolve relevant linter warnings and inspect generated declarations/attributes when using
  generators. A linter pass supports review; it does not certify mathematical meaning or API quality.

These conventions guide touched code. A quality improvement need not mechanically restyle an
unrelated component or erase a useful source-facing interface.

## Existing examples

These cases illustrate checks already expressible in the repository, rather than proving
that a particular design is universally best.

| Case | Quality lesson and discriminating check |
| --- | --- |
| [Exponentials in infinite types](../Tests/ForMathlib/Exponential.lean) | The API constructs pair-specific exponentials while `no_terminal` proves there is no terminal object. An unnecessary global cartesian-closed assumption would exclude this consumer. |
| [Parity setoid maps](../Tests/ForMathlib/Setoid.lean) | `shift_is_not_identity` and `shift_has_identity_semantics` distinguish representative equality from quotient semantics; the suite also exercises composition and naturality. Replacing the intended relation by equality would change the mathematics. |
| [Native categorical adapters](../Tests/ViCAR/Native.lean) | Tests exercise equivalence bridges and representative maps through public APIs. A conversion name or matching object type alone would not check their semantic behavior. |
| [Shared mathematical consumers](../Tests/ForMathlib/README.md) | These suites import no ViCAR implementation. They exercise the proposed general interfaces independently of source wrappers; import-only smoke checks would leave that usability untested. |

## Reviewing a change

Scale the review to the change; keep the record in the existing contract, PR or relevant test.

1. Identify the intended result and any changed premise, public behavior or computation requirement.
2. Inspect native reuse, the affected theorem family and the consumer path. For a substantive
   design choice, explain why the chosen representation beats the relevant alternative.
3. Exercise the affected public interface and semantic bridges. Where over-strong assumptions
   or collapsed distinctions are plausible, use a boundary example that would detect them.
4. Run the applicable checks in [Validation](Validation.md). Report what was actually checked
   and any remaining gap; distinguish code inspection, compilation and measured performance.

Judge improvement by preserved mathematical meaning and a more usable, coherent or maintainable
consumer path. Counts of lemmas, removed lines, checklist items or reviewer approvals are supporting
observations, not a substitute for that judgment.

For a library-quality experiment, separate development examples from tasks withheld during API
design. Fix the version and visible materials before an independent trial. Once a task guides a
repair, subsequent success is regression evidence. Observe search, instance setup and repeated
conversions as well as the final proof; improving documentation or discoverability can be the
right fix when the mathematical API already works.

## Sources

Sources for this selection; repository documents use the research revision read for this guide:

- [Quality framework](https://github.com/eiKeViN/lean-library-quality-research/blob/dec04c53563b94c5fed58d593c28bc8841ed7027/research/lean-library-quality-research-spec.md): correctness, downstream support, API quality, coherence, composition, scalability, simplicity and evolution.
- [API and coherence study](https://github.com/eiKeViN/lean-library-quality-research/blob/dec04c53563b94c5fed58d593c28bc8841ed7027/research/qualities/api-coherence.md) and [composition/scale study](https://github.com/eiKeViN/lean-library-quality-research/blob/dec04c53563b94c5fed58d593c28bc8841ed7027/research/qualities/composition-scale.md): public interfaces, consumer checks, locality and cost.
- [Conditional design heuristics](https://github.com/eiKeViN/lean-library-quality-research/blob/dec04c53563b94c5fed58d593c28bc8841ed7027/research/heuristics/heuristics.md): representation choices and conditions that can reverse a recommendation.
- [TauCetiReview baseline and local policy](https://github.com/eiKeViN/lean-library-quality-research/tree/dec04c53563b94c5fed58d593c28bc8841ed7027/baselines/tauceti-review): useful review angles, with project-specific preferences adapted here rather than copied as universal rules.
- [Exercises, examples and declaration search](https://github.com/eiKeViN/lean-library-quality-research/issues/113): development/held-out tasks, actual user effort and targeted documentation improvements.
- Mathlib's [style](https://mathlib.org/contribute/style.html), [naming](https://mathlib.org/contribute/naming.html) and [documentation](https://mathlib.org/contribute/doc.html) guides: maintained upstream references; dependency declarations remain governed by our pinned versions.
