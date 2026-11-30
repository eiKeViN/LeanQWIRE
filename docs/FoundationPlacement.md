# Foundation placement and development

This guide defines LeanQWIRE's standard for developing and placing reusable foundations.
The `ForMathlib`, `ForPhyslib` and `ForCSlib` directories develop against the corresponding
libraries' objects, interfaces and subject areas. Submitting upstream PRs is not a current
goal or a prerequisite for this work; these directories do not imply upstream acceptance.
ViCAR is the first pilot for development beyond the source ports.

## Placement principles

Choose the home by the natural mathematical or domain meaning of the API and its intended
uses. The library in which a proof's dependencies happen to live does not alone decide placement.

| Home | Principle |
| --- | --- |
| `ForMathlib/` | General mathematics expressed through compatible mathematical objects and existing APIs, useful for mathematical development beyond the motivating quantum-information or program-semantics setting. Includes supplements to existing Mathlib theories and natural extensions built on them. |
| `ForPhyslib/` | Reusable physics or quantum-information content expressed through native domain objects and interfaces. Serving many quantum projects can be the appropriate generality. Current quantum-information additions follow `QuantumInfo/...`. |
| `ForCSlib/` | Shared computer-science foundations, including syntax, computational models, semantics, program equivalences and verification infrastructure, integrated with relevant CSlib abstractions. Mentioning programs or semantics alone does not establish this fit. |
| Owning component | Concrete languages, source conventions, chosen representations, specialized constructions and their bridges at the component's level. They can remain shared across inQWIRE components without belonging in `For*`. |

Apply these principles per capability; one may split into mathematics, domain results and
a component bridge. Explain ambiguous choices where subjects overlap. Mathematical notation,
proof length and consumer counts do not decide placement: a short `simp`, `rw` or `rfl`
proof can provide a useful API. An empty `For*` directory is a valid outcome.

## Development principles

- **Reuse before extending.** Search the pinned dependencies recursively through relevant
  subject directories and inspect candidate declarations. Reuse suitable objects and APIs.
- **Develop toward a concrete use.** Missing lemmas, coherent mathematical extensions,
  reusable constructions and useful automation can motivate work beyond a ported proof's
  immediate needs. Describe a meaningful problem or example; mark proposed uses as proposed.
  External adoption is not required.
- **Generalize at a useful level.** Choose assumptions and representations that support
  meaningful uses. Prefer native APIs and provide lemmas for using new definitions.
  Additional parameters or a parallel hierarchy need their own justification.
- **Keep concrete access to the results.** Preserve component contracts and explicit
  bridges. Validate existing consumers through those bridges and exercise new APIs at
  their intended abstraction level. Measure claimed performance improvements.
- **Preserve dependency direction.** Mirror the closest suitable upstream paths and use
  namespaces: `Mathlib/...`, Physlib / `QuantumInfo/...`, or `Cslib/...`.
  `For*` modules never import component implementations. `ForMathlib` imports only Mathlib
  and its own modules. Other areas use their intended dependencies and appropriate
  `ForMathlib` additions; there is no mandatory chain through all three libraries.
- **Record the reasoning once.** In the destination's reuse/placement record, state the
  searched paths and pinned revision, reused API, missing capability or proposed extension,
  intended home, actual or proposed uses, and unresolved choices. Link from this guide's
  examples; keep detailed searches in that record, or the area's README while empty.

The placement records are [Mathlib](../ForMathlib/docs/UpstreamPlacement.md),
[Physlib](../ForPhyslib/docs/UpstreamPlacement.md) and
[CSlib](../ForCSlib/README.md). Build, axiom and semantic checks follow
[Validation](Validation.md) and the relevant component's validation guide.

## Provisional examples

These examples guide future development. They are candidates or hypothetical illustrations,
not completed applications of this standard or decisions to move the current code.

| Example | Possible placement or split | Work still needed |
| --- | --- | --- |
| **ViCAR candidate:** [relations and two tensors](../ViCAR/Models/Relations.lean), including [indexed products represented by disjoint sums](../ViCAR/Models/RelationsSum.lean) | Native Mathlib `RelCat` structures may fit `ForMathlib`; tensor tags and representation adapters stay in ViCAR. | Check native APIs, develop the useful supplement, and prove structure preservation through the ViCAR bridge. |
| **ViCAR candidate:** [raw hom-setoid interfaces](../ViCAR/Classes/Category.lean) and [setoid constructions](../ViCAR/Models/Setoids.lean) | Reusable supplements may fit `ForMathlib`; source-facing raw data and representative operations may stay in ViCAR. | Compare hom relations, congruences and quotient interfaces; justify any additional abstraction. |
| **Hypothetical example:** representation transport for operators or channels | Linear algebra may fit `ForMathlib`; native quantum results may fit `ForPhyslib`; register-language conventions stay with the component. | Identify a concrete requirement and inspect existing APIs. No new gap is asserted. |
| **Hypothetical example:** compositional preservation of program behavior | Shared transition-system or simulation results may fit `ForCSlib`; a circuit language's interpretation stays with its component. | Establish a useful result fitting existing semantic abstractions. No CSlib addition has been selected. |

As a case is developed, replace the provisional account with links to the resulting API,
its placement rationale, representative uses and validation. Record changes of conclusion too.
Keep the catalogue small and add cases when they clarify a real placement decision.
