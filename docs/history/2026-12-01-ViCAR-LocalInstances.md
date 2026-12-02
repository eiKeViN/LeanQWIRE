# ViCAR local-instance cleanup

Baseline: PR #21 at
[`afdea6c`](https://github.com/eiKeViN/LeanQWIRE/commit/afdea6c59c7bad4073bf967e2ebbc536c63d7076).
The scope is ViCAR, all `ForMathlib` implementations and their matching regression
suites. Other components' concurrent working changes are preserved and excluded
from this cleanup's commit and validation snapshot.

## Intent and implementation

The pinned [Mathlib linter](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Tactic/Linter/HaveILetI.lean)
explains that ordinary `let`/`have` already participate in Lean 4 instance synthesis;
`letI`/`haveI` additionally inline the value. Thus removing the `I` alone would not
remove a local instance. Mathlib's
[proof cleanup](https://github.com/leanprover-community/mathlib4/pull/41708) deliberately
left data definitions outside its mechanical replacement, because inlining can affect
compiled definitions. This cleanup checks data constructors and selected structures
individually, as well as proof syntax.

| Area | Previous `letI` | Result and actual instance changes |
| --- | ---: | --- |
| Raw monoidal classes, coherence, Type sum model and monoidal tests | 14 | 0. Source constructors receive selected structures explicitly, eliminating all eight source bindings. Six repeated test bindings become two section-local selections. |
| Source relation models | 25 | 0. The 25 inline selections and four ordinary `let` setups become five registrations of existing values in narrow sections. Sum symmetry directly invokes the native constructor. Three anonymous test-instance wrappers are replaced by attributes on their original values. |
| Native RelCat monoidal/distributivity leaves | 5 | 0. Three constructor bindings disappear; a statement/body duplicate sum choice becomes one theorem-local selection. The required zero-absorption preservation fact uses ordinary `have`. |
| Setoid product symmetry | 2 | 0. Both bindings disappear through explicit native Cartesian/symmetry constructor arguments. A separate compiled probe proves equality with the previous definition by `rfl`. |
| Total | **46** | **0** `letI` or `haveI` remain in the scoped Lean implementations and regressions. |

The raw braiding and symmetry class types name `M.monoidalCategory` directly.
Their constructors explicitly receive that structure and the chosen braided parent;
the surrounding context cannot choose a different tensor. Structural interpretation
likewise passes its selected tensor directly into Mathlib's free-monoidal projection.
The native RelCat and Type-sum constructors receive their actual structural record
as a direct argument, retaining their carrier and arrow computations.

The source product interpretation shares one native product selection, with smaller
subsections for its source structural record and native braiding. Those attributes end
with their owning sections. Native RelCat retains two explicitly named tensors and
has no global monoidal choice. Necessary local property evidence and coherent local
structure choices remain; the result is not a ban on all local instances.

The [shared quality guide](../LeanCodeQuality.md#proofs-and-automation) now records
this distinction and asks for inference/redundancy checks before adding a local instance.
No linter is disabled and no replacement inlining convention is introduced.

## Semantic evidence

Existing tensor, braiding, associator, distributivity and quotient bridge computations
still compile. `Tests/ViCAR/Relations.lean` additionally rejects global instance leakage
after the product section and rejects product-interpretation monoidality when native
RelCat instead selects the sum tensor.

The new [InstanceSelection suite](../../Tests/ViCAR/InstanceSelection.lean) verifies by
`rfl` that native product and sum have distinct carrier formulas and singleton/empty
units. It then builds both raw tensors over exactly the same underlying category data.
With an opposite tensor locally installed on the quotient, structural interpretation
still evaluates with its own selected tensor, while ordinary categorical notation uses
the ambient one. This checks the structure-selection boundary after removing inlining.

Independent review found no semantic or instance-scope defect. Focused suites for the
four implementation groups passed without warnings. Source-law assumptions, representative
relations, public names and dependency/toolchain revisions are unchanged. No performance
improvement is claimed from keyword counts.

## Whole-project validation

The exact [code snapshot](https://github.com/eiKeViN/LeanQWIRE/commit/a923534e101cff7665e3ee21621f96c4c93eaaf7)
was validated in an isolated checkout with separate project build outputs and the original
pinned compiler, invoked serially. This excludes other components' parallel edits; a
later documentation-only commit does not change its Lean sources.

| Check | Result |
| --- | --- |
| Default `lake build`, all configured targets | Passed, 9,935 jobs. |
| Transitive axiom audit | Passed for 24,976 imported project declarations; only `propext`, `Classical.choice`, `Quot.sound`. |
| Fresh audit coverage | All 895 project source modules loaded and selected, including `InstanceSelection`. |
| Generated audit wiring and Python regressions | `sync_project_audit --check` and all 22 Python tests passed. |
| Targeted `simpNF` | All eight changed implementation modules passed. |
| Local-instance syntax and scopes | No `letI`/`haveI` remains in the stated implementation/test scope; semantic selection and negative inference regressions passed. |
| Documentation and whitespace | Changed relative Markdown targets resolve; `git diff --check` passes. |

The module count increases by one for the selection regression. Existing warnings in
unrelated components are outside this cleanup; the focused suites and targeted linters
pass without warnings. Toolchain/dependency pins are unchanged, and no proof hole,
additional axiom, `native_decide`, linter suppression or global tensor choice was added.
