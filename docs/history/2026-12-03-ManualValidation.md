# Manual full and component validation

This change starts from main commit `59a97670abfc21118df6468508324fcf1f4ba452`, tree
`8246a116e592f43eab55f1db7c61419b70e01c7e`. It is independent of the unmerged TensorLean T6
work. Current commands and scope are maintained in
[manual CI validation](../Validation.md#manual-ci-validation).

## Implemented behavior

There are two manual GitHub Actions entries: full validation with branch selection, and
component validation with branch plus one of the eight registered implementation components.
There are no regression, runtime or heavyweight switches. Component regressions are fixed
inputs. The component entry calls the full workflow as a reusable workflow, sharing setup
and applicable check commands. Neither workflow has an automatic event trigger.

Full mode retains all previous build, serial kernel-certificate, audit/coverage, frontend
and actual-output steps. Component mode builds the chosen implementation/regression facades,
requires every owning source module to be loaded and selected, and audits every imported
project dependency. Existing ViCAR tests reuse VyZX regression helpers; these legitimate
imports remain included. Accidentally importing the global test/audit entries is rejected.

`AuditCore.lean` extracts the existing checker without changing its allowed axioms or shared
native dependency traversal. The full entry keeps its complete generated imports; component
drivers use the same checker with a fresh legacy import view, preserving private declarations.
The new drivers are temporary script files, excluded from project source discovery and
removed after each run. Local completion requirements are unchanged.

## Validation

Both workflow YAML files and the embedded summary Python parse successfully. Thirty-one
Python regressions pass, including source omissions, dependency selection omissions,
cross-component regression reuse, global-entry rejection, a fresh reporter invocation,
failure propagation, component-menu agreement and manual-only triggers. All eight component
facades also passed a preliminary source-import reachability scan for their owning modules.

The full default build passed with 10,162 jobs and 27,475 audited project declarations,
allowing only `propext`, `Classical.choice` and `Quot.sound`. The independent minimal component
fixture built and passed the actual CLI audit, checking six project declarations across
four loaded project modules. Adding `axiom forbiddenFixture : False` to that independent
fixture caused the actual component CLI to exit with status 1 and report the unexpected axiom.
Full fresh coverage passed with all 1,001 project source modules loaded and selected, followed
by all 31 Python regressions. A final bare `lake build` also passed on the committed source.

The actual `scripts.check_component QWIRE` run passed its explicit build (7,913 jobs), freshly
audited 4,564 imported project declarations and covered all 76 owning implementation/regression
modules. Its imported project closure contained 85 modules and no `Tests`, `Tests.Project`
or `Tests.Project.Axioms` entry. The temporary reporter was removed after success.

Additional concurrent cold-QWIRE and ViCAR-audit probes were interrupted to release resources;
they are not counted as passed checks. Their scoped builds had respectively made partial
progress and completed, but neither run produced a final fresh audit result.

No GitHub-hosted run has been started as part of this change. The manual buttons become
available after the workflow files reach the default branch; existing branches need those
files synchronized before they can use the new entry points.
