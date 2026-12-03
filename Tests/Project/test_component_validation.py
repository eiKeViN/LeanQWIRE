"""Component coverage must retain dependencies without silently loading all regressions."""

import contextlib
import io
import json
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

from scripts.check_component import check, component_errors, component_scope, components, reporter
from scripts.check_audit_coverage import MARKER


class ComponentValidationTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.root = Path(self.tmp.name)
        self.write("lakefile.toml", '\n'.join(
            f'[[lean_lib]]\nname = "{n}"\n' for n in ("Demo", "Other", "ForMathlib", "Tests")))
        for name in ("Demo.lean", "Demo/Basic.lean", "Other.lean", "Tests/Demo.lean",
                     "Tests/Demo/Use.lean", "ForMathlib/Support.lean"):
            self.write(name)
        (self.root / "scripts").mkdir()
        self.expected = {"Demo", "Demo.Basic", "Tests.Demo", "Tests.Demo.Use"}

    def write(self, name, text=""):
        p = self.root / name
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(text)

    def report(self, extra=()):
        names = sorted(self.expected | set(extra))
        return {"loaded": names, "selected": names.copy()}

    def test_only_libraries_with_owning_regressions_are_components(self):
        self.assertEqual(components(self.root), ("Demo",))
        self.assertEqual(component_scope(self.root, "Demo"), self.expected)
        with self.assertRaises(ValueError):
            component_scope(self.root, "Demo; echo arbitrary")

    def test_new_unimported_component_leaf_is_not_silently_ignored(self):
        self.write("Demo/Forgotten.lean")
        expected = component_scope(self.root, "Demo")
        errors = component_errors(expected, self.report(), expected, "Demo")
        self.assertIn("Demo.Forgotten: not loaded by the audit entry point", errors)

    def test_all_imported_project_dependencies_are_audited(self):
        report = self.report({"ForMathlib.Support", "Other"})
        discovered = self.expected | {"ForMathlib.Support", "Other"}
        self.assertEqual(component_errors(self.expected, report, discovered, "Demo"), [])
        report["selected"].remove("Other")
        self.assertIn("Other: imported project dependency omitted from audit",
                      component_errors(self.expected, report, discovered, "Demo"))

    def test_global_test_entry_is_rejected(self):
        for name in ("Tests", "Tests.Project", "Tests.Project.Axioms"):
            with self.subTest(name=name):
                self.assertTrue(component_errors(self.expected, self.report({name}),
                                                 self.expected | {name}, "Demo"))

    def test_reused_regression_dependencies_are_allowed_and_audited(self):
        # ViCAR consumers legitimately reuse Tests.VyZX.Semantics.
        names = self.expected | {"Tests.Other.Semantics"}
        report = self.report({"Tests.Other.Semantics"})
        self.assertEqual(component_errors(self.expected, report, names, "Demo"), [])
        report["selected"].remove("Tests.Other.Semantics")
        self.assertTrue(component_errors(self.expected, report, names, "Demo"))

    def test_reporter_keeps_private_import_view_and_never_imports_full_audit(self):
        driver = reporter("Demo")
        self.assertFalse(driver.startswith("module"))
        self.assertIn("import Tests.Project.AuditCore\n", driver)
        self.assertNotIn("import Tests.Project.Axioms\n", driver)
        self.assertNotIn("import Tests\n", driver)
        self.assertIn("Tests.Project.auditEnvironment", driver)

    def test_fresh_audit_runs_after_component_and_test_build(self):
        output = MARKER + json.dumps(self.report()) + "\n"
        calls = [subprocess.CompletedProcess([], 0), subprocess.CompletedProcess([], 0, output, "")]
        with patch("scripts.check_component.subprocess.run", side_effect=calls) as run:
            with contextlib.redirect_stdout(io.StringIO()):
                check(self.root, "Demo")
        self.assertEqual(run.call_count, 2)
        self.assertEqual(run.call_args_list[0].args[0],
                         ["lake", "build", "+Demo", "+Tests.Demo", "+Tests.Project.AuditCore"])
        self.assertEqual(run.call_args_list[1].args[0][:3], ["lake", "env", "lean"])
        self.assertEqual(list((self.root / "scripts").glob("ComponentAudit_*.lean")), [])

    def test_forbidden_axiom_failure_is_not_a_coverage_success(self):
        calls = [subprocess.CompletedProcess([], 0),
                 subprocess.CompletedProcess([], 1, "", "Unexpected axiom")]
        with patch("scripts.check_component.subprocess.run", side_effect=calls):
            with self.assertRaisesRegex(ValueError, "Unexpected axiom"):
                check(self.root, "Demo")

    def test_workflow_menu_matches_authoritative_component_roots(self):
        root = Path(__file__).resolve().parents[2]
        workflow = (root / ".github/workflows/component.yml").read_text()
        options = workflow.split("        options:\n", 1)[1].split("\npermissions:", 1)[0]
        names = tuple(line.strip()[2:] for line in options.splitlines()
                      if line.strip().startswith("- "))
        self.assertEqual(set(names), set(components(root)))
        for filename in ("lean.yml", "component.yml"):
            text = (root / ".github/workflows" / filename).read_text()
            self.assertIn("  workflow_dispatch:", text)
            for event in ("push", "pull_request", "schedule", "workflow_run"):
                self.assertNotIn(f"\n  {event}:", text)
        self.assertIn("uses: ./.github/workflows/lean.yml", workflow)


if __name__ == "__main__":
    unittest.main()
