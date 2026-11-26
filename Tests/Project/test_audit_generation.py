"""Audit entry generation follows Lake roots while retaining facade coverage checks."""

import contextlib
import io
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

from scripts import check_audit_coverage
from scripts.check_audit_coverage import coverage_errors, source_modules


BEGIN_IMPORTS = "-- BEGIN GENERATED AUDIT IMPORTS"
END_IMPORTS = "-- END GENERATED AUDIT IMPORTS"
AUDIT_HEADER = "/- Audit generation regression fixture. -/\nmodule\n\n"
AUDIT_BODY = (
    "\n\npublic meta import Tests.Project.AuditScope\n"
    "import Lean.Util.CollectAxioms\n\n"
    "-- Handwritten audit implementation remains outside the generated imports.\n"
    "run_cmd pure ()\n"
)


class AuditGenerationTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.root = Path(self.tmp.name)
        self.checkout = Path(__file__).resolve().parents[2]
        self.write_manifest("Demo")
        self.write("Demo.lean", "import Demo.Basic\n")
        self.write("Demo/Basic.lean", "def exampleValue := 1\n")
        self.write("Tests.lean", "import Tests.Project\n")
        self.write("Tests/Project.lean", "import Tests.Project.Axioms\n")
        self.write("Tests/Demo.lean", "import Demo\n")
        self.write("Tests/Project/AuditScope.lean", "-- stale generated selector\n")
        self.write(
            "Tests/Project/Axioms.lean",
            AUDIT_HEADER + BEGIN_IMPORTS + "\nimport Obsolete\n" + END_IMPORTS + AUDIT_BODY,
        )

    def write(self, name, text=""):
        path = self.root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)

    def write_manifest(self, *components):
        libraries = [*components, "Tests"]
        self.write(
            "lakefile.toml",
            "".join(f'[[lean_lib]]\nname = "{name}"\n\n' for name in libraries),
        )

    def run_sync(self, mode, *, success=True):
        result = subprocess.run(
            [sys.executable, "-B", "-m", "scripts.sync_project_audit",
             "--root", str(self.root), mode],
            cwd=self.checkout, text=True, capture_output=True, check=False,
        )
        if success:
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        else:
            self.assertNotEqual(result.returncode, 0, result.stdout + result.stderr)
        return result

    def audit_imports(self):
        text = (self.root / "Tests/Project/Axioms.lean").read_text()
        region = text.split(BEGIN_IMPORTS, 1)[1].split(END_IMPORTS, 1)[0]
        return tuple(re.findall(r"^import ([A-Za-z0-9_.]+)$", region, re.MULTILINE))

    def selector_prefixes(self):
        text = (self.root / "Tests/Project/AuditScope.lean").read_text()
        return set(re.findall(r"`([A-Za-z][A-Za-z0-9_.]*)", text))

    def snapshot(self):
        return {
            path.relative_to(self.root).as_posix(): (path.read_bytes(), path.stat().st_mtime_ns)
            for path in self.root.rglob("*") if path.is_file()
        }

    def run_coverage_preflight(self):
        stdout, stderr = io.StringIO(), io.StringIO()
        script_path = self.root / "scripts/check_audit_coverage.py"
        with patch.object(check_audit_coverage, "__file__", str(script_path)), \
                patch.object(sys, "argv", [str(script_path)]), \
                patch("scripts.check_audit_coverage.subprocess.run") as reporter, \
                contextlib.redirect_stdout(stdout), contextlib.redirect_stderr(stderr):
            result = check_audit_coverage.main()
            reporter.assert_not_called()
        return result, stdout.getvalue() + stderr.getvalue()

    def test_new_component_and_regression_facade_update_both_generated_files(self):
        self.run_sync("--write")
        self.write_manifest("Demo", "NewComponent")
        self.write("NewComponent.lean", "import NewComponent.Basic\n")
        self.write("NewComponent/Basic.lean", "def freshValue := 2\n")
        self.write("Tests/NewComponent.lean", "import NewComponent\n")

        self.run_sync("--write")

        self.assertEqual(self.selector_prefixes(), {"Demo", "NewComponent", "Tests"})
        self.assertEqual(
            set(self.audit_imports()),
            {"Demo", "NewComponent", "Tests.Demo", "Tests.NewComponent"},
        )
        self.run_sync("--check")

    def test_stale_check_reports_failure_without_touching_any_fixture_file(self):
        self.run_sync("--write")
        self.write_manifest("Demo", "NewComponent")
        self.write("NewComponent.lean")
        self.write("Tests/NewComponent.lean")
        before = self.snapshot()

        result = self.run_sync("--check", success=False)

        self.assertEqual(self.snapshot(), before)
        self.assertIn("AuditScope.lean", result.stdout + result.stderr)
        self.assertIn("Axioms.lean", result.stdout + result.stderr)

    def test_write_is_idempotent_and_preserves_handwritten_audit(self):
        self.run_sync("--write")
        before = self.snapshot()

        self.run_sync("--write")

        self.assertEqual(self.snapshot(), before)
        text = (self.root / "Tests/Project/Axioms.lean").read_text()
        self.assertEqual(text.split(BEGIN_IMPORTS, 1)[0], AUDIT_HEADER)
        self.assertEqual(text.split(END_IMPORTS, 1)[1], AUDIT_BODY)
        self.run_sync("--check")

    def test_alternate_roots_and_inherited_source_directory(self):
        self.write(
            "lakefile.toml",
            'srcDir = "src"\n\n'
            '[[lean_lib]]\nname = "Package"\nroots = ["Domain.Core", "Utilities"]\n\n'
            '[[lean_lib]]\nname = "Tests"\nsrcDir = "."\n',
        )
        self.write("src/Domain/Core.lean", "import Domain.Core.Basic\n")
        self.write("src/Domain/Core/Basic.lean")
        self.write("src/Utilities.lean")
        (self.root / "Demo.lean").unlink()
        (self.root / "Demo/Basic.lean").unlink()
        (self.root / "Tests/Demo.lean").unlink()

        self.run_sync("--write")

        self.assertEqual(self.selector_prefixes(), {"Domain.Core", "Utilities", "Tests"})
        self.assertEqual(set(self.audit_imports()), {"Domain.Core", "Utilities"})
        names, errors = source_modules(self.root)
        self.assertEqual(errors, [])
        self.assertIn("Domain.Core.Basic", names)
        self.assertNotIn("Package", names)

    def test_audit_does_not_import_its_own_test_aggregates(self):
        self.write("Tests/Project/Helper.lean")
        self.write("Tests/Independent.lean", "import Demo\n")

        self.run_sync("--write")

        imports = set(self.audit_imports())
        self.assertIn("Tests.Independent", imports)
        self.assertTrue(imports.isdisjoint(
            {"Tests", "Tests.Project", "Tests.Project.Axioms", "Tests.Project.AuditScope"}
        ))
        self.assertNotIn("Tests.Project.Helper", imports)

    def test_staging_root_without_facade_is_selected_without_importing_its_leaves(self):
        self.write_manifest("Demo", "Staging")
        self.write("Staging/Needed.lean", "def foundationalValue := 3\n")

        self.run_sync("--write")

        self.assertEqual(self.selector_prefixes(), {"Demo", "Staging", "Tests"})
        self.assertNotIn("Staging", self.audit_imports())
        self.assertNotIn("Staging.Needed", self.audit_imports())
        self.run_sync("--check")

    def test_renamed_roots_remove_stale_imports_and_selector_prefixes(self):
        self.run_sync("--write")
        self.write_manifest("Replacement")
        (self.root / "Demo.lean").rename(self.root / "Replacement.lean")
        (self.root / "Demo/Basic.lean").unlink()
        (self.root / "Tests/Demo.lean").rename(self.root / "Tests/Replacement.lean")
        self.write("Replacement.lean", "import Replacement.Basic\n")
        self.write("Replacement/Basic.lean")
        self.write("Tests/Replacement.lean", "import Replacement\n")

        self.run_sync("--write")

        self.assertEqual(self.selector_prefixes(), {"Replacement", "Tests"})
        self.assertEqual(set(self.audit_imports()), {"Replacement", "Tests.Replacement"})
        self.run_sync("--check")

    def test_deleted_roots_remove_stale_imports_and_selector_prefixes(self):
        self.run_sync("--write")
        self.write_manifest()
        (self.root / "Demo.lean").unlink()
        (self.root / "Demo/Basic.lean").unlink()
        (self.root / "Tests/Demo.lean").unlink()

        self.run_sync("--write")

        self.assertEqual(self.selector_prefixes(), {"Tests"})
        self.assertEqual(self.audit_imports(), ())
        self.run_sync("--check")

    def test_generation_keeps_forgotten_leaves_and_selector_omissions_detectable(self):
        self.write("Demo/Forgotten.lean", "def omittedValue := 4\n")
        self.write("Tests/Unfacaded/Leaf.lean")

        self.run_sync("--write")

        imports = set(self.audit_imports())
        self.assertNotIn("Demo.Forgotten", imports)
        self.assertNotIn("Tests.Unfacaded.Leaf", imports)
        expected, errors = source_modules(self.root)
        self.assertEqual(errors, [])
        loaded = sorted(expected - {"Demo.Forgotten"})
        self.assertEqual(
            coverage_errors(expected, {"loaded": loaded, "selected": loaded}),
            ["Demo.Forgotten: not loaded by the audit entry point"],
        )
        self.assertEqual(
            coverage_errors(expected, {"loaded": sorted(expected), "selected": loaded}),
            ["Demo.Forgotten: loaded but excluded by the audit selector"],
        )

    def test_coverage_cli_rejects_stale_generation_before_running_reporter(self):
        self.run_sync("--write")
        self.write_manifest("Demo", "NewComponent")
        self.write("NewComponent.lean")
        before = self.snapshot()

        result, output = self.run_coverage_preflight()

        self.assertNotEqual(result, 0, output)
        self.assertIn("AuditScope.lean", output)
        self.assertIn("Axioms.lean", output)
        self.assertEqual(self.snapshot(), before)

    def test_coverage_cli_rejects_missing_source_even_when_old_artifact_exists(self):
        self.run_sync("--write")
        (self.root / "Tests/Project/AuditScope.lean").unlink()
        self.write(".lake/build/lib/lean/Tests/Project/AuditScope.olean", "old artifact\n")
        before = self.snapshot()

        result, output = self.run_coverage_preflight()

        self.assertNotEqual(result, 0, output)
        self.assertIn("AuditScope.lean", output)
        self.assertEqual(self.snapshot(), before)

    def test_distinct_source_files_cannot_collapse_to_one_canonical_module(self):
        self.write(
            "lakefile.toml",
            '[[lean_lib]]\nname = "PackageA"\nsrcDir = "a"\nroots = ["Shared"]\n\n'
            '[[lean_lib]]\nname = "PackageB"\nsrcDir = "b"\nroots = ["Shared"]\n\n'
            '[[lean_lib]]\nname = "Tests"\n',
        )
        (self.root / "Demo.lean").unlink()
        (self.root / "Demo/Basic.lean").unlink()
        (self.root / "Tests/Demo.lean").unlink()
        self.write("a/Shared.lean")
        self.write("b/Shared.lean")

        _, errors = source_modules(self.root)

        self.assertTrue(errors, "Two physical source files must not silently become one module")
        self.assertIn("Shared", "\n".join(errors))

    def test_same_physical_file_matching_overlapping_roots_is_not_a_collision(self):
        self.write(
            "lakefile.toml",
            '[[lean_lib]]\nname = "Demo"\n\n'
            '[[lean_lib]]\nname = "SharedView"\nroots = ["Demo.Basic"]\n\n'
            '[[lean_lib]]\nname = "Tests"\n',
        )

        names, errors = source_modules(self.root)

        self.assertEqual(errors, [])
        self.assertIn("Demo.Basic", names)

    def test_test_source_directory_places_both_generated_outputs_at_registered_home(self):
        self.write(
            "lakefile.toml",
            '[[lean_lib]]\nname = "Demo"\n\n'
            '[[lean_lib]]\nname = "Tests"\nsrcDir = "checks"\n',
        )
        (self.root / "checks").mkdir()
        (self.root / "Tests").rename(self.root / "checks/Tests")
        (self.root / "Tests.lean").rename(self.root / "checks/Tests.lean")

        self.run_sync("--write")

        scope_path = self.root / "checks/Tests/Project/AuditScope.lean"
        audit_path = self.root / "checks/Tests/Project/Axioms.lean"
        self.assertIn("`Demo", scope_path.read_text())
        self.assertIn("import Tests.Demo", audit_path.read_text())
        self.assertFalse((self.root / "Tests/Project/AuditScope.lean").exists())
        self.assertFalse((self.root / "Tests/Project/Axioms.lean").exists())
        self.run_sync("--check")


if __name__ == "__main__":
    unittest.main()
