"""Coverage regressions, including missing imports and selector omissions."""

import contextlib
import io
import json
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

from scripts.check_audit_coverage import MARKER, check, coverage_errors, source_modules


class AuditCoverageTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.root = Path(self.tmp.name)
        self.write("lakefile.toml", '[[lean_lib]]\nname = "Demo"\n')
        self.write("Demo.lean", "import Demo.Basic\n")
        self.write("Demo/Basic.lean", "def exampleValue := 1\n")

    def write(self, name, text=""):
        path = self.root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)

    def run_report(self, loaded, selected):
        report = {"loaded": loaded, "selected": selected}
        result = subprocess.CompletedProcess([], 0, MARKER + json.dumps(report) + "\n", "")
        with patch("scripts.check_audit_coverage.subprocess.run", return_value=result) as run:
            with contextlib.redirect_stdout(io.StringIO()):
                errors = check(self.root)
            run.assert_called_once()
        return errors

    def test_complete_and_empty_facade(self):
        self.write("Demo/Empty.lean")
        names = ["Demo", "Demo.Basic", "Demo.Empty"]
        self.assertEqual(self.run_report(names, names), [])

    def test_new_source_missing_from_imports(self):
        self.write("Demo/Forgotten.lean")
        self.assertEqual(self.run_report(["Demo", "Demo.Basic"], ["Demo", "Demo.Basic"]),
                         ["Demo.Forgotten: not loaded by the audit entry point"])

    def test_new_component_missing_from_selector(self):
        with (self.root / "lakefile.toml").open("a") as file:
            file.write('[[lean_lib]]\nname = "VyZX"\n')
        self.write("VyZX.lean")
        names = ["Demo", "Demo.Basic"]
        self.assertEqual(self.run_report(names + ["VyZX"], names),
                         ["VyZX: loaded but excluded by the audit selector"])

    def test_unregistered_sources_fail(self):
        self.write("VyZX/Basic.lean")
        _, errors = source_modules(self.root)
        self.assertIn("VyZX/Basic.lean", errors[0])

    def test_independent_and_dependency_files_excluded(self):
        self.write("scripts/Tool.lean")
        self.write(".lake/packages/other/Other.lean")
        names, errors = source_modules(self.root)
        self.assertEqual(names, {"Demo", "Demo.Basic"})
        self.assertEqual(errors, [])

    def test_source_directory_and_roots(self):
        self.write("lakefile.toml", '[[lean_lib]]\nname = "Package"\nsrcDir = "src"\nroots = ["Demo"]\n')
        (self.root / "Demo.lean").unlink()
        (self.root / "Demo/Basic.lean").unlink()
        self.write("src/Demo.lean")
        self.assertEqual(source_modules(self.root), ({"Demo"}, []))

    def test_invalid_reports_rejected(self):
        for report in ({}, {"loaded": [], "selected": ["Demo"]}):
            with self.subTest(report=report), self.assertRaises(ValueError):
                coverage_errors({"Demo"}, report)

    def test_lean_failure_is_not_success(self):
        result = subprocess.CompletedProcess([], 1, "", "Unexpected axiom")
        with patch("scripts.check_audit_coverage.subprocess.run", return_value=result):
            with self.assertRaisesRegex(ValueError, "Unexpected axiom"):
                check(self.root)


if __name__ == "__main__":
    unittest.main()
