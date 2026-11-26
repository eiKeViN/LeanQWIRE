"""Compare project source modules with freshly loaded Lean axiom-audit metadata."""

from __future__ import annotations

import json
from pathlib import Path
import subprocess
import sys

from scripts.project_sources import source_modules


MARKER = "AUDIT_COVERAGE_JSON:"


def coverage_errors(expected: set[str], report: dict) -> list[str]:
    if not isinstance(report, dict):
        raise ValueError("Lean audit report must be an object")
    for field in ("loaded", "selected"):
        if not isinstance(report.get(field), list) or not all(
            isinstance(name, str) for name in report[field]
        ):
            raise ValueError(f"Invalid Lean report field: {field}")
    loaded, selected = set(report["loaded"]), set(report["selected"])
    if not selected <= loaded:
        raise ValueError("Selected modules are not a subset of loaded modules")
    return [
        f"{name}: not loaded by the audit entry point"
        if name not in loaded
        else f"{name}: loaded but excluded by the audit selector"
        for name in sorted(expected)
        if name not in loaded or name not in selected
    ]


def check(root: Path) -> list[str]:
    expected, errors = source_modules(root)
    if errors:
        return errors
    # Always execute Lean: cached build logs or saved JSON cannot establish current coverage.
    result = subprocess.run(
        ["lake", "env", "lean", "scripts/ReportAuditCoverage.lean"],
        cwd=root, text=True, capture_output=True, check=False,
    )
    if result.returncode:
        raise ValueError(f"Lean audit reporter failed:\n{result.stdout}{result.stderr}")
    rows = [line[len(MARKER):] for line in result.stdout.splitlines() if line.startswith(MARKER)]
    if len(rows) != 1:
        raise ValueError("Expected exactly one fresh Lean audit coverage report")
    errors = coverage_errors(expected, json.loads(rows[0]))
    if not errors:
        print(f"Audit coverage checked: {len(expected)} project source modules loaded and selected")
    return errors


def main() -> int:
    from scripts.sync_project_audit import synchronize

    root = Path(__file__).resolve().parents[1]
    try:
        errors = synchronize(root)
        if not errors:
            errors = check(root)
    except (ValueError, OSError) as error:
        errors = [str(error)]
    for error in errors:
        print(error, file=sys.stderr)
    return int(bool(errors))


if __name__ == "__main__":
    sys.exit(main())
