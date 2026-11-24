"""Compare project source modules with freshly loaded Lean axiom-audit metadata."""

from __future__ import annotations

import json
from pathlib import Path
import subprocess
import sys
import tomllib


MARKER = "AUDIT_COVERAGE_JSON:"


def source_modules(root: Path) -> tuple[set[str], list[str]]:
    """Use Lake library roots; reject unregistered sources rather than overlooking them."""
    config = tomllib.loads((root / "lakefile.toml").read_text())
    libraries = config.get("lean_lib", [])
    if not libraries:
        raise ValueError("No project Lean libraries registered in lakefile.toml")
    owners = []
    for lib in libraries:
        src = Path(lib.get("srcDir", config.get("srcDir", ".")))
        if src.is_absolute() or ".." in src.parts:
            raise ValueError(f"Unsupported source directory: {src}")
        owners.append((src, lib.get("roots", [lib["name"]])))
    expected: set[str] = set()
    errors = []
    for path in sorted(root.rglob("*.lean")):
        relative = path.relative_to(root)
        # Independent programs are not project libraries. Hidden trees include Lake/dependencies.
        if relative.parts[0] == "scripts" or any(p.startswith(".") for p in relative.parts):
            continue
        names = set()
        for src, roots in owners:
            try:
                module = ".".join(relative.relative_to(src).with_suffix("").parts)
            except ValueError:
                continue
            if any(module == name or module.startswith(name + ".") for name in roots):
                names.add(module)
        if len(names) != 1:
            errors.append(f"{relative}: source has no unique registered library module")
        else:
            expected.update(names)
    if not expected:
        errors.append("No project source modules found")
    return expected, errors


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
    try:
        errors = check(Path(__file__).resolve().parents[1])
    except (ValueError, OSError) as error:
        errors = [str(error)]
    for error in errors:
        print(error, file=sys.stderr)
    return int(bool(errors))


if __name__ == "__main__":
    sys.exit(main())
