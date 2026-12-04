"""Build one component and its regressions, then audit their actual imported project closure."""

from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import subprocess
import tempfile

from scripts.check_audit_coverage import MARKER, coverage_errors
from scripts.project_sources import contains_module, load_libraries, module_source, source_modules


def components(root: Path) -> tuple[str, ...]:
    """Select implementation libraries with an owning regression facade."""
    return tuple(lib.name for lib in load_libraries(root)
                 if lib.name != "Tests" and not lib.name.startswith("For")
                 and module_source(root, lib.name).is_file()
                 and module_source(root, "Tests." + lib.name).is_file())


def component_scope(root: Path, component: str) -> set[str]:
    if component not in components(root):
        raise ValueError(f"Unknown component: {component}")
    discovered, errors = source_modules(root)
    if errors:
        raise ValueError("\n".join(errors))
    return {name for name in discovered
            if contains_module(component, name) or contains_module("Tests." + component, name)}


def component_errors(expected: set[str], report: dict, discovered: set[str],
                     component: str) -> list[str]:
    """Require full component coverage and audit every imported project dependency."""
    errors = coverage_errors(expected, report)
    loaded, selected = set(report["loaded"]), set(report["selected"])
    errors.extend(f"{name}: imported project dependency omitted from audit"
                  for name in sorted((loaded & discovered) - selected))
    for name in sorted(loaded):
        if name in {"Tests", "Tests.Project", "Tests.Project.Axioms"}:
            errors.append(f"{name}: component audit pulled in the full-project entry")
    return errors


def reporter(component: str) -> str:
    # Legacy import view intentionally preserves private declarations, like the full reporter.
    return f'''import {component}
import Tests.{component}
import Tests.Project.AuditCore

open Lean Elab Command in
run_cmd do
  Tests.Project.auditEnvironment
  let env ← getEnv
  let loaded := env.header.moduleNames
  let selected := loaded.filter Tests.Project.isAuditedModule
  let report := Json.mkObj [
    ("loaded", toJson (loaded.map Name.toString)),
    ("selected", toJson (selected.map Name.toString))]
  IO.println s!"{MARKER}{{report.compress}}"
'''


def check(root: Path, component: str) -> dict:
    expected = component_scope(root, component)
    discovered, _ = source_modules(root)
    subprocess.run(["lake", "build", "+" + component, "+Tests." + component,
                    "+Tests.Project.AuditCore"], cwd=root, check=True)
    # scripts/ is excluded from project source discovery; the temporary driver is not a source.
    with tempfile.NamedTemporaryFile(mode="w", suffix=".lean", prefix="ComponentAudit_",
                                     dir=root / "scripts", encoding="utf-8") as driver:
        driver.write(reporter(component))
        driver.flush()
        result = subprocess.run(["lake", "env", "lean", driver.name], cwd=root,
                                text=True, capture_output=True, check=False)
    if result.returncode:
        raise ValueError(f"Component audit failed:\n{result.stdout}{result.stderr}")
    rows = [line[len(MARKER):] for line in result.stdout.splitlines() if line.startswith(MARKER)]
    if len(rows) != 1:
        raise ValueError("Expected exactly one fresh component audit report")
    report = json.loads(rows[0])
    errors = component_errors(expected, report, discovered, component)
    if errors:
        raise ValueError("\n".join(errors))
    for line in result.stdout.splitlines():
        if not line.startswith(MARKER):
            print(line)
    project_loaded = sorted(set(report["loaded"]) & discovered)
    summary = {"component": component, "component_modules": len(expected),
               "audited_project_modules": project_loaded,
               "regressions": "included", "scope": "component and imported dependencies"}
    print(json.dumps(summary))
    return summary


def main() -> int:
    root = Path(__file__).resolve().parents[1]
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("component", choices=components(root))
    args = parser.parse_args()
    try:
        summary = check(root, args.component)
        if path := os.environ.get("GITHUB_STEP_SUMMARY"):
            with Path(path).open("a") as output:
                output.write(f"### Component audit passed: {args.component}\n\n"
                             f"Owning source/regression modules covered: {summary['component_modules']}. "
                             f"Imported project modules audited: "
                             f"{len(summary['audited_project_modules'])}.\n\n")
    except (ValueError, OSError, subprocess.CalledProcessError) as error:
        parser.exit(1, str(error) + "\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
