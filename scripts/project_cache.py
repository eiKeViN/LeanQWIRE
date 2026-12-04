"""Describe compatible project build caches; cached artifacts never replace validation."""

from __future__ import annotations

import argparse
from dataclasses import dataclass
import hashlib
import json
import os
from pathlib import Path
import platform

from scripts.check_component import components


PINS = ("lean-toolchain", "lakefile.toml", "lake-manifest.json")
SOURCE_SUFFIXES = {
    ".lean", ".py", ".c", ".cpp", ".h", ".hpp", ".json", ".toml", ".yml", ".yaml",
    ".js", ".mjs", ".cjs", ".ts", ".tsx", ".mts", ".cts", ".css", ".html",
}
EXCLUDED_DIRECTORIES = {"docs", "node_modules", "dist", "build", "__pycache__"}
# This checked-in bundle is an actual Lean `include_str` input in ViCAR.Display.Panel.
# Other generated dist files remain excluded.
EMBEDDED_INPUTS = ("ViCAR/widget/dist/diagram.js",)


@dataclass(frozen=True)
class CachePlan:
    key: str
    restore_keys: tuple[str, ...]
    compatibility: str
    sources: str


def _fingerprint(root: Path, names: list[str]) -> str:
    """Hash names and bytes, including additions/deletions rather than only file contents."""
    digest = hashlib.sha256()
    for name in sorted(names):
        content = (root / name).read_bytes()
        digest.update(name.encode() + b"\0" + str(len(content)).encode() + b"\0" + content)
    return digest.hexdigest()


def embedded_fingerprint(root: Path) -> str:
    """Track external Lean inputs which the pinned include_str does not put in Lake traces."""
    digest = hashlib.sha256()
    for name in EMBEDDED_INPUTS:
        digest.update(name.encode() + b"\0")
        path = root / name
        if path.is_file():
            content = path.read_bytes()
            digest.update(b"present\0" + str(len(content)).encode() + b"\0" + content)
        else:
            digest.update(b"missing\0")
    return digest.hexdigest()


def source_files(root: Path) -> list[str]:
    """Build/verification inputs, including checked-in assets embedded in Lean modules."""
    names = []
    for directory, subdirs, files in os.walk(root):
        parent = Path(directory)
        subdirs[:] = sorted(name for name in subdirs
                           if not name.startswith(".") and name not in EXCLUDED_DIRECTORIES)
        # Workflows are the sole hidden-directory inputs; add them explicitly below.
        names.extend((parent / name).relative_to(root).as_posix() for name in files
                     if not name.startswith(".") and Path(name).suffix in SOURCE_SUFFIXES)
    workflows = root / ".github" / "workflows"
    if workflows.is_dir():
        names.extend(p.relative_to(root).as_posix() for p in workflows.iterdir()
                     if p.is_file() and p.suffix in {".yml", ".yaml"})
    names.extend(name for name in EMBEDDED_INPUTS if (root / name).is_file())
    return sorted(set(names) | set(PINS))


def runner_platform() -> str:
    """Separate OS/architecture and Linux releases, including native build artifacts."""
    release = platform.freedesktop_os_release() if platform.system() == "Linux" else {}
    return json.dumps({
        "os": os.environ.get("RUNNER_OS", platform.system()),
        "arch": os.environ.get("RUNNER_ARCH", platform.machine()),
        "distribution": release.get("ID", ""),
        "release": release.get("VERSION_ID", platform.release()),
    }, sort_keys=True)


def cache_plan(root: Path, scope: str, platform_id: str) -> CachePlan:
    """Keep full/component saves distinct and restore only compatible pins and embedded data."""
    if scope != "all" and scope not in components(root):
        raise ValueError(f"Unknown component: {scope}")
    platform_hash = hashlib.sha256(platform_id.encode()).hexdigest()[:24]
    pins = _fingerprint(root, list(PINS))
    embedded = embedded_fingerprint(root)
    prefix = f"leanqwire-project-v1-{platform_hash}-{pins}-{embedded}-"
    sources = _fingerprint(root, source_files(root))
    key = f"{prefix}{scope}-{sources}"
    if scope == "all":
        restore = (prefix + "all-",)
    else:
        # A full cache may warm a component, but a component cache never warms a full run.
        restore = (prefix + "all-" + sources, prefix + scope + "-", prefix + "all-")
    return CachePlan(key, restore, prefix, sources)


def write_github_outputs(plan: CachePlan, output: Path) -> None:
    """Action inputs are generated from validated scope names and hexadecimal hashes."""
    delimiter = "LEANQWIRE_PROJECT_RESTORE_KEYS"
    with output.open("a", encoding="utf-8") as stream:
        stream.write(f"key={plan.key}\nrestore-keys<<{delimiter}\n")
        stream.write("\n".join(plan.restore_keys) + f"\n{delimiter}\n")


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("scope", help="all or one component from the manual menu")
    parser.add_argument("--github-output", type=Path)
    args = parser.parse_args()
    root = Path(__file__).resolve().parents[1]
    try:
        plan = cache_plan(root, args.scope, runner_platform())
    except (OSError, ValueError) as error:
        parser.error(str(error))
    if args.github_output:
        write_github_outputs(plan, args.github_output)
    print(json.dumps({"key": plan.key, "restore_keys": plan.restore_keys}))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
