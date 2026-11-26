"""Read the authoritative Lake library roots and discover project source modules."""

from __future__ import annotations

from dataclasses import dataclass
import os
from pathlib import Path
import tomllib


@dataclass(frozen=True)
class Library:
    name: str
    src_dir: Path
    roots: tuple[str, ...]


def _module_name(value: object) -> str:
    if not isinstance(value, str) or not value or not all(
        part.replace("'", "_").isidentifier() for part in value.split(".")
    ):
        raise ValueError(f"Unsupported Lean module name: {value!r}")
    return value


def load_libraries(root: Path) -> tuple[Library, ...]:
    """Read names, source directories and explicit/default roots from lakefile.toml."""
    config = tomllib.loads((root / "lakefile.toml").read_text())
    entries = config.get("lean_lib", [])
    if not isinstance(entries, list) or not entries:
        raise ValueError("No project Lean libraries registered in lakefile.toml")
    libraries = []
    for entry in entries:
        if not isinstance(entry, dict):
            raise ValueError("Invalid Lean library entry in lakefile.toml")
        name = _module_name(entry.get("name"))
        directory = entry.get("srcDir", config.get("srcDir", "."))
        if not isinstance(directory, str):
            raise ValueError(f"Unsupported source directory: {directory!r}")
        src = Path(directory)
        if src.is_absolute() or ".." in src.parts:
            raise ValueError(f"Unsupported source directory: {src}")
        roots = entry.get("roots", [name])
        if not isinstance(roots, list) or not roots:
            raise ValueError(f"No module roots registered for Lean library {name}")
        libraries.append(Library(name, src, tuple(_module_name(value) for value in roots)))
    return tuple(libraries)


def registered_roots(root: Path) -> tuple[str, ...]:
    """Return the deterministic namespace prefixes selected by the project audit."""
    return tuple(sorted({name for lib in load_libraries(root) for name in lib.roots}))


def contains_module(prefix: str, module: str) -> bool:
    return module == prefix or module.startswith(prefix + ".")


def module_source(root: Path, module: str, libraries: tuple[Library, ...] | None = None) -> Path:
    """Resolve one module through its registered source directory, rejecting ambiguity."""
    owners = load_libraries(root) if libraries is None else libraries
    paths = {
        root / lib.src_dir / Path(*module.split(".")).with_suffix(".lean")
        for lib in owners
        if any(contains_module(prefix, module) for prefix in lib.roots)
    }
    if len(paths) != 1:
        raise ValueError(f"{module}: module has no unique registered source path")
    return paths.pop()


def source_modules(root: Path) -> tuple[set[str], list[str]]:
    """Reject unregistered sources and different files claiming the same module name."""
    libraries = load_libraries(root)
    modules: dict[str, Path] = {}
    errors = []
    for directory, subdirs, files in os.walk(root):
        parent = Path(directory)
        subdirs[:] = sorted(
            name for name in subdirs
            if not name.startswith(".") and not (parent == root and name == "scripts")
        )
        for filename in sorted(files):
            if not filename.endswith(".lean") or filename.startswith("."):
                continue
            relative = (parent / filename).relative_to(root)
            names = set()
            for lib in libraries:
                try:
                    module = ".".join(relative.relative_to(lib.src_dir).with_suffix("").parts)
                except ValueError:
                    continue
                if any(contains_module(prefix, module) for prefix in lib.roots):
                    names.add(module)
            if len(names) != 1:
                errors.append(f"{relative}: source has no unique registered library module")
                continue
            module = names.pop()
            previous = modules.get(module)
            if previous is not None and previous != relative:
                errors.append(f"{module}: multiple source files: {previous}, {relative}")
            else:
                modules[module] = relative
    if not modules:
        errors.append("No project source modules found")
    return set(modules), errors
