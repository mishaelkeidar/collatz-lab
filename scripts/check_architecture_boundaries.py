#!/usr/bin/env python3
"""Static enforcement for Python imports across repository architecture layers."""
from __future__ import annotations

import argparse
import ast
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
POLICY_PATH = ROOT / "research" / "contracts" / "architecture-boundaries.json"


def _path_layer(path: Path, root: Path, source_roots: list[dict]) -> str | None:
    try:
        relative = path.resolve().relative_to(root.resolve())
    except ValueError:
        return None
    for entry in sorted(source_roots, key=lambda item: len(Path(item["path"]).parts), reverse=True):
        prefix = Path(entry["path"])
        if relative == prefix or prefix in relative.parents:
            return entry["layer"]
    return None


def imported_targets(source: str, path: Path, root: Path, source_roots: list[dict]) -> list[tuple[int, str]]:
    """Return (line, target layer) for absolute and resolvable relative imports."""
    tree = ast.parse(source)
    targets: list[tuple[int, str]] = []
    module_roots = {Path(item["path"]).parts[0]: item["layer"] for item in source_roots}
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                layer = module_roots.get(alias.name.split(".", 1)[0])
                if layer:
                    targets.append((node.lineno, layer))
        elif isinstance(node, ast.ImportFrom):
            if node.level == 0:
                if node.module:
                    layer = module_roots.get(node.module.split(".", 1)[0])
                    if layer:
                        targets.append((node.lineno, layer))
                continue
            # Resolve relative imports against the file's package directory.
            try:
                package_dir = path.resolve().parent
                base = package_dir
                for _ in range(node.level - 1):
                    base = base.parent
                target_path = base
                if node.module:
                    target_path = target_path.joinpath(*node.module.split("."))
                layer = _path_layer(target_path, root, source_roots)
                if layer:
                    targets.append((node.lineno, layer))
            except (OSError, ValueError):
                continue
    return targets


def inspect_file(path: Path, layer: str, policy: dict, root: Path = ROOT) -> list[str]:
    source_roots = policy["python_source_roots"]
    allowed = set(policy["layers"][layer]["may_depend_on"])
    try:
        imports = imported_targets(path.read_text(encoding="utf-8"), path, root, source_roots)
    except (SyntaxError, UnicodeDecodeError) as error:
        return [f"{path}: unable to parse Python source: {error}"]
    return [
        f"{path}:{line}: {layer} may not depend on architectural layer {target}"
        for line, target in imports if target not in allowed
    ]


def scan_repository(root: Path = ROOT, policy: dict | None = None) -> list[str]:
    if policy is None:
        policy = json.loads((root / "research/contracts/architecture-boundaries.json").read_text(encoding="utf-8"))
    problems: list[str] = []
    for entry in policy["python_source_roots"]:
        layer = entry["layer"]
        layer_root = root / entry["path"]
        if not layer_root.is_dir():
            continue
        for path in sorted(layer_root.rglob("*.py")):
            if "__pycache__" in path.parts or path.name.startswith("test_"):
                continue
            problems.extend(inspect_file(path, layer, policy, root))
    return problems


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="exit non-zero on forbidden imports")
    args = parser.parse_args()
    policy = json.loads(POLICY_PATH.read_text(encoding="utf-8"))
    problems = scan_repository(ROOT, policy)
    if problems:
        print("ARCHITECTURE BOUNDARY CHECK: FAIL")
        for problem in problems:
            print(f"  - {problem}")
        return 1
    roots = ", ".join(f'{item["path"]} ({item["layer"]})' for item in policy["python_source_roots"])
    print("ARCHITECTURE BOUNDARY CHECK: PASS")
    print(f"Scanned Python sources: {roots}")
    if not args.check:
        print("Use --check in CI to enforce this result.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
