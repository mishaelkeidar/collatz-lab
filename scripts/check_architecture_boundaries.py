#!/usr/bin/env python3
"""Static enforcement for absolute Python imports across architecture layers.

This intentionally checks only Python source located inside executable layer
roots. Tests and root-level operational scripts are not product-layer modules.
"""
from __future__ import annotations

import argparse
import ast
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
POLICY_PATH = ROOT / "research" / "contracts" / "architecture-boundaries.json"
PYTHON_LAYERS = ("core", "runtime", "infrastructure", "interfaces")


def imported_layer_roots(source: str) -> list[tuple[int, str]]:
    """Return (line, top-level module) for absolute imports in source."""
    tree = ast.parse(source)
    found: list[tuple[int, str]] = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            found.extend((node.lineno, alias.name.split(".", 1)[0])
                         for alias in node.names)
        elif isinstance(node, ast.ImportFrom) and node.level == 0 and node.module:
            found.append((node.lineno, node.module.split(".", 1)[0]))
    return found


def inspect_file(path: Path, layer: str, policy: dict) -> list[str]:
    rules = policy["layers"][layer]
    allowed = set(rules["may_depend_on"])
    known = set(policy["layers"])
    try:
        imports = imported_layer_roots(path.read_text(encoding="utf-8"))
    except (SyntaxError, UnicodeDecodeError) as error:
        return [f"{path}: unable to parse Python source: {error}"]

    problems = []
    for line, imported in imports:
        if imported in known and imported not in allowed:
            problems.append(
                f"{path}:{line}: {layer} may not depend on architectural layer {imported}"
            )
    return problems


def scan_repository(root: Path = ROOT, policy: dict | None = None) -> list[str]:
    if policy is None:
        policy = json.loads((root / "research/contracts/architecture-boundaries.json").read_text(encoding="utf-8"))
    problems = []
    for layer in PYTHON_LAYERS:
        layer_root = root / layer
        if not layer_root.is_dir():
            continue
        for path in sorted(layer_root.rglob("*.py")):
            if "__pycache__" in path.parts or path.name.startswith("test_"):
                continue
            problems.extend(inspect_file(path.relative_to(root), layer, policy))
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
    print("ARCHITECTURE BOUNDARY CHECK: PASS")
    print(f"Scanned Python sources in: {', '.join(PYTHON_LAYERS)}")
    if not args.check:
        print("Use --check in CI to enforce this result.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
