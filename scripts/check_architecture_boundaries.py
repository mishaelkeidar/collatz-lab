#!/usr/bin/env python3
"""Static enforcement for repository architecture boundaries."""
from __future__ import annotations

import argparse
import ast
import json
import re
from html.parser import HTMLParser
from pathlib import Path
from urllib.parse import unquote, urlsplit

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
            package_dir = path.resolve().parent
            base = package_dir
            for _ in range(node.level - 1):
                base = base.parent
            target_path = base.joinpath(*(node.module.split(".") if node.module else ()))
            layer = _path_layer(target_path, root, source_roots)
            if layer:
                targets.append((node.lineno, layer))
    return targets


def inspect_file(path: Path, layer: str, policy: dict, root: Path = ROOT) -> list[str]:
    source_roots = policy["python_source_roots"]
    allowed = set(policy["layers"][layer]["may_depend_on"])
    try:
        imports = imported_targets(path.read_text(encoding="utf-8"), path, root, source_roots)
    except (SyntaxError, UnicodeDecodeError, OSError) as error:
        return [f"{path}: unable to parse Python source: {error}"]
    return [
        f"{path}:{line}: {layer} may not depend on architectural layer {target}"
        for line, target in imports if target not in allowed
    ]


class _LocalReferenceParser(HTMLParser):
    def __init__(self) -> None:
        super().__init__(convert_charrefs=True)
        self.references: list[str] = []

    def handle_starttag(self, tag: str, attrs: list[tuple[str, str | None]]) -> None:
        for name, value in attrs:
            if name.lower() in {"href", "src"} and value:
                self.references.append(value)

    def handle_startendtag(self, tag: str, attrs: list[tuple[str, str | None]]) -> None:
        self.handle_starttag(tag, attrs)


def _resolve_site_reference(
    raw_url: str, source_file: Path, site_root: Path, generated: set[str], label: str
) -> list[str]:
    parsed = urlsplit(raw_url.strip())
    if parsed.scheme or parsed.netloc or not parsed.path:
        return []
    if parsed.path.startswith("#"):
        return []
    relative = Path(unquote(parsed.path).lstrip("/")) if parsed.path.startswith("/") else Path(unquote(parsed.path))
    candidate = (site_root / relative) if parsed.path.startswith("/") else (source_file.parent / relative)
    try:
        resolved = candidate.resolve()
        resolved.relative_to(site_root.resolve())
    except (OSError, ValueError):
        return [f"{label}: local reference escapes static-site root: {raw_url}"]
    if resolved.is_dir():
        resolved = resolved / "index.html"
    rel = resolved.relative_to(site_root.resolve()).as_posix()
    if not resolved.is_file() and rel not in generated:
        return [f"{label}: local reference does not exist: {raw_url} (resolved to {rel})"]
    return []


def scan_static_boundaries(root: Path, policy: dict) -> list[str]:
    """Check the static website's local references and the single authoritative Lake root."""
    problems: list[str] = []

    expected_lake = set(policy.get("lake_project_roots", []))
    actual_lake: set[str] = set()
    for path in root.rglob("*"):
        if not path.is_file() or any(part in {".git", ".lake", ".venv", "node_modules"} for part in path.parts):
            continue
        if path.name.casefold() in {"lakefile.toml", "lakefile.lean"}:
            actual_lake.add(path.parent.relative_to(root).as_posix())
    if actual_lake != expected_lake:
        problems.append(
            "authoritative Lake roots mismatch: expected "
            + repr(sorted(expected_lake)) + ", found " + repr(sorted(actual_lake))
        )

    for site in policy.get("static_site_contracts", []):
        site_root = (root / site["root"]).resolve()
        generated = set(site.get("generated_artifacts", []))
        allowed_hosts = set(site.get("allowed_remote_hosts", []))
        if not site_root.is_dir():
            problems.append(f"static-site root is missing: {site['root']}")
            continue
        for html_file in sorted(site_root.rglob("*.html")):
            parser = _LocalReferenceParser()
            try:
                parser.feed(html_file.read_text(encoding="utf-8"))
            except (OSError, UnicodeDecodeError) as error:
                problems.append(f"{html_file}: unable to read HTML: {error}")
                continue
            for reference in parser.references:
                problems.extend(_resolve_site_reference(
                    reference, html_file, site_root, generated, str(html_file)
                ))

        fetch_pattern = re.compile(r"""\bfetch\s*\(\s*(['"])(.*?)\1""", re.DOTALL)
        for js_file in sorted(site_root.rglob("*.js")):
            try:
                source = js_file.read_text(encoding="utf-8")
            except (OSError, UnicodeDecodeError) as error:
                problems.append(f"{js_file}: unable to read JavaScript: {error}")
                continue
            for match in fetch_pattern.finditer(source):
                reference = match.group(2)
                parsed = urlsplit(reference)
                if parsed.scheme or parsed.netloc:
                    if parsed.hostname not in allowed_hosts:
                        problems.append(
                            f"{js_file}: remote fetch host is not allowlisted: {parsed.hostname}"
                        )
                    continue
                problems.extend(_resolve_site_reference(
                    reference, js_file, site_root, generated, str(js_file)
                ))

    for entry in policy.get("artifact_store_contracts", []):
        store = root / entry["root"]
        forbidden = set(entry.get("forbidden_code_extensions", []))
        if store.is_dir():
            for path in store.rglob("*"):
                if path.is_file() and path.suffix.lower() in forbidden:
                    problems.append(
                        f"{path}: executable source is not allowed in artifact store {entry['root']}"
                    )
    return problems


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
    problems.extend(scan_static_boundaries(root, policy))
    return problems


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="exit non-zero on forbidden dependencies")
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
    print("Scanned static-site references, browser fetches, artifact-store policy and Lake project roots.")
    if not args.check:
        print("Use --check in CI to enforce this result.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
