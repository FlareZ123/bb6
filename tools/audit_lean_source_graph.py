#!/usr/bin/env python3
"""Report every missing or ambiguous project source in a Lean root's import graph.

This is a diagnostic preflight, not a replacement for lean_compile_closure.py.
It deliberately uses that tool's exact source index, import parser, standard
module prefixes, and resolver so the report predicts the production manifest
builder's source-selection decisions.
"""
from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

TOOLS = Path(__file__).resolve().parent
if str(TOOLS) not in sys.path:
    sys.path.insert(0, str(TOOLS))

import lean_compile_closure as closure


def audit_source_graph(
    root_source: Path,
    source_roots: list[Path] | None = None,
    overrides: dict[str, str] | None = None,
    repo_root: Path | None = None,
) -> dict:
    """Traverse the complete reachable import graph, collecting all source gaps."""
    original_root = closure.ROOT
    original_overrides = closure.OVERRIDES
    root = Path(repo_root or TOOLS.parent).resolve()
    try:
        closure.ROOT = root
        closure.OVERRIDES = dict(overrides or {})
        roots = [Path(path).resolve() for path in (source_roots or [])]
        index = closure.module_index(roots)
        requested_root = Path(root_source).resolve()
        root_module = requested_root.stem
        missing: list[dict] = []
        ambiguous: list[dict] = []
        cycles: list[list[str]] = []
        edges: set[tuple[str, str]] = set()
        sources: dict[str, dict] = {}
        visited: set[str] = set()
        active: list[str] = []

        try:
            selected_root = closure.resolve_source(root_module, index)
            if (selected_root != requested_root and
                    closure.sha256_file(selected_root) != closure.sha256_file(requested_root)):
                ambiguous.append({
                    "importer": "<root>",
                    "module": root_module,
                    "error": (
                        f"requested root {requested_root} differs from indexed source "
                        f"{selected_root}"
                    ),
                })
                selected_root = requested_root
        except FileNotFoundError as exc:
            missing.append({"importer": "<root>", "module": root_module, "error": str(exc)})
            selected_root = requested_root
        except RuntimeError as exc:
            ambiguous.append({"importer": "<root>", "module": root_module, "error": str(exc)})
            selected_root = requested_root

        def visit(module: str, source: Path) -> None:
            if module in active:
                start = active.index(module)
                cycles.append(active[start:] + [module])
                return
            if module in visited:
                return
            visited.add(module)
            active.append(module)
            sources[module] = {
                "path": closure.display_source(source),
                "sha256": closure.sha256_file(source),
            }
            for dependency in closure.parse_imports(source):
                edges.add((module, dependency))
                try:
                    dependency_source = closure.resolve_source(dependency, index)
                except FileNotFoundError as exc:
                    missing.append({
                        "importer": module,
                        "module": dependency,
                        "error": str(exc),
                    })
                except RuntimeError as exc:
                    ambiguous.append({
                        "importer": module,
                        "module": dependency,
                        "error": str(exc),
                    })
                else:
                    visit(dependency, dependency_source)
            active.pop()

        if selected_root.is_file():
            visit(root_module, selected_root)
        else:
            missing.append({
                "importer": "<root>",
                "module": root_module,
                "error": f"root source does not exist: {selected_root}",
            })

        def unique(items: list[dict]) -> list[dict]:
            seen = set()
            result = []
            for item in items:
                key = (item.get("importer"), item.get("module"), item.get("error"))
                if key not in seen:
                    seen.add(key)
                    result.append(item)
            return sorted(result, key=lambda item: (
                item.get("importer", ""), item.get("module", ""), item.get("error", "")
            ))

        missing = unique(missing)
        ambiguous = unique(ambiguous)
        cycles = sorted({tuple(cycle) for cycle in cycles})
        return {
            "schema_version": 1,
            "status": "pass" if not missing and not ambiguous and not cycles else "blocked",
            "root_module": root_module,
            "resolved_module_count": len(sources),
            "import_edge_count": len(edges),
            "sources": dict(sorted(sources.items())),
            "missing": missing,
            "ambiguous": ambiguous,
            "cycles": [list(cycle) for cycle in cycles],
        }
    finally:
        closure.ROOT = original_root
        closure.OVERRIDES = original_overrides


def parse_override(value: str) -> tuple[str, str]:
    if "=" not in value:
        raise argparse.ArgumentTypeError("override must have MODULE=PATH form")
    module, path = value.split("=", 1)
    if not module.strip() or not path.strip():
        raise argparse.ArgumentTypeError("override must have nonempty MODULE and PATH")
    return module.strip(), path.strip()


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, required=True, help="root Lean source")
    parser.add_argument("--repo-root", type=Path, default=TOOLS.parent)
    parser.add_argument("--source-root", type=Path, action="append", default=[])
    parser.add_argument("--override", action="append", type=parse_override, default=[])
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    overrides = dict(args.override)
    if len(overrides) != len(args.override):
        parser.error("duplicate module override")
    report = audit_source_graph(
        args.root, args.source_root, overrides, args.repo_root
    )
    rendered = json.dumps(report, indent=2, sort_keys=True) + "\n"
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(rendered, encoding="utf-8")
    print(rendered, end="")
    return 0 if report["status"] == "pass" else 1


if __name__ == "__main__":
    raise SystemExit(main())
