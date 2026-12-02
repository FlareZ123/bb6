#!/usr/bin/env python3
"""Merge exact Lean source-closure artifacts without weakening object identity checks.

Each input artifact directory must contain manifest.json and compiled/. Duplicate
modules are accepted only when their source, imports, olean, closure, and module
identity hashes agree exactly. Shared provenance paths with different hashes are
preserved as explicit variants, since independently pinned runs may legitimately
use different search/config snapshots. The output is suitable for --precompiled-manifest
and --precompiled-dir in tools/lean_compile_closure.py.
"""
from __future__ import annotations

import argparse
import hashlib
import os
import json
import shutil
from pathlib import Path

IDENTITY_FIELDS = (
    "module",
    "source_sha256",
    "project_imports",
    "olean_path",
    "olean_sha256",
    "import_closure_sha256",
    "module_identity_sha256",
)


def sha256(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1024 * 1024), b""):
            h.update(chunk)
    return h.hexdigest()


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("artifact_root", type=Path)
    parser.add_argument("--output-dir", type=Path, required=True)
    parser.add_argument("--manifest", type=Path, required=True)
    parser.add_argument("--expected-manifests", type=int, default=0)
    parser.add_argument("--hardlink", action="store_true", help="link immutable inputs on the same filesystem instead of copying")
    args = parser.parse_args()

    manifest_paths = sorted(args.artifact_root.rglob("manifest.json"))
    if args.expected_manifests and len(manifest_paths) != args.expected_manifests:
        raise SystemExit(
            f"expected {args.expected_manifests} manifests, found {len(manifest_paths)}: "
            + ", ".join(map(str, manifest_paths))
        )
    if not manifest_paths:
        raise SystemExit(f"no manifest.json files under {args.artifact_root}")

    base = None
    modules: dict[str, dict] = {}
    roots: dict[tuple[str, str], dict] = {}
    provenance: dict[str, dict[str, set[str]]] = {}
    revisions: set[str] = set()
    output = args.output_dir
    output.mkdir(parents=True, exist_ok=True)

    for manifest_path in manifest_paths:
        data = json.loads(manifest_path.read_text(encoding="utf-8"))
        if data.get("schema_version") != 1:
            raise SystemExit(f"unsupported manifest schema: {manifest_path}")
        if base is None:
            base = data
        else:
            if data.get("lean_version") != base.get("lean_version"):
                raise SystemExit(f"Lean version mismatch: {manifest_path}")
            if data.get("lean_binary", {}).get("sha256") != base.get("lean_binary", {}).get("sha256"):
                raise SystemExit(f"Lean compiler binary mismatch: {manifest_path}")

        revision = data.get("proof_source_revision")
        if revision:
            revisions.add(revision)
        manifest_revisions = {x for x in data.get("source_revisions", []) if x}
        if revision:
            manifest_revisions.add(revision)
        revisions.update(manifest_revisions)

        compiled = manifest_path.parent / "compiled"
        if not compiled.is_dir():
            compiled = manifest_path.parent

        for entry in data.get("modules", []):
            module = entry.get("module")
            if not module:
                raise SystemExit(f"module entry without name in {manifest_path}")
            relative = Path(entry.get("olean_path", ""))
            if relative.is_absolute() or ".." in relative.parts or not relative.parts:
                raise SystemExit(f"unsafe olean path for {module}: {relative}")
            source_olean = compiled / relative
            if not source_olean.is_file():
                raise SystemExit(f"missing compiled object for {module}: {source_olean}")
            actual_hash = sha256(source_olean)
            if actual_hash != entry.get("olean_sha256"):
                raise SystemExit(f"olean hash mismatch for {module}: {source_olean}")

            previous = modules.get(module)
            if previous is not None:
                differences = [
                    field for field in IDENTITY_FIELDS
                    if previous.get(field) != entry.get(field)
                ]
                if differences:
                    raise SystemExit(
                        f"conflicting compiled identity for {module}: {differences} "
                        f"({manifest_path})"
                    )
            else:
                modules[module] = entry

            destination = output / relative
            destination.parent.mkdir(parents=True, exist_ok=True)
            if destination.exists():
                if sha256(destination) != actual_hash:
                    raise SystemExit(f"merged object collision for {module}: {destination}")
            else:
                if args.hardlink:
                    os.link(source_olean, destination)
                else:
                    shutil.copy2(source_olean, destination)
                if sha256(destination) != actual_hash:
                    raise SystemExit(f"copy hash mismatch for {module}: {destination}")

        for root in data.get("roots", []):
            key = (root.get("module", ""), root.get("source_sha256", ""))
            roots[key] = root

        for item in data.get("provenance_inputs", []):
            path = item.get("path", "")
            digest = item.get("sha256", "")
            provenance.setdefault(path, {}).setdefault(digest, set()).update(manifest_revisions)

    assert base is not None
    names = set(modules)
    for module, entry in modules.items():
        missing = sorted(set(entry.get("project_imports", [])) - names)
        if missing:
            raise SystemExit(f"{module} has dependencies absent from merged closure: {missing}")

    merged = dict(base)
    merged["label"] = "merged exact Lean source closures"
    merged["artifact_name"] = "merged-d0lf1-ordinary-and-f067"
    merged["source_revisions"] = sorted(revisions)
    merged["modules"] = [modules[name] for name in sorted(modules)]
    merged["module_count"] = len(modules)
    merged["roots"] = [roots[key] for key in sorted(roots)]
    merged["provenance_inputs"] = [
        {"path": path, "sha256": next(iter(versions))}
        for path, versions in sorted(provenance.items())
        if len(versions) == 1
    ]
    merged["provenance_variants"] = [
        {
            "path": path,
            "variants": [
                {"sha256": digest, "source_revisions": sorted(source_revisions)}
                for digest, source_revisions in sorted(versions.items())
            ],
        }
        for path, versions in sorted(provenance.items())
        if len(versions) > 1
    ]
    merged["precompiled_core"] = None
    args.manifest.parent.mkdir(parents=True, exist_ok=True)
    args.manifest.write_text(
        json.dumps(merged, indent=2, sort_keys=True) + "\n",
        encoding="utf-8",
    )
    print(
        f"MERGED {len(modules)} dependency-closed modules from {len(manifest_paths)} "
        f"manifests; Lean={merged['lean_version']}; revisions={sorted(revisions)}"
    )


if __name__ == "__main__":
    main()
