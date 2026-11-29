#!/usr/bin/env python3
"""Verify the identity-compatible union of Lean artifact manifests.

Use this before assembling LEAN_PATH from multiple accepted artifacts. The
check verifies each object hash and module identity, rejects conflicting
duplicate module identities, and requires a common Lean compiler. Differences
in proof-source revision are provenance only and are deliberately not gated.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path


IDENTITY_FIELDS = (
    "source_sha256",
    "project_imports",
    "olean_sha256",
    "import_closure_sha256",
    "module_identity_sha256",
)


def sha256_file(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as handle:
        for chunk in iter(lambda: handle.read(1024 * 1024), b""):
            digest.update(chunk)
    return digest.hexdigest()


def expected_identity(entry: dict) -> str:
    payload = {
        "module": entry["module"],
        "source_sha256": entry["source_sha256"],
        "project_imports": entry["project_imports"],
        "olean_sha256": entry["olean_sha256"],
        "import_closure_sha256": entry["import_closure_sha256"],
    }
    encoded = json.dumps(payload, sort_keys=True, separators=(",", ":")).encode()
    return hashlib.sha256(encoded).hexdigest()


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("roots", nargs="+", help="downloaded artifact directories")
    args = parser.parse_args()

    manifests = sorted({
        path
        for root_text in args.roots
        for root in [Path(root_text)]
        if root.exists()
        for path in root.rglob("manifest.json")
    })
    if not manifests:
        raise SystemExit("no manifest.json files found in artifact roots")

    modules: dict[str, tuple] = {}
    lean_versions: set[str] = set()
    lean_binaries: set[str] = set()
    manifest_count = 0
    entry_count = 0
    duplicate_count = 0

    for manifest_path in manifests:
        data = json.loads(manifest_path.read_text(encoding="utf-8"))
        entries = data.get("modules")
        if not isinstance(entries, list) or not entries:
            continue
        manifest_count += 1

        version = data.get("lean_version")
        if version:
            lean_versions.add(str(version))
        binary = data.get("lean_binary")
        if isinstance(binary, dict) and binary.get("sha256"):
            lean_binaries.add(str(binary["sha256"]))

        artifact_root = manifest_path.parent
        for entry in entries:
            module = entry.get("module")
            if not isinstance(module, str) or not module:
                raise SystemExit(f"{manifest_path}: module entry has no name")
            missing = [field for field in IDENTITY_FIELDS if field not in entry]
            if missing:
                raise SystemExit(f"{manifest_path}: {module} missing identity fields {missing}")
            relative = Path(entry.get("olean_path", ""))
            if relative.is_absolute() or ".." in relative.parts or not relative.parts:
                raise SystemExit(f"{manifest_path}: unsafe olean_path for {module}: {relative}")
            olean = artifact_root / relative
            if not olean.is_file():
                raise SystemExit(f"{manifest_path}: missing object for {module}: {olean}")
            actual_olean_hash = sha256_file(olean)
            if actual_olean_hash != entry["olean_sha256"]:
                raise SystemExit(
                    f"{manifest_path}: object hash mismatch for {module}: "
                    f"{actual_olean_hash} != {entry['olean_sha256']}"
                )
            calculated = expected_identity(entry)
            if calculated != entry["module_identity_sha256"]:
                raise SystemExit(
                    f"{manifest_path}: module identity hash mismatch for {module}: "
                    f"{calculated} != {entry['module_identity_sha256']}"
                )
            signature = tuple(entry[field] for field in IDENTITY_FIELDS)
            previous = modules.get(module)
            if previous is not None:
                if previous != signature:
                    raise SystemExit(
                        f"conflicting Lean object identities for {module}; "
                        f"manifest {manifest_path} disagrees with an earlier artifact"
                    )
                duplicate_count += 1
            else:
                modules[module] = signature
            entry_count += 1

    if not manifest_count:
        raise SystemExit("no manifests with nonempty module closures found")
    if len(lean_versions) > 1:
        raise SystemExit(f"Lean version mismatch across artifacts: {sorted(lean_versions)}")
    if len(lean_binaries) > 1:
        raise SystemExit(f"Lean compiler binary mismatch across artifacts: {sorted(lean_binaries)}")

    print(
        f"[artifact-union] verified {manifest_count} manifest(s), "
        f"{entry_count} module entries, {len(modules)} unique modules, "
        f"{duplicate_count} identical duplicate(s); "
        f"Lean versions={sorted(lean_versions)}, compiler hashes={len(lean_binaries)}",
        flush=True,
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
