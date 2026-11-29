#!/usr/bin/env python3
"""Fetch immutable GitHub Actions shard artifacts and merge their Lean objects."""
from __future__ import annotations

import hashlib
import json
import os
import subprocess
import sys
import zipfile
from pathlib import Path


def main() -> int:
    if len(sys.argv) != 4:
        raise SystemExit(
            "usage: merge_dag_shards.py PROOF_DIR SEMICOLON_ARTIFACT_IDS SEMICOLON_SHA256S"
        )
    proof = Path(sys.argv[1]).resolve()
    ids = [x for x in sys.argv[2].split(";") if x]
    digests = [x for x in sys.argv[3].split(";") if x]
    if not ids or len(ids) != len(digests):
        raise SystemExit("artifact IDs and SHA-256 values must be nonempty and have equal length")
    repository = os.environ.get("GITHUB_REPOSITORY", "FlareZ123/bb6")
    merged: dict[str, str] = {}
    artifact_rows = []

    for artifact_id, expected in zip(ids, digests):
        if len(expected) != 64:
            raise SystemExit(f"invalid SHA-256 for artifact {artifact_id}")
        zip_path = proof.parent / f"shard-artifact-{artifact_id}.zip"
        with zip_path.open("wb") as out:
            subprocess.run(
                ["gh", "api", f"repos/{repository}/actions/artifacts/{artifact_id}/zip"],
                stdout=out,
                check=True,
            )
        actual = hashlib.sha256(zip_path.read_bytes()).hexdigest()
        if actual.lower() != expected.lower():
            raise SystemExit(
                f"artifact {artifact_id} SHA-256 mismatch: expected {expected}, got {actual}"
            )

        count = 0
        with zipfile.ZipFile(zip_path) as archive:
            for member in archive.namelist():
                if not member.endswith(".olean"):
                    continue
                name = Path(member).name
                if not name or name in (".", ".."):
                    continue
                data = archive.read(member)
                digest = hashlib.sha256(data).hexdigest()
                previous = merged.get(name)
                if previous is not None:
                    if previous != digest:
                        raise SystemExit(
                            f"conflicting duplicate Lean module {name}: {previous} != {digest}"
                        )
                    continue
                target = proof / name
                if target.exists():
                    existing = hashlib.sha256(target.read_bytes()).hexdigest()
                    if existing != digest:
                        raise SystemExit(f"conflict with preexisting module {name}")
                else:
                    target.write_bytes(data)
                merged[name] = digest
                count += 1
        artifact_rows.append(
            {"artifact_id": artifact_id, "sha256": actual, "new_modules": count}
        )
        print(f"MERGED_SHARD_ARTIFACT id={artifact_id} modules={count} sha256={actual}", flush=True)

    manifest = {
        "repository": repository,
        "artifacts": artifact_rows,
        "module_count": len(merged),
        "modules": merged,
    }
    (proof / "merged-shards.json").write_text(json.dumps(manifest, indent=2) + "\n")
    print(f"MERGED_SHARDS_COMPLETE artifacts={len(ids)} modules={len(merged)}", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
