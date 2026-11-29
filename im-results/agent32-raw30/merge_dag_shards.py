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
    plans = []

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
                if member.endswith("shard-plan.json"):
                    plans.append(json.loads(archive.read(member)))
                    continue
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

    if len(plans) != len(ids):
        raise SystemExit(f"expected one shard plan per artifact, got {len(plans)} for {len(ids)} artifacts")
    reference = plans[0]
    fields = ("root", "source_ref", "branch", "compact", "shard_count", "target_modules")
    for field, env_name in (("source_ref", "SOURCE_REF"), ("branch", "CHILD"), ("compact", "COMPACT")):
        expected_value = os.environ.get(env_name, "")
        if reference.get(field, "") != expected_value:
            raise SystemExit(f"shard artifacts {field}={reference.get(field)!r} do not match assembly {expected_value!r}")
    for plan in plans[1:]:
        for field in fields:
            if plan.get(field) != reference.get(field):
                raise SystemExit(f"incompatible shard plans: {field} differs ({reference.get(field)!r} != {plan.get(field)!r})")
    shard_indices = [int(plan["shard_index"]) for plan in plans]
    expected_indices = list(range(int(reference["shard_count"])))
    if sorted(shard_indices) != expected_indices:
        raise SystemExit(f"shard set incomplete or duplicated: got {sorted(shard_indices)}, expected {expected_indices}")
    manifest = {
        "repository": repository,
        "shard_plan": {field: reference.get(field) for field in fields},
        "shard_indices": sorted(shard_indices),
        "artifacts": artifact_rows,
        "module_count": len(merged),
        "modules": merged,
    }
    (proof / "merged-shards.json").write_text(json.dumps(manifest, indent=2) + "\n")
    print(f"MERGED_SHARDS_COMPLETE artifacts={len(ids)} modules={len(merged)}", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
