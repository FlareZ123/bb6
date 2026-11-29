#!/usr/bin/env python3
"""Authenticate and merge complete shards of the regenerated Lean proof DAG."""
from __future__ import annotations

import hashlib
import json
import os
import subprocess
import sys
import zipfile
from pathlib import Path

from dag_partition import partition


def main() -> int:
    if len(sys.argv) != 4:
        raise SystemExit(
            "usage: merge_dag_shards.py PROOF_DIR SEMICOLON_ARTIFACT_IDS SEMICOLON_SHA256S"
        )
    proof = Path(sys.argv[1]).resolve()
    ids = [x for x in sys.argv[2].split(";") if x]
    digests = [x for x in sys.argv[3].split(";") if x]
    if not ids or len(ids) != len(digests) or len(ids) != len(set(ids)):
        raise SystemExit("unique artifact IDs and matching SHA-256 values required")
    repository = os.environ.get("GITHUB_REPOSITORY", "FlareZ123/bb6")
    merged: dict[str, str] = {}
    artifact_rows = []
    seen_indices: set[int] = set()
    regenerated = None
    identity = {field: os.environ.get(env, "") for field, env in (
        ("source_ref", "SOURCE_REF"), ("branch", "CHILD"), ("compact", "COMPACT"))}

    for artifact_id, expected in zip(ids, digests):
        if not artifact_id.isdecimal() or len(expected) != 64:
            raise SystemExit(f"invalid artifact identity {artifact_id}")
        zip_path = proof.parent / f"shard-artifact-{artifact_id}.zip"
        with zip_path.open("wb") as out:
            subprocess.run(
                ["gh", "api", f"repos/{repository}/actions/artifacts/{artifact_id}/zip"],
                stdout=out, check=True,
            )
        with zip_path.open("rb") as inp:
            actual = hashlib.file_digest(inp, "sha256").hexdigest()
        if actual.lower() != expected.lower():
            raise SystemExit(f"artifact {artifact_id} SHA-256 mismatch: {actual}")

        with zipfile.ZipFile(zip_path) as archive:
            plan_paths = [p for p in archive.namelist() if Path(p).name == "shard-plan.json"]
            if len(plan_paths) != 1:
                raise SystemExit(f"artifact {artifact_id} has {len(plan_paths)} shard plans")
            plan = json.loads(archive.read(plan_paths[0]))
            if plan.get("format") != 2:
                raise SystemExit(f"artifact {artifact_id} is not a source-bound v2 plan")
            for field, value in identity.items():
                if plan.get(field) != value:
                    raise SystemExit(f"artifact {artifact_id} {field} mismatch")
            if regenerated is None:
                regenerated = partition(proof, int(plan["shard_count"]), int(plan["target_modules"]))
            for field, value in regenerated.items():
                if plan.get(field) != value:
                    raise SystemExit(f"artifact {artifact_id} regenerated {field} mismatch")
            idx = int(plan["shard_index"])
            if idx in seen_indices or not 0 <= idx < regenerated["shard_count"]:
                raise SystemExit(f"artifact {artifact_id}: invalid or duplicate shard index {idx}")
            selected = regenerated["shards"][idx]["selected_modules"]
            if plan.get("selected_modules") != selected:
                raise SystemExit(f"artifact {artifact_id}: selected module list mismatch")
            members = [p for p in archive.namelist() if p.endswith(".olean")]
            names = [Path(p).name for p in members]
            if len(names) != len(set(names)) or set(names) != {m + ".olean" for m in selected}:
                raise SystemExit(f"artifact {artifact_id}: incomplete or unexpected object inventory")

            count = 0
            for member, name in zip(members, names):
                data = archive.read(member)
                digest = hashlib.sha256(data).hexdigest()
                previous = merged.get(name)
                if previous is not None:
                    if previous != digest:
                        raise SystemExit(f"conflicting duplicate Lean module {name}")
                    continue
                target = proof / name
                if target.exists() and hashlib.sha256(target.read_bytes()).hexdigest() != digest:
                    raise SystemExit(f"conflict with preexisting module {name}")
                if not target.exists():
                    target.write_bytes(data)
                merged[name] = digest
                count += 1
            seen_indices.add(idx)
        artifact_rows.append({"artifact_id": artifact_id, "sha256": actual, "shard_index": idx, "new_modules": count})
        print(f"MERGED_SHARD_ARTIFACT id={artifact_id} index={idx} modules={count} sha256={actual}", flush=True)

    assert regenerated is not None
    if seen_indices != set(range(regenerated["shard_count"])):
        raise SystemExit(f"incomplete shard set: {sorted(seen_indices)}")
    expected_names = {m + ".olean" for shard in regenerated["shards"] for m in shard["selected_modules"]}
    if set(merged) != expected_names:
        raise SystemExit("merged object inventory differs from the exact shard union")
    receipt = {
        "repository": repository,
        **identity,
        "partition": regenerated,
        "artifacts": artifact_rows,
        "module_count": len(merged),
        "modules": merged,
    }
    (proof / "merged-shards.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(f"MERGED_SHARDS_COMPLETE artifacts={len(ids)} modules={len(merged)} "
          f"deferred={len(regenerated['deferred_modules'])} "
          f"unreachable={len(regenerated['unreachable_modules'])}", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
