"""Restore and seal resumable Raw30 shards.

Every checkpoint binds the exact source-generated plan. A partial artifact is
never a complete shard or a Cover; only successfully compiled,
dependency-closed objects are retained. A checkpoint from another shard of
the same exact DAG plan may seed the intersection of their closures.
"""
from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import subprocess
import zipfile


def sha(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def plan_digest(plan: dict) -> str:
    return sha(json.dumps(plan, sort_keys=True, separators=(",", ":")).encode())


def closed(modules: set[str], need: dict[str, set[str]], selected: set[str]) -> None:
    if not modules <= selected or any(not need[m] <= modules for m in modules):
        raise ValueError("checkpoint contains foreign modules or omits a generated dependency")


def restore(proof: Path, plan: dict, need: dict[str, set[str]]) -> set[str]:
    selected = set(plan["selected_modules"])
    ids = [x for x in os.environ.get("SHARD_RESUME_IDS", "").split(";") if x]
    digests = [x for x in os.environ.get("SHARD_RESUME_DIGESTS", "").split(";") if x]
    if len(ids) != len(digests) or len(ids) != len(set(ids)):
        raise ValueError("resume requires unique artifact IDs and matching digests")
    repository = os.environ.get("GITHUB_REPOSITORY", "FlareZ123/bb6")
    restored: set[str] = set()
    for aid, expected in zip(ids, digests):
        if not aid.isdecimal() or len(expected) != 64:
            raise ValueError("invalid checkpoint artifact identity")
        archive_path = proof.parent / f"checkpoint-{aid}.zip"
        with archive_path.open("wb") as out:
            subprocess.run(["gh", "api", f"repos/{repository}/actions/artifacts/{aid}/zip"],
                           stdout=out, check=True)
        with archive_path.open("rb") as inp:
            actual = hashlib.file_digest(inp, "sha256").hexdigest()
        if actual != expected.lower():
            raise ValueError(f"checkpoint {aid} digest mismatch")
        with zipfile.ZipFile(archive_path) as archive:
            members = archive.namelist()
            plans = [p for p in members if Path(p).name == "shard-plan.json"]
            receipts = [p for p in members if Path(p).name == "shard-checkpoint.json"]
            if len(plans) != 1:
                raise ValueError(f"checkpoint {aid} ambiguous plan")
            origin = json.loads(archive.read(plans[0]))
            # The immutable DAG and full partition must match. Only the
            # shard-specific index and selected closure may differ.
            varying = {"shard_index", "selected_modules"}
            if {k: v for k, v in origin.items() if k not in varying} != {
                k: v for k, v in plan.items() if k not in varying
            }:
                raise ValueError(f"checkpoint {aid} DAG/partition mismatch")
            origin_index = origin["shard_index"]
            if type(origin_index) is not int or not 0 <= origin_index < plan["shard_count"]:
                raise ValueError(f"checkpoint {aid} invalid origin shard index")
            origin_selected = set(plan["shards"][origin_index]["selected_modules"])
            if origin["selected_modules"] != plan["shards"][origin_index]["selected_modules"]:
                raise ValueError(f"checkpoint {aid} origin inventory mismatch")
            if len(receipts) > 1:
                raise ValueError(f"checkpoint {aid} ambiguous receipt")
            objects = [p for p in members if p.endswith(".olean")]
            names = [Path(p).stem for p in objects]
            if len(names) != len(set(names)):
                raise ValueError(f"checkpoint {aid} duplicate object names")
            if receipts:
                receipt = json.loads(archive.read(receipts[0]))
                if receipt.get("format") != 1 or receipt.get("plan_sha256") != plan_digest(origin):
                    raise ValueError(f"checkpoint {aid} receipt/plan mismatch")
                hashes = receipt["objects"]
                if set(hashes) != set(names) or receipt.get("complete") != (set(names) == origin_selected):
                    raise ValueError(f"checkpoint {aid} inconsistent receipt")
            else:
                # Legacy artifacts are accepted for resume only if they are full shards.
                if set(names) != origin_selected:
                    raise ValueError(f"checkpoint {aid} has no receipt and is incomplete")
                hashes = None
            closed(set(names), need, origin_selected)
            imported = set(names) & selected
            closed(imported, need, selected)
            for member, name in zip(objects, names):
                data = archive.read(member)
                digest = sha(data)
                if hashes is not None and hashes[name] != digest:
                    raise ValueError(f"checkpoint {aid} object digest mismatch: {name}")
                if name not in imported:
                    continue
                dst = proof / (name + ".olean")
                if dst.exists() and sha(dst.read_bytes()) != digest:
                    raise ValueError(f"checkpoint {aid} conflicting object: {name}")
                if not dst.exists():
                    dst.write_bytes(data)
                restored.add(name)
        archive_path.unlink()
        print(f"SHARD_RESTORED artifact={aid} origin={origin_index} available={len(names)} imported={len(imported)} total={len(restored)}", flush=True)
    closed(restored, need, selected)
    return restored


def seal(proof: Path, plan: dict, need: dict[str, set[str]], done: set[str]) -> None:
    selected = set(plan["selected_modules"])
    closed(done, need, selected)
    inventory = {p.stem for p in proof.glob("*.olean")}
    if inventory != done:
        raise ValueError(f"unexpected object inventory: {sorted(inventory ^ done)[:10]}")
    receipt = {
        "format": 1,
        "plan_sha256": plan_digest(plan),
        "complete": done == selected,
        "objects": {m: sha((proof / (m + ".olean")).read_bytes()) for m in sorted(done)},
    }
    target = proof / "shard-checkpoint.json"
    temp = target.with_suffix(".tmp")
    temp.write_text(json.dumps(receipt, indent=2) + "\n")
    temp.replace(target)
