#!/usr/bin/env python3
"""Revalidate the accepted Raw112 source theorem at a new exporter workflow revision.

The large Canonical37 acceptance checkpoint preserves the original Raw112
parent object and source receipt. This script authenticates that pinned parent
artifact, verifies that the theorem source itself is byte-identical to the
original proof revision, recompiles the Raw112 successor in the restored
kernel environment, and writes a receipt distinguishing original and
revalidated revisions. It does not rerun Raw39's expensive parent transport.
"""
from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]
sys.path.insert(0, str(REPO / "im-results" / "agent32-raw42"))
import check_canonical39_after_raw39 as raw39

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
TARGETS = [
    "BB6.Agent10Raw112Canonical38AfterRaw39.p112_count39",
    "BB6.Agent10Raw112Canonical38AfterRaw39.p112_cover",
    "BB6.Agent10Raw112Canonical38AfterRaw39.count38",
    "BB6.Agent10Raw112Canonical38AfterRaw39.raw112_removed",
    "BB6.Agent10Raw112Canonical38AfterRaw39.sound_integrated",
    "BB6.Agent10Raw112Canonical38AfterRaw39.sound_at",
    "BB6.Agent10Raw112Canonical38AfterRaw39.exact_at_champion_score",
]
SOURCE_REL = "im-results/agent10-raw112-canonical38/Raw112Canonical38AfterRaw39.lean"


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work", type=Path, required=True)
    parser.add_argument("--original-source-revision", required=True)
    parser.add_argument("--checkpoint-run-id", required=True)
    parser.add_argument("--run-json", type=Path, required=True)
    parser.add_argument("--artifact-json", type=Path, required=True)
    args = parser.parse_args()

    assert len(args.original_source_revision) == 40
    work = args.work.resolve()
    evidence = work / "evidence"
    receipt_path = evidence / "raw112-after-raw39-canonical38.json"
    assert receipt_path.is_file()
    receipt = json.loads(receipt_path.read_text())
    assert receipt["source_revision"] == args.original_source_revision
    assert receipt["raw112_parent_theorem"] == "BB6.Agent47Raw112.parent_cover"
    assert receipt["remaining_residual_count"] == 38

    run = json.loads(args.run_json.read_text())
    artifact = json.loads(args.artifact_json.read_text())
    parent_run_id = int(receipt["raw112_run_id"])
    parent_artifact_id = int(receipt["raw112_artifact_id"])
    assert run["id"] == parent_run_id
    assert run["status"] == "completed" and run["conclusion"] == "success"
    assert artifact["id"] == parent_artifact_id
    assert artifact["name"] == receipt["raw112_artifact_name"]
    assert artifact["digest"] == receipt["raw112_artifact_sha256"]
    assert not artifact["expired"]
    assert artifact["workflow_run"]["id"] == parent_run_id

    source = REPO / SOURCE_REL
    old_blob = subprocess.check_output(
        ["git", "rev-parse", f"{args.original_source_revision}:{SOURCE_REL}"],
        cwd=REPO, text=True,
    ).strip()
    current_blob = subprocess.check_output(
        ["git", "hash-object", str(source)], cwd=REPO, text=True,
    ).strip()
    assert old_blob == current_blob, "Raw112 theorem source changed since original acceptance"

    candidates = list(work.rglob("Raw112Canonical38AfterRaw39.olean"))
    assert len(candidates) == 1, [str(path) for path in candidates]
    linked = candidates[0].parent
    assert (linked / "Raw112ClosedCover.olean").is_file()

    root, profiles = raw39.source_check(source, linked, evidence, TARGETS)
    assert all(set(axioms) <= ALLOWED for axioms in profiles.values()), profiles

    current_revision = subprocess.check_output(
        ["git", "rev-parse", "HEAD"], cwd=REPO, text=True,
    ).strip()
    roots = dict(receipt.get("roots", {}))
    roots[root.name] = raw39.sha(root)
    receipt["original_source_revision"] = args.original_source_revision
    receipt["source_revision"] = current_revision
    receipt["source_sha256"] = raw39.sha(source)
    receipt["root_olean_sha256"] = raw39.sha(root)
    receipt["roots"] = roots
    receipt["theorems"] = profiles
    receipt["revalidation"] = {
        "method": "original-source Lean recompile against authenticated accepted parent object",
        "checkpoint_run_id": args.checkpoint_run_id,
        "original_source_revision": args.original_source_revision,
        "revalidated_source_revision": current_revision,
        "raw112_parent_run_id": parent_run_id,
        "raw112_parent_artifact_id": parent_artifact_id,
        "raw112_parent_artifact_digest": artifact["digest"],
        "raw112_parent_artifact_name": artifact["name"],
        "raw112_parent_artifact_size": artifact["size_in_bytes"],
        "theorem_source_git_blob": current_blob,
    }
    receipt_path.write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n")
    print(json.dumps(receipt["revalidation"], indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
