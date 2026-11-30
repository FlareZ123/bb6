#!/usr/bin/env python3
"""Revalidate the accepted Raw112 source theorem at a new exporter workflow revision.

The large Canonical37 acceptance checkpoint preserves the original Raw112
parent object, theorem source, and source receipt. This script authenticates
that pinned parent artifact, binds the theorem source to the checkpoint's
verified file inventory (the generated integration source need not be
Git-tracked at the predecessor proof revision), recompiles the Raw112
successor in the restored kernel environment, and writes a receipt
distinguishing original and revalidated revisions. It does not rerun Raw39's
expensive parent transport.
"""
from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

from raw112_import_root import MODULE, resolve_raw112_import_root, merge_revalidated_profiles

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
CHECKPOINT_SOURCE_REL = "evidence/Raw112Canonical38AfterRaw39.lean"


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

    manifest_path = work / "checkpoint.json"
    assert manifest_path.is_file()
    manifest = json.loads(manifest_path.read_text())
    assert manifest["artifact_name"] == "canonical37-sweep-extension-acceptance-checkpoint"
    assert manifest["run_id"] == str(args.checkpoint_run_id)
    assert manifest["proof_source_revision"] == args.original_source_revision
    inventory = {row["path"]: row for row in manifest["files"]}
    assert len(inventory) == len(manifest["files"])
    source_row = inventory.get(CHECKPOINT_SOURCE_REL)
    assert source_row is not None, f"checkpoint omits {CHECKPOINT_SOURCE_REL}"
    checkpoint_source = evidence / "Raw112Canonical38AfterRaw39.lean"
    assert checkpoint_source.is_file()
    source_sha256 = raw39.sha(checkpoint_source)
    assert checkpoint_source.stat().st_size == source_row["size"]
    assert source_sha256 == source_row["sha256"], "Raw112 theorem source differs from authenticated checkpoint inventory"

    # Authenticate the original canonical import root and every duplicate copy
    # before compiling. The Raw47 sweep-extension overlay is a second copy, not
    # the parent import root to use for this source revalidation.
    linked, candidates = resolve_raw112_import_root(work, receipt, manifest)
    original_root_sha256 = receipt["roots"][MODULE]
    parent_cover_sha256 = raw39.sha(linked / "Raw112ClosedCover.olean")

    # compile_one writes <source-stem>.olean into its linked directory and
    # requires that output not to exist. Build a hard-linked import view without
    # the existing Raw112 root, compile there, and require the new object to
    # reproduce the accepted hash. Leave checkpoint objects untouched so
    # dependent accepted theorem objects remain linked to the same inputs.
    source = work / "Raw112Canonical38AfterRaw39.lean"
    shutil.copy2(checkpoint_source, source)
    revalidation_linked = work / "raw112-revalidation-linked"
    revalidation_linked.mkdir()
    for object_path in linked.glob("*.olean"):
        if object_path.name == MODULE:
            continue
        os.link(object_path, revalidation_linked / object_path.name)

    root, profiles = raw39.source_check(source, revalidation_linked, evidence, TARGETS)
    assert root.name == MODULE
    root_sha256 = raw39.sha(root)
    assert all(set(axioms) <= ALLOWED for axioms in profiles.values()), profiles

    if root_sha256 != original_root_sha256:
        raise ValueError(
            "revalidated Raw112 root differs from the checkpoint-authenticated source receipt: "
            f"expected {original_root_sha256}, observed {root_sha256}"
        )
    ancestor_targets = raw39.RAW39_BRIDGE + raw39.RAW39_SUCCESSOR
    cumulative_profiles = merge_revalidated_profiles(
        receipt["theorems"], profiles, TARGETS, ancestor_targets, ALLOWED
    )
    shutil.rmtree(revalidation_linked)
    source.unlink()

    current_revision = subprocess.check_output(
        ["git", "rev-parse", "HEAD"], cwd=REPO, text=True,
    ).strip()
    roots = dict(receipt.get("roots", {}))
    roots[MODULE] = root_sha256
    receipt["original_source_revision"] = args.original_source_revision
    receipt["source_revision"] = current_revision
    receipt["source_sha256"] = source_sha256
    receipt["root_olean_sha256"] = root_sha256
    receipt["roots"] = roots
    receipt["theorems"] = cumulative_profiles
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
        "theorem_source_checkpoint_path": CHECKPOINT_SOURCE_REL,
        "theorem_source_sha256": source_sha256,
        "checkpoint_manifest_sha256": raw39.sha(manifest_path),
        "pre_revalidation_root_sha256": original_root_sha256,
        "root_olean_sha256": root_sha256,
        "raw112_parent_cover_olean_sha256": parent_cover_sha256,
        "raw112_import_root": linked.relative_to(work).as_posix(),
        "duplicate_object_paths": sorted(path.relative_to(work).as_posix() for path in candidates),
        "recompiled_theorem_profiles": sorted(TARGETS),
        "retained_ancestor_theorem_profiles": sorted(ancestor_targets),
    }
    resolve_raw112_import_root(work, receipt)
    receipt_path.write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n")
    print(json.dumps(receipt["revalidation"], indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
