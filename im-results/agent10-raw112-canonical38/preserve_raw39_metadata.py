#!/usr/bin/env python3
"""Preserve authenticated Raw39 source metadata for a later Canonical37 closure."""

import json
import shutil
from pathlib import Path


def preserve_raw39_source_metadata(work: Path, evidence: Path) -> None:
    parent_root = work / "raw39-parent" / "accepted"
    parent_receipt_path = parent_root / "evidence" / "parent-accepted.json"
    metadata_root = parent_root / "metadata"
    assert parent_receipt_path.is_file(), parent_receipt_path
    parent_receipt = json.loads(parent_receipt_path.read_text())
    onele_producer = parent_receipt["producers"]["0LA"]

    manifest_matches = []
    for manifest_path in sorted(metadata_root.rglob("manifest.json")):
        candidate = json.loads(manifest_path.read_text())
        if candidate.get("artifact_name") != "raw39-0LA-semantic-proof":
            continue
        if str(candidate.get("workflow", {}).get("run_id")) != str(onele_producer["run_id"]):
            continue
        raw39la = [item for item in candidate.get("modules", [])
                   if item.get("module") == "Raw39LAComplete"]
        if raw39la:
            assert len(raw39la) == 1
            manifest_matches.append((manifest_path, candidate, raw39la[0]))

    assert len(manifest_matches) == 1, (
        "expected the accepted 0LA producer manifest containing Raw39LAComplete; "
        f"found {len(manifest_matches)}"
    )
    raw39_manifest_path, raw39_manifest, raw39la_entry = manifest_matches[0]
    assert raw39_manifest["artifact_name"] == "raw39-0LA-semantic-proof"
    assert str(raw39_manifest["workflow"]["run_id"]) == str(onele_producer["run_id"])
    assert raw39_manifest["proof_source_revision"] == onele_producer["source_revision"]
    assert raw39la_entry["source_sha256"] and raw39la_entry["olean_sha256"]

    # The Raw112 chunked merge must emit this receipt in the outer evidence
    # directory before this preservation step runs.
    object_merge_path = evidence / "object-merge.json"
    assert object_merge_path.is_file(), object_merge_path

    evidence.mkdir(parents=True, exist_ok=True)
    shutil.copy2(parent_receipt_path, evidence / "raw39-parent-accepted.json")
    shutil.copy2(raw39_manifest_path, evidence / "raw39-la-source-manifest.json")
    shutil.copy2(object_merge_path, evidence / "raw39-object-merge.json")
