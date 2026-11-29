#!/usr/bin/env python3
"""Discharge Raw43 from an already authenticated Raw112-first Canonical37 workspace.

The predecessor replay is intentionally not repeated: the existing
agent25-raw43-after-canonical37 workflow first runs check_canonical37_after_raw47.py,
then invokes this script against that exact workspace.  This script authenticates
the complete Raw43 parent artifact, merges its object closure with Canonical37
using the established kernel-equivalence collision check, and source-checks the
integrated 37 -> 36 theorem.
"""
from __future__ import annotations

import argparse
import hashlib
import importlib.util
import json
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]
A11 = HERE.parent / "agent11-raw39"
A17 = HERE.parent / "agent17-raw47-after-raw112"
A25 = HERE.parent / "agent25-raw43"

sys.path.insert(0, str(A11))
spec = importlib.util.spec_from_file_location("a17_raw47_after_raw112", A17 / "consume.py")
a17 = importlib.util.module_from_spec(spec)
assert spec.loader is not None
spec.loader.exec_module(a17)

import consume_raw39_after_canonical40 as raw39_helper

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
PARENT_NS = "BB6.Agent38Raw43ParentComplete"
INTEGRATED_NS = "BB6.Agent25Raw43AfterCanonical37Integrated"
TARGETS = [
    INTEGRATED_NS + ".raw43_literal_agreement",
    INTEGRATED_NS + ".raw43_cover",
    INTEGRATED_NS + ".sound_integrated",
    INTEGRATED_NS + ".sound_at",
    INTEGRATED_NS + ".exact_at_champion_score",
]


def sha(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1024 * 1024), b""):
            digest.update(chunk)
    return digest.hexdigest()


def gh_json(endpoint: str) -> dict:
    return json.loads(subprocess.check_output(
        ["gh", "api", endpoint], cwd=REPO, text=True
    ))


def authenticate_parent(run_id: int, destination: Path, evidence: Path):
    meta = gh_json(f"repos/FlareZ123/bb6/actions/runs/{run_id}")
    assert meta["conclusion"] == "success", meta.get("conclusion")
    assert meta["event"] == "workflow_dispatch", meta.get("event")
    assert meta["path"] == ".github/workflows/agent10-four-hole.yml", meta.get("path")
    assert "raw43-parent-reuse raw43=complete" in meta.get("display_title", ""), meta.get("display_title")

    listing = gh_json(f"repos/FlareZ123/bb6/actions/runs/{run_id}/artifacts")
    matches = [
        item for item in listing.get("artifacts", [])
        if item.get("name") == "raw43-parent-complete-proof" and not item.get("expired")
    ]
    assert len(matches) == 1, matches
    artifact = matches[0]

    destination.mkdir(parents=True, exist_ok=False)
    subprocess.run([
        "gh", "run", "download", str(run_id),
        "-n", "raw43-parent-complete-proof",
        "-D", str(destination),
    ], cwd=REPO, check=True)

    manifest_path = destination / "manifest.json"
    assert manifest_path.is_file(), manifest_path
    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    assert manifest["schema_version"] == 1
    assert manifest["artifact_name"] == "raw43-parent-complete-proof"
    assert str(manifest["workflow"]["run_id"]) == str(run_id)
    assert manifest["workflow"]["workflow_head_sha"] == meta["head_sha"]
    assert manifest["proof_source_revision"] == meta["head_sha"]
    assert manifest["claim"]["theorem"] == PARENT_NS + ".all_completions"
    assert manifest["claim"]["weighted_bound"] == 11292

    root_entries = [entry for entry in manifest["modules"] if entry["module"] == "Raw43ParentComplete"]
    assert len(root_entries) == 1, root_entries
    root_entry = root_entries[0]
    expected_source = HERE / "Raw43ParentComplete.lean"
    assert root_entry["source_sha256"] == sha(expected_source), (
        root_entry.get("source_path"), root_entry["source_sha256"], sha(expected_source)
    )
    root_object = destination / root_entry["olean_path"]
    assert root_object.is_file(), root_object
    assert sha(root_object) == root_entry["olean_sha256"]

    version = subprocess.check_output(["lean", "--version"], cwd=REPO, text=True).strip()
    assert version == manifest["lean_version"], (version, manifest["lean_version"])
    prefix = Path(subprocess.check_output(
        ["lean", "--print-prefix"], cwd=REPO, text=True
    ).strip())
    compiler = prefix / "bin" / "lean"
    assert sha(compiler) == manifest["lean_binary"]["sha256"]

    subprocess.run([
        sys.executable, str(REPO / "tools/verify_lean_artifact_union.py"),
        str(destination),
    ], cwd=REPO, check=True)

    audit_log = destination / "audit.log"
    assert audit_log.is_file(), audit_log
    subprocess.run([
        sys.executable, str(REPO / "im-results/agent4-raw109/audit_axioms.py"),
        str(audit_log),
        PARENT_NS + ".cover",
        PARENT_NS + ".all_completions",
    ], cwd=REPO, check=True)

    receipt = {
        "run_id": run_id,
        "head_sha": meta["head_sha"],
        "artifact_id": artifact["id"],
        "artifact_name": artifact["name"],
        "artifact_digest": artifact.get("digest"),
        "theorem": manifest["claim"]["theorem"],
        "weighted_bound": manifest["claim"]["weighted_bound"],
        "root_module": root_entry["module"],
        "root_source_sha256": root_entry["source_sha256"],
        "root_olean_sha256": root_entry["olean_sha256"],
        "lean_version": manifest["lean_version"],
        "lean_binary_sha256": manifest["lean_binary"]["sha256"],
    }
    (evidence / "raw43-parent-accepted-receipt.json").write_text(
        json.dumps(receipt, indent=2, sort_keys=True) + "\n",
        encoding="utf-8",
    )
    return destination, receipt


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--canonical37-work", type=Path, required=True)
    parser.add_argument("--parent-run-id", type=int, required=True)
    parser.add_argument("--work", type=Path, required=True)
    args = parser.parse_args()

    canonical37_work = args.canonical37_work.resolve()
    canonical = canonical37_work / "canonical"
    predecessor_path = canonical37_work / "evidence" / "canonical37-raw47-after-raw112.json"
    assert predecessor_path.is_file(), predecessor_path
    assert canonical.is_dir(), canonical
    predecessor = json.loads(predecessor_path.read_text(encoding="utf-8"))
    assert predecessor["remaining_residual_count"] == 37, predecessor
    assert predecessor["exact_at_champion_score"] == (
        "BB6.Agent17Raw47AfterRaw112Integrated.exact_at_champion_score"
    )
    assert (canonical / "Raw47AfterRaw112Integrated.olean").is_file()
    assert (canonical / "Raw43AfterCanonical37Conditional.olean").is_file()

    work = args.work.resolve()
    work.mkdir(parents=True, exist_ok=False)
    evidence = work / "evidence"
    evidence.mkdir()

    parent_dir, parent_receipt = authenticate_parent(
        args.parent_run_id, work / "raw43-parent", evidence
    )

    linked = work / "linked"
    raw39_helper.merge_objects(linked, canonical, parent_dir, evidence)

    root, profiles = a17.raw39.source_check(
        A25 / "Raw43AfterCanonical37Integrated.lean",
        linked,
        evidence,
        TARGETS,
    )
    assert set(profiles) == set(TARGETS), (set(profiles), set(TARGETS))
    assert all(set(ax) <= ALLOWED for ax in profiles.values()), profiles
    shutil.copy2(root, evidence / root.name)
    shutil.copy2(A25 / "Raw43AfterCanonical37Integrated.lean", evidence)

    report = {
        "status": "source-accepted Raw43 Cover consumed on authenticated Canonical37",
        "source_revision": subprocess.check_output(
            ["git", "rev-parse", "HEAD"], cwd=REPO, text=True
        ).strip(),
        "previous_residual_count": 37,
        "remaining_residual_count": 36,
        "predecessor": predecessor,
        "raw43_parent": parent_receipt,
        "integrated_theorem": INTEGRATED_NS + ".sound_integrated",
        "exact_at_champion_score": INTEGRATED_NS + ".exact_at_champion_score",
        "axioms": profiles,
        "root": root.name,
        "root_sha256": sha(root),
        "object_merge": json.loads((evidence / "object-merge.json").read_text()),
    }
    (evidence / "raw43-after-canonical37-integrated.json").write_text(
        json.dumps(report, indent=2, sort_keys=True) + "\n",
        encoding="utf-8",
    )
    print(
        "PASS: authenticated Canonical37 Raw47 lineage plus complete Raw43 parent; "
        "integrated conditional successor retains 36 Covers",
        flush=True,
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
