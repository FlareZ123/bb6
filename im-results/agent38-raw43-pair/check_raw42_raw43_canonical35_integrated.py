#!/usr/bin/env python3
"""Authenticate the two parent Covers and source-check their combined Canonical35 consumer.

This script is intended to run *after* the existing Agent25 Canonical37 workflow
has built and source-checked the Raw47-after-Raw112 predecessor plus the
Raw42/Raw43 conditional modules.  It does not repeat the expensive Raw47 replay.
"""
from __future__ import annotations

import argparse
import hashlib
import importlib.util
import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]
A11 = HERE.parent / "agent11-raw39"
A17 = HERE.parent / "agent17-raw47-after-raw112"
A10 = HERE.parent / "agent10-raw42-after-raw47"
A32 = HERE.parent / "agent32-raw42"

sys.path.insert(0, str(A11))
spec = importlib.util.spec_from_file_location("a17_raw47_after_raw112", A17 / "consume.py")
a17 = importlib.util.module_from_spec(spec)
assert spec.loader is not None
spec.loader.exec_module(a17)

import consume_raw39_after_canonical40 as raw39_helper

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
RAW42_NS = "BB6.Agent17Raw42AcceptedParent"
RAW43_NS = "BB6.Agent38Raw43ParentComplete"
INTEGRATED_NS = "BB6.Agent38Raw42Raw43Canonical35Integrated"

RAW42_TARGETS = [
    "BB6.Agent10Raw42Canonical36AfterRaw47.literal_eq_accepted_parent",
    "BB6.Agent10Raw42Canonical36AfterRaw47.p42_cover",
    "BB6.Agent10Raw42Canonical36AfterRaw47.count36",
    "BB6.Agent10Raw42Canonical36AfterRaw47.sound_integrated",
    "BB6.Agent10Raw42Canonical36AfterRaw47.sound_at",
    "BB6.Agent10Raw42Canonical36AfterRaw47.exact_at_champion_score",
]
CONDITIONAL_TARGETS = [
    "BB6.Agent10Raw42Raw43Canonical35Conditional.p43_count36",
    "BB6.Agent10Raw42Raw43Canonical35Conditional.p43_root",
    "BB6.Agent10Raw42Raw43Canonical35Conditional.count35",
    "BB6.Agent10Raw42Raw43Canonical35Conditional.raw43_removed",
    "BB6.Agent10Raw42Raw43Canonical35Conditional.raw42_remains_removed",
    "BB6.Agent10Raw42Raw43Canonical35Conditional.conditional_sound",
    "BB6.Agent10Raw42Raw43Canonical35Conditional.conditional_exact_at_champion",
]
INTEGRATED_TARGETS = [
    INTEGRATED_NS + ".raw42_cover",
    INTEGRATED_NS + ".raw43_literal_agreement",
    INTEGRATED_NS + ".raw43_cover",
    INTEGRATED_NS + ".sound_integrated",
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


def authenticate_parent(
    run_id: int,
    destination: Path,
    outer_artifact_name: str,
    workflow_path: str,
    display_fragment: str,
    manifest_artifact_name: str,
    theorem: str,
    weighted_bound: int,
    root_module: str,
    source_file: Path,
    audit_script: Path,
    audit_targets: list[str],
):
    meta = gh_json(f"repos/FlareZ123/bb6/actions/runs/{run_id}")
    assert meta["conclusion"] == "success", meta.get("conclusion")
    assert meta["event"] == "workflow_dispatch", meta.get("event")
    assert meta["path"] == workflow_path, meta.get("path")
    assert display_fragment in meta.get("display_title", ""), meta.get("display_title")

    listing = gh_json(f"repos/FlareZ123/bb6/actions/runs/{run_id}/artifacts")
    matches = [
        item for item in listing.get("artifacts", [])
        if item.get("name") == outer_artifact_name and not item.get("expired")
    ]
    assert len(matches) == 1, matches
    artifact = matches[0]

    destination.mkdir(parents=True, exist_ok=False)
    subprocess.run([
        "gh", "run", "download", str(run_id),
        "--repo", "FlareZ123/bb6",
        "-n", outer_artifact_name,
        "-D", str(destination),
    ], cwd=REPO, check=True)

    manifests = list(destination.rglob("manifest.json"))
    assert len(manifests) == 1, manifests
    manifest_path = manifests[0]
    objects_dir = manifest_path.parent
    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    assert manifest["schema_version"] == 1
    assert manifest["artifact_name"] == manifest_artifact_name
    assert str(manifest["workflow"]["run_id"]) == str(run_id)
    assert manifest["workflow"]["workflow_head_sha"] == meta["head_sha"]
    assert manifest["proof_source_revision"] == meta["head_sha"]
    assert manifest["claim"]["theorem"] == theorem
    assert manifest["claim"]["weighted_bound"] == weighted_bound

    root_entries = [
        entry for entry in manifest["modules"] if entry["module"] == root_module
    ]
    assert len(root_entries) == 1, root_entries
    root_entry = root_entries[0]
    assert root_entry["source_sha256"] == sha(source_file), (
        root_entry.get("source_path"), root_entry["source_sha256"], sha(source_file)
    )
    root_object = objects_dir / root_entry["olean_path"]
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
        str(objects_dir),
    ], cwd=REPO, check=True)
    audit_log = objects_dir / "audit.log"
    assert audit_log.is_file(), audit_log
    subprocess.run([
        sys.executable, str(audit_script), str(audit_log), *audit_targets,
    ], cwd=REPO, check=True)

    receipt = {
        "run_id": run_id,
        "head_sha": meta["head_sha"],
        "artifact_id": artifact["id"],
        "artifact_name": artifact["name"],
        "artifact_digest": artifact.get("digest"),
        "manifest_artifact_name": manifest_artifact_name,
        "theorem": theorem,
        "weighted_bound": weighted_bound,
        "root_module": root_module,
        "root_source_sha256": root_entry["source_sha256"],
        "root_olean_sha256": root_entry["olean_sha256"],
        "lean_version": manifest["lean_version"],
        "lean_binary_sha256": manifest["lean_binary"]["sha256"],
    }
    return objects_dir, receipt


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--canonical37-work", type=Path, required=True)
    parser.add_argument("--raw42-run-id", type=int, required=True)
    parser.add_argument("--raw43-run-id", type=int, required=True)
    parser.add_argument("--work", type=Path, required=True)
    args = parser.parse_args()

    canonical37_work = args.canonical37_work.resolve()
    canonical = canonical37_work / "canonical"
    predecessor_path = (
        canonical37_work / "evidence" / "canonical37-raw47-after-raw112.json"
    )
    assert predecessor_path.is_file(), predecessor_path
    assert canonical.is_dir(), canonical
    predecessor = json.loads(predecessor_path.read_text(encoding="utf-8"))
    assert predecessor["remaining_residual_count"] == 37, predecessor
    assert (canonical / "Raw47Canonical37AfterRaw112.olean").is_file()
    assert (canonical / "Raw42Raw43Canonical35Conditional.olean").is_file()

    work = args.work.resolve()
    work.mkdir(parents=True, exist_ok=False)
    evidence = work / "evidence"
    evidence.mkdir()

    raw42_dir, raw42_receipt = authenticate_parent(
        args.raw42_run_id,
        work / "raw42-parent-download",
        "raw42-parent-compose",
        ".github/workflows/agent17-raw42-parent-compose.yml",
        "Agent17 Raw42 twelve-child parent compose",
        "raw42-parent-certified",
        RAW42_NS + ".cover_100006",
        100006,
        "Raw42AcceptedParent",
        A32 / "Raw42AcceptedParent.lean",
        REPO / "im-results/agent32-raw59/check_axioms.py",
        [RAW42_NS + ".cover_100006", RAW42_NS + ".cover_global"],
    )
    raw43_dir, raw43_receipt = authenticate_parent(
        args.raw43_run_id,
        work / "raw43-parent-download",
        "raw43-parent-complete-proof",
        ".github/workflows/agent10-four-hole.yml",
        "raw43-parent-reuse raw43=complete",
        "raw43-parent-complete-proof",
        RAW43_NS + ".all_completions",
        11292,
        "Raw43ParentComplete",
        HERE / "Raw43ParentComplete.lean",
        REPO / "im-results/agent4-raw109/audit_axioms.py",
        [RAW43_NS + ".cover", RAW43_NS + ".all_completions"],
    )

    merge42_evidence = evidence / "merge-raw42"
    merge42_evidence.mkdir()
    linked42 = work / "linked-with-raw42"
    raw39_helper.merge_objects(linked42, canonical, raw42_dir, merge42_evidence)

    root, profiles42 = a17.raw39.source_check(
        A10 / "Raw42AfterCanonical37Conditional.lean",
        linked42,
        evidence,
        [
            "BB6.Agent10Raw42AfterCanonical37Conditional.parent_count37",
            "BB6.Agent10Raw42AfterCanonical37Conditional.parent_root",
            "BB6.Agent10Raw42AfterCanonical37Conditional.count36",
            "BB6.Agent10Raw42AfterCanonical37Conditional.removed_parent_absent",
            "BB6.Agent10Raw42AfterCanonical37Conditional.conditional_sound",
            "BB6.Agent10Raw42AfterCanonical37Conditional.conditional_exact_at_champion",
        ],
    )
    root, profiles_raw42 = a17.raw39.source_check(
        A10 / "Raw42Canonical36AfterRaw47.lean",
        linked42,
        evidence,
        RAW42_TARGETS,
    )
    root, profiles_conditional = a17.raw39.source_check(
        A10 / "Raw42Raw43Canonical35Conditional.lean",
        linked42,
        evidence,
        CONDITIONAL_TARGETS,
    )

    merge43_evidence = evidence / "merge-raw43"
    merge43_evidence.mkdir()
    linked_both = work / "linked-with-raw42-and-raw43"
    raw39_helper.merge_objects(linked_both, linked42, raw43_dir, merge43_evidence)

    root, profiles_integrated = a17.raw39.source_check(
        HERE / "Raw42Raw43Canonical35Integrated.lean",
        linked_both,
        evidence,
        INTEGRATED_TARGETS,
    )
    assert all(
        set(ax) <= ALLOWED
        for profiles in (profiles42, profiles_raw42, profiles_conditional, profiles_integrated)
        for ax in profiles.values()
    ), {
        "raw42_conditional": profiles42,
        "raw42_integrated": profiles_raw42,
        "conditional35": profiles_conditional,
        "integrated35": profiles_integrated,
    }
    shutil.copy2(root, evidence / root.name)
    shutil.copy2(HERE / "Raw42Raw43Canonical35Integrated.lean", evidence)

    report = {
        "status": "source-accepted Raw42 + Raw43 parent Covers consumed on authenticated Canonical37",
        "source_revision": subprocess.check_output(
            ["git", "rev-parse", "HEAD"], cwd=REPO, text=True
        ).strip(),
        "previous_residual_count": 37,
        "remaining_residual_count": 35,
        "predecessor": predecessor,
        "raw42_parent": raw42_receipt,
        "raw43_parent": raw43_receipt,
        "theorem": INTEGRATED_NS + ".sound_integrated",
        "exact_at_champion_score": INTEGRATED_NS + ".exact_at_champion_score",
        "axioms": {
            "raw42_conditional": profiles42,
            "raw42_integrated": profiles_raw42,
            "conditional35": profiles_conditional,
            "integrated35": profiles_integrated,
        },
        "root": root.name,
        "root_sha256": sha(root),
        "merge_raw42": json.loads(
            (merge42_evidence / "object-merge.json").read_text()
        ),
        "merge_raw43": json.loads(
            (merge43_evidence / "object-merge.json").read_text()
        ),
    }
    (evidence / "raw42-raw43-canonical35-integrated.json").write_text(
        json.dumps(report, indent=2, sort_keys=True) + "\n",
        encoding="utf-8",
    )
    print(
        "PASS: authenticated Canonical37 + Raw42 parent + Raw43 parent; "
        "integrated Canonical35 theorem leaves 35 Covers",
        flush=True,
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
