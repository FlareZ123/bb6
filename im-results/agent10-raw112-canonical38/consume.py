#!/usr/bin/env python3
"""Consume the source-accepted Raw112 parent on the accepted Raw39 Canonical39 frontier."""
import argparse
import json
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
SIBLINGS = HERE.parent
REPO = HERE.parents[1]
A32 = SIBLINGS / "agent32-raw42"
A11 = SIBLINGS / "agent11-raw39"
A17 = SIBLINGS / "agent17-raw112-canonical58"
sys.path.insert(0, str(A32))
sys.path.insert(0, str(A17))

import check_canonical39_after_raw39 as raw39
import assemble_canonical58_raw112_graft as raw112

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
TARGET_NS = "BB6.Agent10Raw112Canonical38AfterRaw39"
TARGETS = [
    TARGET_NS + ".p112_count39",
    TARGET_NS + ".p112_cover",
    TARGET_NS + ".count38",
    TARGET_NS + ".raw112_removed",
    TARGET_NS + ".sound_integrated",
    TARGET_NS + ".sound_at",
    TARGET_NS + ".exact_at_champion_score",
]


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--work", type=Path, required=True)
    ap.add_argument("--raw112-run-id", type=int, default=46146501930)
    ap.add_argument("--onele-run", type=int, default=46114235329)
    ap.add_argument("--chunk-size", type=int, default=64)
    a = ap.parse_args()

    work = a.work.resolve()
    work.mkdir(parents=True, exist_ok=False)
    evidence = work / "evidence"
    evidence.mkdir()

    # Reconstruct and source-elaborate the exact accepted Raw39 Canonical39
    # lineage rather than assuming a roster count from a receipt.
    canonical, predecessor = raw39.canonical_source(work / "canonical")
    canonical40_delta = work / "canonical" / "evidence" / "canonical40-raw57-delta.json"
    if canonical40_delta.is_file():
        shutil.copy2(canonical40_delta, evidence / "canonical40-raw57-delta.json")
    parent_linked, parent = raw39.accepted_parent(work / "raw39-parent", a.onele_run)
    assert parent["bound"] == 28311 and len(parent["producers"]) == 11

    tool = raw39.compile_stage_kernel(work, canonical)
    transport, staged_objects, staged_names = raw39.relocate_chunked(
        producer_files=sorted(parent_linked.glob("*.olean")),
        base=canonical,
        work=work / "raw39-staged",
        root_module="Raw39CompleteJoin",
        root_names=["BB6.Agent11Raw39Closed.parent_bound"],
        prefix="A10Raw39Slice",
        tool=tool,
        comparator_batch=A11 / "CompareKernelImportsBatch.lean",
        allow_compatible=True,
        chunk_size=a.chunk_size,
    )
    assert transport["complete"]
    (evidence / "raw39-replay-report.json").write_text(
        json.dumps(transport, indent=2, sort_keys=True) + "\n")
    assert "BB6.Agent11Raw39Closed.parent_bound" in staged_names
    # Record the exact object merge used by the later Canonical37 closure
    # exporter.  This path only accepts byte-identical existing objects;
    # any namespace collision fails before a receipt can be written.
    staged_files = sorted(staged_objects.glob("*.olean"))
    canonical_count = len(list(canonical.glob("*.olean")))
    for f in staged_files:
        dest = canonical / f.name
        if dest.exists():
            assert raw39.sha(dest) == raw39.sha(f), f.name
        else:
            shutil.copy2(f, dest)
    (evidence / "object-merge.json").write_text(
        json.dumps({
            "canonical_count": canonical_count,
            "raw39_count": len(staged_files),
            "merged_count": len(list(canonical.glob("*.olean"))),
            "kernel_equivalent_duplicates": [],
            "conflicts": [],
        }, indent=2, sort_keys=True) + "\\n"
    )

    bridge = raw39.generated_bridge(
        work, transport["staged_root"], staged_names,
        namespace="A10Raw39Slice",
        compatible=(transport.get("mode") == "authenticated-original-compatible-link"),
    )
    profiles = {}
    roots = {}
    for source, targets in [
        (bridge, raw39.RAW39_BRIDGE),
        (A11 / "Raw39Canonical39Successor.lean", raw39.RAW39_SUCCESSOR),
    ]:
        root, p = raw39.source_check(source, canonical, evidence, targets)
        roots[root.name] = raw39.sha(root)
        profiles.update(p)

    # Source-closure metadata is optional for the accepted Raw112 proof.
    # If preservation fails, keep the theorem run intact and let the optional
    # Canonical37 exporter refuse to publish an incomplete closure.
    try:
        # Preserve the exact Raw39 1LE source manifest and accepted-parent receipt.
        # Raw39LAComplete is generated, not tracked; a later Canonical37 closure must
        # regenerate it and bind both its source and .olean hashes to this producer pin.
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
        object_merge_path = evidence / "object-merge.json"
        assert object_merge_path.is_file(), object_merge_path
        shutil.copy2(parent_receipt_path, evidence / "raw39-parent-accepted.json")
        shutil.copy2(raw39_manifest_path, evidence / "raw39-la-source-manifest.json")
        shutil.copy2(object_merge_path, evidence / "raw39-object-merge.json")

    except Exception as exc:
        (evidence / "raw39-source-preservation-error.txt").write_text(
            f"{type(exc).__name__}: {exc}\n"
        )

    # Preserve only the generated Raw39 replay sources before reclaiming the
    # bulky staging directory.  A later Canonical37 closure export needs these
    # exact source files to rebuild the import graph; the copied .olean objects
    # remain in the canonical linked environment.
    generated_sources = work / "raw39-generated-sources"
    generated_sources.mkdir(exist_ok=True)
    for source_path in sorted((work / "raw39-staged").rglob("*.lean")):
        relative = source_path.relative_to(work / "raw39-staged")
        destination = generated_sources / relative
        destination.parent.mkdir(parents=True, exist_ok=True)
        if destination.exists():
            assert raw39.sha(destination) == raw39.sha(source_path), relative
        else:
            shutil.copy2(source_path, destination)

    # Preserve replay metadata before reclaiming the bulky stage objects.
    # KernelStage emits native .olean chunks without compilable .lean source;
    # the report and per-stage imports/object lists are required to describe
    # those modules in a later Canonical37 closure manifest.
    staged = work / "raw39-staged"
    if staged.is_dir():
        shutil.copytree(
            staged,
            work / "raw39-replay-metadata",
            ignore=shutil.ignore_patterns("objects", "*.olean"),
            dirs_exist_ok=True,
        )
    # Raw39's selected replay objects and source-checked bridge are now in the
    # canonical linked environment. Reclaim duplicate parent/staging trees
    # before downloading Raw112's ~1.17 GB accepted proof artifact.
    shutil.rmtree(work / "raw39-parent", ignore_errors=True)
    shutil.rmtree(work / "raw39-staged", ignore_errors=True)

    # Authenticate the already source-accepted 24-branch Raw112 parent artifact,
    # then merge its exact object family into the reconstructed Canonical39
    # environment with source/import/compiler identity checks.
    raw112_work = work / "raw112-parent"
    raw112_work.mkdir()
    meta, dirs, summary = raw112.verify_raw112_parent(raw112_work, a.raw112_run_id)
    copied = []
    link_audit = {}
    raw112.selected.add_family(
        {"root": "Raw112ClosedCover"}, dirs, canonical, copied, link_audit)
    assert (canonical / "Raw112ClosedCover.olean").is_file()

    source = HERE / "Raw112Canonical38AfterRaw39.lean"
    root, p = raw39.source_check(source, canonical, evidence, TARGETS)
    roots[root.name] = raw39.sha(root)
    profiles.update(p)
    assert all(set(ax) <= ALLOWED for ax in profiles.values()), profiles

    report = {
        "status": "source-checked Raw112 successor of accepted Raw39 Canonical39",
        "source_revision": subprocess.check_output(
            ["git", "rev-parse", "HEAD"], cwd=REPO, text=True).strip(),
        "accepted_predecessor": predecessor,
        "raw39_parent": parent,
        "raw39_transport_mode": transport["mode"],
        "raw39_transport_affected_modules": transport["affected_modules"],
        "previous_residual_count": 39,
        "remaining_residual_count": 38,
        "raw112_run_id": a.raw112_run_id,
        "raw112_artifact_name": meta["artifact_name"],
        "raw112_artifact_id": meta["artifact_id"],
        "raw112_artifact_sha256": meta["artifact_digest"],
        "raw112_parent_table": raw112.RAW112_TABLE,
        "raw112_parent_theorem": raw112.RAW112_THEOREM,
        "raw112_weighted_bound": 100000,
        "raw112_retry_summary": summary,
        "raw112_link_audit": link_audit,
        "theorems": profiles,
        "roots": roots,
        "exact_at_champion_score": TARGET_NS + ".exact_at_champion_score",
    }
    (evidence / "raw112-after-raw39-canonical38.json").write_text(
        json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(
        "PASS: accepted Raw39 Canonical39 -> Raw112 -> Canonical38; "
        "exactly 38 Cover obligations remain",
        flush=True,
    )


if __name__ == "__main__":
    main()
