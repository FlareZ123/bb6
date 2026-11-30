#!/usr/bin/env python3
"""Source-check the live Raw47 complement after accepted Raw39+Raw112 Canonical38.

Run only after agent10's accepted-source consumer has successfully populated
the same --work tree. This produces a conditional theorem; it does *not*
silently import or assume the Raw47 parent Cover as an established axiom.
"""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]
sys.path.insert(0, str(HERE.parent / "agent32-raw42"))
sys.path.insert(0, str(HERE.parent / "agent10-raw42-after-raw47"))
import check_canonical39_after_raw39 as raw39
from raw112_import_root import resolve_raw112_import_root

NS = "BB6.Agent29Raw47AfterRaw112Conditional"
REQUIRED = [
    NS + ".p47_count38",
    NS + ".p47_root",
    NS + ".count37",
    NS + ".raw47_removed",
    NS + ".conditional_sound",
    NS + ".conditional_exact_at_champion",
]

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work", required=True, type=Path)
    a = parser.parse_args()
    work = a.work.resolve()
    assert (work / "evidence" / "raw112-after-raw39-canonical38.json").is_file(), (
        "accepted Raw112/Raw39 predecessor must be source-checked first")
    predecessor = json.loads(
        (work / "evidence" / "raw112-after-raw39-canonical38.json").read_text())
    assert predecessor["remaining_residual_count"] == 38
    assert predecessor["raw112_parent_theorem"] == "BB6.Agent47Raw112.parent_cover"
    assert predecessor["exact_at_champion_score"] == (
        "BB6.Agent10Raw112Canonical38AfterRaw39.exact_at_champion_score")
    linked, _ = resolve_raw112_import_root(work, predecessor)
    source = HERE / "Raw47Canonical37ConditionalAfterRaw112.lean"
    evidence = work / "evidence"
    out = evidence / "raw47-conditional-after-raw112-canonical37.json"
    original_report = json.loads(out.read_text())
    manifest_path = work / "checkpoint.json"
    manifest = json.loads(manifest_path.read_text())
    assert predecessor["original_source_revision"] == manifest["proof_source_revision"]
    assert original_report["predecessor_source_revision"] == manifest["proof_source_revision"]
    source_sha256 = raw39.sha(source)
    assert original_report["source_sha256"] == source_sha256

    inventory = {row["path"]: row for row in manifest["files"]}
    receipt_row = inventory.get(out.relative_to(work).as_posix())
    assert receipt_row is not None
    assert receipt_row["size"] == out.stat().st_size
    assert receipt_row["sha256"] == raw39.sha(out)

    module = source.stem + ".olean"
    candidates = sorted(path for path in work.rglob(module) if path.is_file())
    expected_root_sha256 = original_report["root_olean_sha256"]
    assert candidates and expected_root_sha256
    allowed_paths = {
        linked / module,
        linked / "raw47-sweep-extension" / "linked" / module,
    }
    assert set(candidates) <= allowed_paths, [str(path) for path in candidates]
    assert linked / module in candidates
    for candidate in candidates:
        assert raw39.sha(candidate) == expected_root_sha256, candidate
        row = inventory.get(candidate.relative_to(work).as_posix())
        assert row is not None, candidate
        assert row["size"] == candidate.stat().st_size
        assert row["sha256"] == raw39.sha(candidate)

    # Recompile the accepted conditional source in an isolated import view.
    # This proves it still elaborates against the revalidated Raw112 root while
    # preserving the checkpoint's accepted object and its dependent full proof.
    revalidation_linked = work / "raw47-conditional-revalidation-linked"
    revalidation_linked.mkdir()
    for object_path in linked.glob("*.olean"):
        if object_path.name == module:
            continue
        os.link(object_path, revalidation_linked / object_path.name)
    root, profiles = raw39.source_check(
        source, revalidation_linked, evidence, REQUIRED
    )
    assert root.name == module
    recompiled_root_sha256 = raw39.sha(root)
    assert recompiled_root_sha256 == expected_root_sha256, (
        expected_root_sha256, recompiled_root_sha256
    )
    old_profiles = original_report["theorems"]
    assert set(profiles) == set(old_profiles)
    for theorem, axioms in profiles.items():
        assert set(axioms) == set(old_profiles[theorem]), theorem
    shutil.rmtree(revalidation_linked)

    current_revision = subprocess.check_output(
        ["git", "rev-parse", "HEAD"], cwd=REPO, text=True
    ).strip()
    report = {
        "status": "source-checked conditional Raw47 removal after accepted Raw112 Canonical38",
        "source_revision": current_revision,
        "predecessor_remaining_residual_count": 38,
        "remaining_residual_count_conditional_on_raw47_cover": 37,
        "raw47_parent_table": "1RB---_1RC---_0RD---_1LD0RC_------_------",
        "raw47_cover_hypothesis": "Cover (WeightedBound 6766859) p47",
        "predecessor_source_revision": predecessor["source_revision"],
        "source_sha256": source_sha256,
        "root_olean_sha256": recompiled_root_sha256,
        "theorems": profiles,
        "revalidation": {
            "method": "original-source recompile against authenticated Raw112 Canonical38",
            "original_source_revision": original_report["source_revision"],
            "original_predecessor_source_revision": original_report["predecessor_source_revision"],
            "revalidated_source_revision": current_revision,
            "root_olean_sha256": recompiled_root_sha256,
            "checkpoint_manifest_sha256": raw39.sha(manifest_path),
            "candidate_paths": sorted(path.relative_to(work).as_posix() for path in candidates),
        },
    }
    out.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print("PASS: Raw47 occurs exactly once after accepted Raw112; "
          "conditional 38->37 roster source checked", flush=True)

if __name__ == "__main__":
    main()
