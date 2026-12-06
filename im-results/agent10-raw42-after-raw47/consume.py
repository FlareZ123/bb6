#!/usr/bin/env python3
"""Consume a source-accepted Raw42 parent on the authenticated Canonical37 lineage."""

from __future__ import annotations

import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]
SIBLINGS = HERE.parent
sys.path.insert(0, str(REPO / "tools"))
from immutable_object_views import hardlink_object, merge_objects, require_space, allocated_inventory
import raw42_replay_checkpoint as raw42_checkpoint
sys.path.insert(0, str(HERE))
import export_canonical37 as canonical37_export

A10 = SIBLINGS / "agent10-raw112-canonical38"
A29 = SIBLINGS / "agent29-raw47-after-raw112"
A11 = SIBLINGS / "agent11-raw39"

_spec = importlib.util.spec_from_file_location(
    "a29_raw47_after_raw112_full",
    A29 / "full.py",
)
a29 = importlib.util.module_from_spec(_spec)
assert _spec.loader is not None
_spec.loader.exec_module(a29)

sys.path.insert(0, str(A11))
from chunked_kernel_replay import relocate_chunked

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
PARENT_THEOREM = "BB6.Agent17Raw42AcceptedParent.cover_100006"
FINAL_PARENT_THEOREM = "BB6.Agent17Raw42AcceptedParent.cover_global"
PARENT_LITERAL = "BB6.Agent17Raw42GlobalBridge.literal"
PARENT_TABLE = "1RB---_1RC---_0RD---_1LD0LB_------_------"
PARENT_BOUND = 100006
COND_NS = "BB6.Agent10Raw42AfterCanonical37Conditional"
COND_TARGETS = [
    COND_NS + ".parent_count37",
    COND_NS + ".count36",
    COND_NS + ".removed_parent_absent",
    COND_NS + ".conditional_sound",
    COND_NS + ".conditional_exact_at_champion",
]
FINAL_NS = "BB6.Agent10Raw42Canonical36AfterRaw47"
FINAL_TARGETS = [
    FINAL_NS + ".literal_eq_accepted_parent",
    FINAL_NS + ".p42_cover",
    FINAL_NS + ".count36",
    FINAL_NS + ".sound_integrated",
    FINAL_NS + ".sound_at",
    FINAL_NS + ".exact_at_champion_score",
]


def sha(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            h.update(block)
    return h.hexdigest()



def verify_checkpoint(run_id: int, downloaded: Path) -> dict:
    """Authenticate a completed Raw47 replay checkpoint before reuse."""
    run = a29.raw47.c.a68.api_json(
        f"repos/FlareZ123/bb6/actions/runs/{run_id}"
    )
    assert run["status"] == "completed", run["status"]
    # A failed/cancelled run can still carry a valid partial replay checkpoint.
    # The downstream full.py revalidates every stage and source-checks the
    # complete Raw47 theorem; never treat this checkpoint as a proof by itself.
    artifacts = a29.raw47.c.a68.api_json(
        f"repos/FlareZ123/bb6/actions/runs/{run_id}/artifacts"
    )["artifacts"]
    matches = [
        item for item in artifacts
        if item["name"] == "raw47-after-raw112-checkpoint"
        and not item["expired"]
    ]
    assert len(matches) == 1, matches
    item = matches[0]

    report_path = downloaded / "report.json"
    objects = downloaded / "objects"
    assert report_path.is_file(), report_path
    assert objects.is_dir(), objects
    report = json.loads(report_path.read_text(encoding="utf-8"))
    chunks = report.get("chunks", [])
    stages = [chunk["stage"] for chunk in chunks]
    stage_files = list(objects.glob("A50Raw47SliceChunk*.olean"))
    assert chunks and len(stages) == len(set(stages))
    assert set(stages) == {path.stem for path in stage_files}
    assert all((objects / (stage + ".olean")).is_file() for stage in stages)

    return {
        "run_id": run_id,
        "head_sha": run["head_sha"],
        "conclusion": run["conclusion"],
        "artifact_id": item["id"],
        "artifact_name": item["name"],
        "artifact_digest": item.get("digest"),
        "chunk_count": len(chunks),
        "affected_modules": report.get("affected_modules"),
    }




def verify_canonical37(run_id: int, downloaded: Path, work: Path) -> tuple[dict, dict, Path]:
    """Authenticate and import a complete, source-accepted Canonical37 closure."""
    run = a29.raw47.c.a68.api_json(
        f"repos/FlareZ123/bb6/actions/runs/{run_id}"
    )
    assert run["status"] == "completed" and run["conclusion"] == "success", run
    artifacts = a29.raw47.c.a68.api_json(
        f"repos/FlareZ123/bb6/actions/runs/{run_id}/artifacts"
    )["artifacts"]
    matches = [
        item for item in artifacts
        if item["name"] == "canonical37-kernel-closure" and not item["expired"]
    ]
    assert len(matches) == 1, matches
    artifact = matches[0]

    manifest_path = downloaded / "manifest.json"
    receipt_path = downloaded / "closure_receipt.json"
    assert manifest_path.is_file() and receipt_path.is_file()
    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    receipt = json.loads(receipt_path.read_text(encoding="utf-8"))
    assert manifest["schema_version"] == 1
    assert manifest["artifact_name"] == "canonical37-kernel-closure"
    assert manifest["claim"] == {
        "theorem": "BB6.Agent29Raw47AfterRaw112.exact_at_champion_score",
        "parent_table": "1RB---_1RC---_0RD---_1LD0RC_------_------",
        "weighted_bound": 6766859,
    }
    assert manifest["proof_source_revision"] == run["head_sha"]
    assert manifest["workflow"]["workflow_head_sha"] == run["head_sha"]
    assert str(manifest["workflow"]["run_id"]) == str(run_id)
    assert receipt["workflow_run_id"] == str(run_id)
    assert receipt["source_revision"] == run["head_sha"]
    assert receipt["manifest_sha256"] == sha(manifest_path)
    assert receipt["root_module"] == "Raw47Canonical37AfterRaw112"
    assert receipt["theorem"] == manifest["claim"]["theorem"]
    assert receipt["previous_residual_count"] == 38
    assert receipt["remaining_residual_count"] == 37
    assert receipt["module_count"] == manifest["module_count"]
    assert receipt["artifact_name"] == artifact["name"]
    assert manifest["lean_version"].startswith("Lean (version 4.36.0-rc2")

    evidence_dir = downloaded / "evidence"
    expected_evidence = set(canonical37_export.EVIDENCE_FILES)
    assert set(receipt["evidence_sha256"]) == expected_evidence
    assert set(Path(item["path"]).name for item in manifest.get("provenance_inputs", [])) == expected_evidence
    for item in manifest.get("provenance_inputs", []):
        relative = Path(item["path"])
        assert not relative.is_absolute() and ".." not in relative.parts
        provenance_file = downloaded / relative
        assert provenance_file.is_file() and sha(provenance_file) == item["sha256"], item["path"]
    for name, digest in receipt["evidence_sha256"].items():
        path = evidence_dir / name
        assert path.is_file() and sha(path) == digest, name
    raw112 = json.loads(
        (evidence_dir / "raw112-after-raw39-canonical38.json").read_text()
    )
    conditional = json.loads(
        (evidence_dir / "raw47-conditional-after-raw112-canonical37.json").read_text()
    )
    predecessor = json.loads(
        (evidence_dir / "raw47-after-raw112-canonical37.json").read_text()
    )
    raw39_replay = json.loads(
        (evidence_dir / "raw39-replay-report.json").read_text()
    )
    replay = json.loads(
        (evidence_dir / "raw47-kernel-replay-report.json").read_text()
    )
    assert len(raw39_replay.get("chunks", [])) == receipt["raw39_replay_chunk_count"]
    assert len(replay.get("chunks", [])) == receipt["checkpoint_chunk_count"]
    assert raw112["raw39_transport_mode"] == raw39_replay["mode"]
    assert predecessor["raw47_transport"]["relocation"]["report"] == replay
    assert raw112["source_revision"] == run["head_sha"]
    assert raw112["raw112_parent_theorem"] == "BB6.Agent47Raw112.parent_cover"
    assert raw112["remaining_residual_count"] == 38
    assert conditional["source_revision"] == run["head_sha"]
    assert conditional["predecessor_source_revision"] == raw112["source_revision"]
    assert conditional["raw47_parent_table"] == "1RB---_1RC---_0RD---_1LD0RC_------_------"
    assert conditional["raw47_cover_hypothesis"] == "Cover (WeightedBound 6766859) p47"
    assert conditional["predecessor_remaining_residual_count"] == 38
    assert conditional["remaining_residual_count_conditional_on_raw47_cover"] == 37
    assert predecessor["source_revision"] == run["head_sha"]
    assert predecessor["previous_residual_count"] == 38
    assert predecessor["remaining_residual_count"] == 37
    assert predecessor["raw47_accepted_run_id"] == 46068688341
    assert predecessor["raw47_accepted_parent"]["table"] == (
        "1RB---_1RC---_0RD---_1LD0RC_------_------"
    )
    assert predecessor["exact_at_champion_score"] == (
        "BB6.Agent29Raw47AfterRaw112.exact_at_champion_score"
    )
    assert len(replay.get("chunks", [])) == receipt["checkpoint_chunk_count"]
    for evidence in (raw112, conditional, predecessor):
        for theorem, axioms in evidence.get("theorems", {}).items():
            assert set(axioms) <= ALLOWED, (theorem, axioms)

    modules = manifest["modules"]
    assert modules and len(modules) == manifest["module_count"]
    module_map = {entry["module"]: entry for entry in modules}
    assert len(module_map) == len(modules)
    canonical37_export.validate_overlay_evidence(evidence_dir, replay, module_map)
    assert "Raw47Canonical37AfterRaw112" in module_map
    assert any(
        root["module"] == "Raw47Canonical37AfterRaw112"
        for root in manifest["roots"]
    )
    raw39_pin = canonical37_export.raw39_la_source_pin(
        evidence_dir,
        downloaded / "sources" / "Raw39LAComplete.lean",
        downloaded / "Raw39LAComplete.olean",
    )
    assert receipt["raw39_la_source_pin"] == raw39_pin
    assert module_map["Raw39LAComplete"]["source_sha256"] == raw39_pin["source_sha256"]
    assert module_map["Raw39LAComplete"]["olean_sha256"] == raw39_pin["canonical_olean_sha256"]
    canonical40_pin = canonical37_export.validate_canonical40_source_pin(
        evidence_dir, raw112, module_map
    )
    assert receipt["canonical40_source_pin"] == canonical40_pin
    stage_index = json.loads((evidence_dir / "replay-stage-index.json").read_text())
    assert stage_index["schema_version"] == 1
    stage_entries = stage_index["stage_modules"]
    stage_map = {entry["module"]: entry for entry in stage_entries}
    assert len(stage_map) == len(stage_entries)
    assert receipt["kernel_replay_module_count"] == len(stage_entries)
    assert receipt["kernel_replay_modules"] == stage_entries
    assert len(raw39_replay.get("chunks", [])) == sum(
        1 for entry in stage_entries if entry["kind"] == "raw39"
    )
    assert len(replay.get("chunks", [])) == sum(
        1 for entry in stage_entries if entry["kind"] == "raw47"
    )
    for stage in stage_entries:
        module_entry = module_map[stage["module"]]
        assert module_entry["source_kind"] == "kernel-replay-generated"
        assert module_entry["source_sha256"] == stage["descriptor_sha256"]
        assert module_entry["olean_sha256"] == stage["stage_olean_sha256"]
        assert module_entry["project_imports"] == stage["project_imports"]
        source_rel = Path(module_entry["source_path"])
        assert not source_rel.is_absolute() and ".." not in source_rel.parts
        descriptor = downloaded / source_rel
        assert descriptor.is_file() and sha(descriptor) == stage["descriptor_sha256"]
        assert descriptor.read_text() == canonical37_export.make_replay_descriptor(stage)
        report_path = evidence_dir / stage["report_path"]
        imports_file = evidence_dir / stage["imports_path"]
        objects_file = evidence_dir / stage["objects_path"]
        assert report_path.is_file() and sha(report_path) == stage["report_sha256"]
        assert imports_file.is_file() and sha(imports_file) == stage["imports_sha256"]
        assert objects_file.is_file() and sha(objects_file) == stage["objects_sha256"]
        stage_report = json.loads(report_path.read_text())
        chunk = next(item for item in stage_report.get("chunks", []) if item["stage"] == stage["module"])
        assert chunk["olean_sha256"] == stage["stage_olean_sha256"]
        assert chunk.get("source_modules", []) == stage["source_modules"]
        assert set(stage["tool_sha256"]) == {"KernelStage.lean", "KernelStage.c", "kernelstage"}
        assert set(stage["tool_paths"]) == set(stage["tool_sha256"])
        kernel_stage_source = REPO / "im-results/agent32-raw59/kernel-slice/KernelStage.lean"
        assert sha(kernel_stage_source) == stage["tool_sha256"]["KernelStage.lean"]
        for filename, relative in stage["tool_paths"].items():
            tool_file = evidence_dir / relative
            assert tool_file.is_file() and sha(tool_file) == stage["tool_sha256"][filename]
    for entry in modules:
        module = entry["module"]
        object_rel = Path(entry["olean_path"])
        assert not object_rel.is_absolute() and ".." not in object_rel.parts
        obj = downloaded / object_rel
        assert obj.is_file() and sha(obj) == entry["olean_sha256"], module
        source_rel = Path(entry["source_path"])
        assert not source_rel.is_absolute() and ".." not in source_rel.parts
        if entry["source_kind"] in {"artifact", "kernel-replay-generated"}:
            source = downloaded / source_rel
        else:
            source = REPO / source_rel
        assert source.is_file() and sha(source) == entry["source_sha256"], module
        for dependency in entry["project_imports"]:
            assert dependency in module_map or any(
                dependency == prefix or dependency.startswith(prefix + ".")
                for prefix in ("Lean", "Init", "Std", "Batteries", "Mathlib", "Cryptids", "BusyBeaver")
            ), (module, dependency)

    root_entry = module_map["Raw47Canonical37AfterRaw112"]
    assert root_entry["olean_sha256"] == predecessor["root_olean_sha256"]
    assert root_entry["source_sha256"] == predecessor["source_sha256"]

    # Rebuild the source/import graph from the current tracked sources plus
    # packaged generated bridge/chunk sources, then compare every module's
    # source, import, object and transitive-identity hashes with the producer.
    recomputed_path = work / "canonical37-recomputed-manifest.json"
    root_source = REPO / "im-results/agent29-raw47-after-raw112/Raw47Canonical37AfterRaw112.lean"
    subprocess.run(
        [
            sys.executable,
            str(REPO / "im-results/agent25-raw43/overlay_manifest.py"),
            str(evidence_dir / "raw47-kernel-replay-report.json"),
            str(downloaded / "sources"),
            "--manifest-only",
            "--allow-missing-objects",
            "--artifact-dir",
            str(downloaded),
            "--source-root",
            str(downloaded / "sources"),
            "--manifest",
            str(recomputed_path),
            "--compare-manifest",
            str(manifest_path),
            "--workdir",
            str(work / "canonical37-manifest-check"),
            str(root_source),
        ],
        cwd=REPO,
        check=True,
    )
    recomputed = json.loads(recomputed_path.read_text(encoding="utf-8"))
    assert {
        item["module"] for item in recomputed["modules"]
    } == set(module_map), "Canonical37 closure is incomplete or contains unreferenced objects"

    return {
        "run_id": run_id,
        "head_sha": run["head_sha"],
        "artifact_id": artifact["id"],
        "artifact_name": artifact["name"],
        "artifact_digest": artifact.get("digest"),
        "manifest_sha256": sha(manifest_path),
        "module_count": len(modules),
        "theorem": receipt["theorem"],
        "previous_residual_count": 38,
        "remaining_residual_count": 37,
    }, predecessor, downloaded


def verify_parent(
    run_id: int, downloaded: Path, allow_in_progress: bool = False
) -> tuple[dict, dict, list[Path]]:
    run = a29.raw47.c.a68.api_json(
        f"repos/FlareZ123/bb6/actions/runs/{run_id}"
    )
    if allow_in_progress:
        assert os.environ.get("GITHUB_RUN_ID") == str(run_id)
        assert os.environ.get("GITHUB_SHA") == run["head_sha"]
        assert run["status"] == "in_progress", run["status"]
    else:
        assert run["conclusion"] == "success", run["conclusion"]

    artifacts = a29.raw47.c.a68.api_json(
        f"repos/FlareZ123/bb6/actions/runs/{run_id}/artifacts"
    )["artifacts"]
    matches = [
        item for item in artifacts
        if item["name"] == "raw42-parent-compose" and not item["expired"]
    ]
    assert len(matches) == 1, matches
    item = matches[0]

    manifests = sorted(downloaded.rglob("manifest.json"))
    assert len(manifests) == 1, manifests
    manifest_path = manifests[0]
    artifact_dir = manifest_path.parent
    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    assert manifest["schema_version"] == 1
    assert manifest["proof_source_revision"] == run["head_sha"], (
        manifest["proof_source_revision"], run["head_sha"]
    )
    assert str(manifest["workflow"]["run_id"]) == str(run_id)
    assert manifest["claim"] == {
        "theorem": PARENT_THEOREM,
        "parent_table": PARENT_TABLE,
        "weighted_bound": PARENT_BOUND,
    }
    assert manifest["artifact_name"] == "raw42-parent-certified"
    assert any(
        root["module"] == "Raw42AcceptedParent"
        for root in manifest["roots"]
    )
    assert "Lean (version 4.36.0-rc2" in manifest["lean_version"]

    objects: list[Path] = []
    modules = manifest["modules"]
    assert modules and manifest["module_count"] == len(modules)
    for entry in modules:
        rel = Path(entry["olean_path"])
        assert not rel.is_absolute() and ".." not in rel.parts
        obj = artifact_dir / rel
        assert obj.is_file(), obj
        assert sha(obj) == entry["olean_sha256"], entry["module"]
        source = artifact_dir / (entry["module"].replace(".", "/") + ".lean")
        assert source.is_file(), source
        assert sha(source) == entry["source_sha256"], entry["module"]
        objects.append(obj)

    receipt = {
        "run_id": run_id,
        "head_sha": run["head_sha"],
        "artifact_id": item["id"],
        "artifact_name": item["name"],
        "artifact_digest": item.get("digest"),
        "manifest_sha256": sha(manifest_path),
        "module_count": len(modules),
        "theorem": PARENT_THEOREM,
        "parent_table": PARENT_TABLE,
        "weighted_bound": PARENT_BOUND,
    }
    return receipt, manifest, objects


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--work", type=Path, required=True)
    ap.add_argument("--raw42-run-id", type=int, required=True)
    ap.add_argument("--raw42-artifact-dir", type=Path, required=True)
    ap.add_argument("--raw47-run-id", type=int, default=46068688341)
    ap.add_argument("--raw47-checkpoint-run-id", type=int)
    ap.add_argument("--raw47-resume-from", type=Path)
    ap.add_argument("--canonical37-run-id", type=int)
    ap.add_argument("--canonical37-artifact-dir", type=Path)
    ap.add_argument("--canonical37-object-base", action="store_true",
                    help="explicitly verify the accepted-checkpoint native object closure")
    ap.add_argument("--raw112-run-id", type=int, default=46146501930)
    ap.add_argument("--onele-run", type=int, default=46114235329)
    ap.add_argument("--chunk-size", type=int, default=64)
    ap.add_argument("--raw42-resume-from", type=Path)
    ap.add_argument("--raw42-resume-run-id", type=int)
    ap.add_argument("--raw42-resume-manifest-sha256")
    ap.add_argument("--allow-in-progress-parent", action="store_true")
    args = ap.parse_args()
    resume_args = (args.raw42_resume_from, args.raw42_resume_run_id,
                   args.raw42_resume_manifest_sha256)
    if any(resume_args) and (not all(resume_args) or not args.canonical37_object_base):
        ap.error("Raw42 resume requires all three resume arguments and explicit object-base mode")

    work = args.work.resolve()
    work.mkdir(parents=True, exist_ok=False)
    evidence = work / "evidence"
    evidence.mkdir()

    if bool(args.canonical37_run_id) != bool(args.canonical37_artifact_dir):
        raise ValueError("--canonical37-run-id and --canonical37-artifact-dir must be supplied together")
    direct_predecessor = args.canonical37_run_id is not None
    if direct_predecessor:
        assert args.raw47_checkpoint_run_id is None and args.raw47_resume_from is None, (
            "direct Canonical37 mode must not also receive a Raw47 checkpoint"
        )
    else:
        assert args.raw47_checkpoint_run_id is not None and args.raw47_resume_from is not None, (
            "legacy mode requires a completed Raw47 checkpoint"
        )

    parent_receipt, parent_manifest, producer_objects = verify_parent(
        args.raw42_run_id,
        args.raw42_artifact_dir.resolve(),
        allow_in_progress=args.allow_in_progress_parent,
    )
    (evidence / "raw42-parent.json").write_text(
        json.dumps(parent_receipt, indent=2, sort_keys=True) + "\n",
        encoding="utf-8",
    )

    checkpoint_receipt = None
    canonical37_receipt = None
    if args.canonical37_object_base and not direct_predecessor:
        ap.error("--canonical37-object-base requires an explicit Canonical37 producer")
    if direct_predecessor:
        if args.canonical37_object_base:
            sys.path.insert(0, str(REPO / "tools"))
            from canonical37_object_closure import verify_canonical37_object
            verifier = verify_canonical37_object
        else:
            verifier = verify_canonical37
        canonical37_receipt, predecessor, linked = verifier(
            args.canonical37_run_id,
            args.canonical37_artifact_dir.resolve(),
            work,
        )
    else:
        checkpoint_receipt = verify_checkpoint(
            args.raw47_checkpoint_run_id, args.raw47_resume_from.resolve()
        )
        canonical37 = work / "canonical37"
        subprocess.run(
            [
                "python", str(A10 / "consume.py"),
                "--work", str(canonical37),
                "--raw112-run-id", str(args.raw112_run_id),
                "--onele-run", str(args.onele_run),
            ],
            cwd=REPO,
            check=True,
        )
        subprocess.run(
            ["python", str(A29 / "check.py"), "--work", str(canonical37)],
            cwd=REPO,
            check=True,
        )
        subprocess.run(
            [
                "python", str(A29 / "full.py"),
                "--work", str(canonical37),
                "--raw47-run-id", str(args.raw47_run_id),
                "--resume-from", str(args.raw47_resume_from.resolve()),
            ],
            cwd=REPO,
            check=True,
        )
        predecessor = json.loads(
            (canonical37 / "evidence" / "raw47-after-raw112-canonical37.json")
            .read_text(encoding="utf-8")
        )
        assert predecessor["remaining_residual_count"] == 37
        assert predecessor["exact_at_champion_score"] == (
            "BB6.Agent29Raw47AfterRaw112.exact_at_champion_score"
        )
        for theorem, axioms in predecessor["theorems"].items():
            assert set(axioms) <= ALLOWED, (theorem, axioms)
        raw47_roots = list(canonical37.rglob("Raw47Canonical37AfterRaw112.olean"))
        assert len(raw47_roots) == 1, [str(path) for path in raw47_roots]
        linked = raw47_roots[0].parent

    resume_receipt = None
    if args.canonical37_object_base:
        transport_inputs = raw42_checkpoint.inputs(REPO, canonical37_receipt, parent_receipt, args.chunk_size)
        raw42_checkpoint.write(evidence / "raw42-transport-inputs.json", transport_inputs)
        if args.raw42_resume_from is not None:
            resume_receipt = raw42_checkpoint.authenticate(
                args.raw42_resume_from, args.raw42_resume_run_id,
                args.raw42_resume_manifest_sha256, transport_inputs, a29.raw47.c.a68.api_json)
            raw42_checkpoint.write(evidence / "raw42-resume-receipt.json", resume_receipt)
    inventory_roots = [linked, args.raw42_artifact_dir, work]
    if args.raw42_resume_from is not None:
        inventory_roots.append(args.raw42_resume_from)
        if linked.stat().st_dev != args.raw42_resume_from.stat().st_dev:
            raise OSError("Raw42 saved replay and predecessor must share a filesystem")
    # Object aliases are immutable. These source checks must create fresh names.
    for module in ("Raw42AfterCanonical37Conditional", "Raw42KernelBridge",
                   "Raw42Canonical36AfterRaw47"):
        assert not (linked / (module + ".olean")).exists(), module
    if linked.stat().st_dev != work.stat().st_dev:
        raise OSError("Raw42 replay and predecessor must share a filesystem")
    if linked.stat().st_dev != producer_objects[0].stat().st_dev:
        raise OSError("Raw42 producer and predecessor must share a filesystem")
    require_space(work, "Raw42 before conditional source check")
    allocated_inventory(*inventory_roots)
    cond_root, cond_profiles = a29.raw39.source_check(
        HERE / "Raw42AfterCanonical37Conditional.lean",
        linked,
        evidence,
        COND_TARGETS,
    )
    assert all(set(ax) <= ALLOWED for ax in cond_profiles.values())

    require_space(work, "Raw42 before native kernel plan")
    tool = a29.raw39.compile_stage_kernel(work, linked)
    report, staged_objects, names = relocate_chunked(
        producer_files=producer_objects,
        base=linked,
        work=work / "raw42-kernel-replay",
        root_module="Raw42AcceptedParent",
        root_names=[PARENT_THEOREM, PARENT_LITERAL],
        prefix="A10Raw42Slice",
        tool=tool,
        comparator_batch=A11 / "CompareKernelImportsBatch.lean",
        allow_compatible=True,
        chunk_size=args.chunk_size,
        object_installer=hardlink_object,
        space_gate=require_space,
        resume_from=args.raw42_resume_from,
    )
    assert report["complete"]
    if resume_receipt is not None:
        restored = raw42_checkpoint.restore_stage_metadata(
            args.raw42_resume_from, work / "raw42-kernel-replay",
            args.raw42_resume_manifest_sha256)
        assert restored == resume_receipt["chunk_count"]
        print(f"Restored metadata for {restored} authenticated resumed chunks", flush=True)
    require_space(linked, "Raw42 before immutable object merge")
    merged = merge_objects(staged_objects, linked)
    print(f"Raw42 immutable merge: {merged} object paths", flush=True)
    allocated_inventory(*inventory_roots)
    require_space(linked, "Raw42 before bridge and final source checks")

    parent_name = report["root_names"][PARENT_LITERAL]
    cover_name = report["root_names"][PARENT_THEOREM]

    bridge_source = work / "Raw42KernelBridge.lean"
    bridge_source.write_text(
        f"""import {report['staged_root']}
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent10Raw42KernelBridge
open BB6Coverage BB6.Agent13BlankDelay
abbrev parent : PartialMachine := {parent_name}
theorem cover : Cover (WeightedBound 6766859) parent := by
  have hSmall : Cover (WeightedBound {PARENT_BOUND}) parent := {cover_name}
  refine Cover.leaf parent ?_
  intro m hm k d hk hd
  exact Nat.le_trans (hSmall.sound m hm k d hk hd) (by decide)
#print axioms cover
end BB6.Agent10Raw42KernelBridge
""",
        encoding="utf-8",
    )
    assert not (linked / "Raw42KernelBridge.olean").exists()
    bridge_root, bridge_profiles = a29.raw39.source_check(
        bridge_source,
        linked,
        evidence,
        ["BB6.Agent10Raw42KernelBridge.cover"],
    )
    assert all(set(ax) <= ALLOWED for ax in bridge_profiles.values())

    final_source = work / "Raw42Canonical36AfterRaw47.lean"
    text = (HERE / "Raw42Canonical36AfterRaw47.lean").read_text(
        encoding="utf-8"
    )
    assert "import Raw42AcceptedParent" in text
    assert PARENT_LITERAL in text
    # The final source invokes the already lifted global Cover, whereas the
    # producer transport roots at cover_100006. The bridge performs that lift.
    assert FINAL_PARENT_THEOREM in text
    text = text.replace(
        "import Raw42AcceptedParent", "import Raw42KernelBridge"
    )
    text = text.replace(
        PARENT_LITERAL, "BB6.Agent10Raw42KernelBridge.parent"
    )
    text = text.replace(
        FINAL_PARENT_THEOREM, "BB6.Agent10Raw42KernelBridge.cover"
    )
    assert PARENT_LITERAL not in text and FINAL_PARENT_THEOREM not in text
    final_source.write_text(text, encoding="utf-8")
    assert not (linked / "Raw42Canonical36AfterRaw47.olean").exists()
    final_root, final_profiles = a29.raw39.source_check(
        final_source,
        linked,
        evidence,
        FINAL_TARGETS,
    )
    assert all(set(ax) <= ALLOWED for ax in final_profiles.values())

    receipt = {
        "status": (
            "source-accepted Raw42 successor of authenticated "
            "Raw39 -> Raw112 -> Raw47 Canonical37"
        ),
        "source_revision": subprocess.check_output(
            ["git", "rev-parse", "HEAD"], cwd=REPO, text=True
        ).strip(),
        "previous_residual_count": 37,
        "remaining_residual_count": 36,
        "predecessor": predecessor,
        "raw47_checkpoint": checkpoint_receipt,
        "canonical37_predecessor": canonical37_receipt,
        "raw42_parent": parent_receipt,
        "raw42_replay_checkpoint": resume_receipt,
        "raw42_parent_manifest_revision": parent_manifest[
            "proof_source_revision"
        ],
        "transport": {
            "mode": report["mode"],
            "staged_root": report["staged_root"],
            "affected_modules": report.get("affected_modules", []),
            "chunks": len(report.get("chunks", [])),
        },
        "conditional_root_sha256": sha(cond_root),
        "bridge_root_sha256": sha(bridge_root),
        "root": final_root.name,
        "root_sha256": sha(final_root),
        "axioms": {
            **cond_profiles,
            **bridge_profiles,
            **final_profiles,
        },
        "exact_at_champion_score": (
            FINAL_NS + ".exact_at_champion_score"
        ),
    }
    (evidence / "canonical36-raw42-after-raw47.json").write_text(
        json.dumps(receipt, indent=2, sort_keys=True) + "\n",
        encoding="utf-8",
    )
    print(
        "PASS: source-accepted Raw42 on authenticated Canonical37; "
        "36 Covers remain",
        flush=True,
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
