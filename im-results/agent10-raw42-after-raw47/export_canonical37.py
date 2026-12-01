#!/usr/bin/env python3
"""Package an accepted Canonical37 Lean environment as a verified import closure."""

from __future__ import annotations

import argparse
import hashlib
import json
import shutil
import subprocess
import sys
from pathlib import Path

REPO = Path(__file__).resolve().parents[2]
ROOT_MODULE = "Raw47Canonical37AfterRaw112"
ROOT_SOURCE = "im-results/agent29-raw47-after-raw112/Raw47Canonical37AfterRaw112.lean"
ROOT_THEOREM = "BB6.Agent29Raw47AfterRaw112.exact_at_champion_score"
RAW47_TABLE = "1RB---_1RC---_0RD---_1LD0RC_------_------"
RAW47_RUN_ID = 46068688341
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
REQUIRED_THEOREMS = {
    ROOT_THEOREM,
    "BB6.Agent29Raw47AfterRaw112.literal_eq_accepted_parent",
    "BB6.Agent29Raw47AfterRaw112.p47_source_cover",
    "BB6.Agent29Raw47AfterRaw112.sound_integrated",
    "BB6.Agent29Raw47AfterRaw112.count37",
}
STANDARD_PREFIXES = ("Lean", "Init", "Std", "Batteries", "Mathlib", "Cryptids", "BusyBeaver")
EVIDENCE_FILES = (
    "raw112-after-raw39-canonical38.json",
    "raw47-conditional-after-raw112-canonical37.json",
    "raw47-after-raw112-canonical37.json",
    "raw39-replay-report.json",
    "raw47-kernel-replay-report.json",
    "replay-stage-index.json",
    "raw39-parent-accepted.json",
    "raw39-la-source-manifest.json",
    "raw39-object-merge.json",
    "canonical40-raw57-delta.json",
)


def sha(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            digest.update(block)
    return digest.hexdigest()


def safe_relative(value: str, label: str) -> Path:
    path = Path(value)
    if path.is_absolute() or ".." in path.parts:
        raise ValueError(f"unsafe {label}: {value!r}")
    return path


def is_standard(module: str) -> bool:
    return any(module == prefix or module.startswith(prefix + ".")
               for prefix in STANDARD_PREFIXES)




def sha_text(value: str) -> str:
    return hashlib.sha256(value.encode()).hexdigest()


def read_names(path: Path) -> list[str]:
    values = []
    for line in path.read_text().splitlines():
        name = line.strip()
        if not name or name.startswith("#"):
            continue
        if name.startswith("import "):
            name = name[len("import "):].strip()
        if name:
            values.append(name)
    return sorted(set(values))


def make_replay_descriptor(entry: dict) -> str:
    """Import descriptor for a native KernelStage module, not its source program."""
    lines = [
        "-- SYNTHETIC KERNEL-REPLAY MODULE DESCRIPTOR.",
        "-- This records provenance/imports for a native KernelStage .olean; it is not its source program.",
        f"-- replay_kind: {entry['kind']}",
        f"-- stage: {entry['module']}",
        f"-- stage_olean_sha256: {entry['stage_olean_sha256']}",
        f"-- replay_report_sha256: {entry['report_sha256']}",
        f"-- imports_file_sha256: {entry['imports_sha256']}",
        f"-- objects_file_sha256: {entry['objects_sha256']}",
        f"-- source_modules_sha256: {entry['source_modules_sha256']}",
        "-- kernel_stage_tool_sha256: " + json.dumps(entry["tool_sha256"], sort_keys=True, separators=(",", ":")),
    ]
    lines.extend(f"import {name}" for name in entry["imports"])
    return "\n".join(lines) + "\n"


def run_raw39la_generator(work: Path, output: Path, source_revision: str) -> None:
    generator_rel = Path("im-results/agent11-raw39/prepare_raw39la_frontier.py")
    generator_work = work / "raw39-la-source-build"
    if not (REPO / ".git").exists():
        subprocess.run(
            [sys.executable, str(REPO / generator_rel),
             "--work", str(generator_work), "--out", str(output)],
            cwd=REPO, check=True,
        )
        return

    # Use the exact source/data revision that produced the accepted 0LA
    # manifest, not whatever happens to be current on main at export time.
    worktree = work / "raw39-producer-source"
    subprocess.run(
        ["git", "worktree", "remove", "--force", str(worktree)],
        cwd=REPO, check=False, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
    )
    shutil.rmtree(worktree, ignore_errors=True)
    subprocess.run(["git", "worktree", "prune"], cwd=REPO, check=True)
    subprocess.run(["git", "fetch", "--depth=1", "origin", source_revision],
                   cwd=REPO, check=True)
    subprocess.run(["git", "worktree", "add", "--detach", str(worktree), source_revision],
                   cwd=REPO, check=True)
    try:
        subprocess.run(
            [sys.executable, str(worktree / generator_rel),
             "--work", str(generator_work), "--out", str(output)],
            cwd=worktree, check=True,
        )
    finally:
        subprocess.run(
            ["git", "worktree", "remove", "--force", str(worktree)],
            cwd=REPO, check=False, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
        )


def raw39_la_source_pin(evidence: Path, source: Path, object_path: Path) -> dict:
    parent = json.loads((evidence / "raw39-parent-accepted.json").read_text(encoding="utf-8"))
    manifest = json.loads((evidence / "raw39-la-source-manifest.json").read_text(encoding="utf-8"))
    merge = json.loads((evidence / "raw39-object-merge.json").read_text(encoding="utf-8"))
    producer = parent["producers"]["0LA"]
    assert manifest["artifact_name"] == "raw39-0LA-semantic-proof"
    assert str(manifest["workflow"]["run_id"]) == str(producer["run_id"])
    assert manifest["proof_source_revision"] == producer["source_revision"]
    entries = [item for item in manifest.get("modules", [])
               if item.get("module") == "Raw39LAComplete"]
    assert len(entries) == 1
    entry = entries[0]
    assert source.is_file() and sha(source) == entry["source_sha256"]
    assert object_path.is_file()
    canonical_sha = sha(object_path)
    if canonical_sha == entry["olean_sha256"]:
        merge_mode = "identical-object"
        audit = None
    else:
        matches = [
            item for item in merge.get("kernel_equivalent_duplicates", [])
            if item.get("module") == "Raw39LAComplete.olean"
            and item.get("raw39_sha256") == entry["olean_sha256"]
            and item.get("canonical_sha256") == canonical_sha
        ]
        assert len(matches) == 1, (
            "Raw39LAComplete canonical object differs without the exact "
            "Lean kernel-equivalence audit"
        )
        merge_mode = "kernel-equivalent-object"
        audit = matches[0]
    assert not merge.get("conflicts"), "Raw39 parent merge retained object conflicts"
    return {
        "producer_run_id": str(producer["run_id"]),
        "producer_artifact_id": int(producer["artifact_id"]),
        "producer_artifact_sha256": producer["artifact_sha256"],
        "producer_source_revision": producer["source_revision"],
        "source_sha256": entry["source_sha256"],
        "producer_olean_sha256": entry["olean_sha256"],
        "canonical_olean_sha256": canonical_sha,
        "object_merge_mode": merge_mode,
        "kernel_equivalence_audit": audit,
    }


def validate_canonical40_source_pin(evidence: Path, raw112: dict, module_map: dict) -> dict:
    predecessor = raw112["accepted_predecessor"]
    pin = predecessor["canonical40_source_pin"]
    canonical40_parent = predecessor["canonical40"]
    delta_path = evidence / "canonical40-raw57-delta.json"
    delta = json.loads(delta_path.read_text(encoding="utf-8"))
    assert sha(delta_path) == pin["canonical40_delta_report_sha256"]
    assert pin["canonical40_delta_run_id"] == canonical40_parent["run_id"]
    assert pin["canonical40_delta_artifact_id"] == canonical40_parent["artifact_id"]
    assert pin["canonical40_delta_artifact_sha256"] == canonical40_parent["artifact_sha256"]
    assert delta["source_revision"] == pin["canonical40_delta_source_revision"]
    assert delta["parent"] == pin["raw57_parent"]
    assert delta["root_sha256"] == pin["accepted_olean_sha256"]
    assert pin["recompiled_olean_sha256"] == pin["accepted_olean_sha256"]
    assert delta["delta_objects"]["Raw57ParentCover.olean"] == pin["raw57_parent_object_sha256"]
    raw57_source = REPO / pin["raw57_parent_source_path"]
    assert raw57_source.is_file() and sha(raw57_source) == pin["raw57_parent_source_sha256"]
    assert module_map["Raw57ParentCover"]["source_sha256"] == pin["raw57_parent_source_sha256"]
    assert module_map["Raw57ParentCover"]["olean_sha256"] == pin["raw57_parent_object_sha256"]
    assert module_map["Canonical40Extra57"]["source_sha256"] == pin["source_sha256"]
    assert module_map["Canonical40Extra57"]["olean_sha256"] == pin["accepted_olean_sha256"]
    return pin


def copy_replay_tree(source: Path, destination: Path) -> None:
    destination.mkdir(parents=True, exist_ok=True)
    if source.is_dir():
        shutil.copytree(
            source,
            destination,
            ignore=shutil.ignore_patterns("objects", "*.olean", "selected-sources"),
            dirs_exist_ok=True,
        )


def reconstruct_canonical41_extra(output: Path) -> Path:
    """Recreate the accepted Canonical41 graft and its exact ready predecessor source."""
    template_path = REPO / "im-results/agent2-ready-union/Canonical46SevenReadyAfterSharp.lean"
    template = template_path.read_text(encoding="utf-8")
    assert "namespace BB6.Agent2Canonical46SevenReady" in template
    assert "noncomputable def roster46" in template and "theorem count46 : roster46.length = 46" in template
    normalized_template = " ".join(template.split())
    assert "readyParents : List PartialMachine := [p106, p79, p83, p85, p69, p73, p78]" in normalized_template
    sys.path.insert(0, str(template_path.parent))
    import resume_ready_union
    import extra_ready_union
    ready_raws = ["106", "79", "83", "85", "69", "73", "78"]
    ready_source, ready_namespace, _ = resume_ready_union.subset_source(ready_raws, output)
    # The accepted ready producer and its restore_ready receipt use
    # "Ready" + "R".join(raws), with no leading R before the first raw ID.
    ready_root = ready_source.stem + ".olean"
    assert ready_source.name == "Canonical46Ready106R79R83R85R69R73R78.lean"
    assert ready_namespace == "BB6.Agent2Canonical46Ready106R79R83R85R69R73R78"
    prior = {
        "remaining_residual_count": 46,
        "root": ready_root,
        "accepted": ready_raws,
    }
    source, namespace, _ = extra_ready_union.generate(
        ["63", "61", "67", "59", "122"],
        prior,
        ready_namespace,
        output,
    )
    assert source.name == "Canonical41Extra63R61R67R59R122.lean"
    assert namespace == "BB6.Agent31Canonical41Extra63R61R67R59R122"
    return source


def prepare(args: argparse.Namespace) -> int:
    work = args.work.resolve()
    output = args.output.resolve()
    output.mkdir(parents=True, exist_ok=True)
    evidence = work / "evidence"
    evidence.mkdir(parents=True, exist_ok=True)

    # Raw39LAComplete is a generated (untracked) source module. Recreate it
    # from the committed generator/data, but only accept it if its exact source
    # and compiled object hashes match the authenticated 0LA producer manifest.
    raw39_parent_path = evidence / "raw39-parent-accepted.json"
    raw39_manifest_path = evidence / "raw39-la-source-manifest.json"
    assert raw39_parent_path.is_file(), raw39_parent_path
    assert raw39_manifest_path.is_file(), raw39_manifest_path
    raw39_parent = json.loads(raw39_parent_path.read_text(encoding="utf-8"))
    raw39_manifest = json.loads(raw39_manifest_path.read_text(encoding="utf-8"))
    raw39_producer = raw39_parent["producers"]["0LA"]
    assert raw39_manifest["artifact_name"] == "raw39-0LA-semantic-proof"
    assert str(raw39_manifest["workflow"]["run_id"]) == str(raw39_producer["run_id"])
    assert raw39_manifest["proof_source_revision"] == raw39_producer["source_revision"]
    raw39_entries = [
        item for item in raw39_manifest.get("modules", [])
        if item.get("module") == "Raw39LAComplete"
    ]
    assert len(raw39_entries) == 1
    raw39_entry = raw39_entries[0]
    run_raw39la_generator(work, output, str(raw39_producer["source_revision"]))
    raw39_source = output / "Raw39LAComplete.lean"
    raw39_objects = list(work.rglob("Raw39LAComplete.olean"))
    assert raw39_objects, "missing Raw39LAComplete object in reconstructed Canonical37 environment"
    raw39_pins = [
        raw39_la_source_pin(evidence, raw39_source, object_path)
        for object_path in raw39_objects
    ]
    assert len({item["canonical_olean_sha256"] for item in raw39_pins}) == 1

    # Real generated bridges plus any actual Lean sources retained by the
    # Raw39/Raw47 transport steps.
    candidates = set(work.glob("*.lean"))
    # Accepted Canonical40/Raw57 artifacts are nested below canonical/ (for
    # example canonical/canonical40-raw57/...). Their generated Raw57Data
    # sources are required to close Raw57ParentCover's import graph.
    candidates.update((work / "canonical").rglob("*.lean"))
    for relative in ("raw39-generated-sources", "raw39-replay-metadata", "raw47-kernel-replay"):
        folder = work / relative
        if folder.is_dir():
            candidates.update(folder.rglob("*.lean"))
    # The five Raw39 semantic children and the deterministic three-/four-hole
    # TNF prerequisites are regenerated into the repository by committed
    # producers. Raw112Data remains sourced from the authenticated nested
    # archive; FourHoleData must be regenerated even when optional Raw55 mode
    # is disabled, because it is a dependency of the accepted Canonical37 graph.
    required_raw39_sources = (
        REPO / "im-results/agent11-raw39/Raw39LBComplete.lean",
        REPO / "im-results/agent11-raw39/Raw391LAComplete.lean",
        REPO / "im-results/agent11-raw39/Raw391REComplete.lean",
        REPO / "im-results/agent11-raw39/Raw390LEComplete.lean",
        REPO / "im-results/agent11-raw39/Raw391LEComplete.lean",
    )
    for source in required_raw39_sources:
        assert source.is_file(), f"missing regenerated Raw39 producer source: {source}"
        candidates.add(source)
    tnf_source_root = REPO / "im-results/agent31-three-hole-tnf"
    tnf_sources = set(tnf_source_root.glob("*.lean"))
    assert any(source.name == "FourHoleData.lean" for source in tnf_sources), (
        "missing regenerated deterministic FourHoleData.lean"
    )
    candidates.update(tnf_sources)
    for module in ("Raw112Data", "FourHoleData"):
        matches = [source for source in candidates if source.name == module + ".lean"]
        assert matches, f"missing archived producer source: {module}.lean"
        assert len({sha(source) for source in matches}) == 1, (
            f"conflicting archived producer sources: {module}.lean"
        )
    raw47_report = json.loads((evidence / "raw47-kernel-replay-report.json").read_text())
    selected = raw47_report.get("selected_producer_modules", {})
    selected_dir = work / "raw47-kernel-replay" / "selected-sources"
    for name, entry in selected.items():
        source = selected_dir / (name + ".lean")
        assert sha(source) == entry["source_sha256"], name
        candidates = {p for p in candidates if p.name != source.name}
        candidates.add(source)
    for source in sorted(candidates):
        destination = output / source.name
        if destination.exists():
            assert sha(destination) == sha(source), f"generated source collision: {source.name}"
        else:
            destination.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(source, destination)

    canonical41_extra = reconstruct_canonical41_extra(output)
    print(json.dumps({"canonical41_extra_source": str(canonical41_extra),
                      "canonical41_extra_sha256": sha(canonical41_extra)}, sort_keys=True))
    raw57_modules = (
        "Raw57LA1Data", "Raw57LB0Data", "Raw57LB1Data", "Raw57LC0Data",
        "Raw57LC1Data", "Raw57LD0Data", "Raw57LE1Data", "Raw57LF0Data",
        "Raw57LF1Data", "Raw57RAData", "Raw57RA1Data", "Raw57RB0Data",
        "Raw57RB1Data", "Raw57RC0Data", "Raw57RC1Data", "Raw57RE0Data",
        "Raw57RE1Data", "Raw57RF0Data", "Raw57RF1Data",
    )
    missing_sources = [name for name in ("Raw112Data", "Canonical46Ready106R79R83R85R69R73R78", *raw57_modules)
                       if not (output / f"{name}.lean").is_file()]
    assert not missing_sources, f"authenticated source archives incomplete: {missing_sources}"

    # Bind the explicit generated bridge override to the actual source-check
    # receipt, not to source-root precedence or a tracked proposal.
    raw112 = json.loads((evidence / EVIDENCE_FILES[0]).read_text(encoding="utf-8"))
    bridge = output / "Raw39Canonical40Bridge.lean"
    assert bridge.is_file() and sha(bridge) == raw112["raw39_bridge_source_sha256"]

    stage_entries = []
    replay_specs = (
        ("raw39", "raw39-replay-metadata", "kernel-tool", "raw39-replay-report.json"),
        ("raw47", "raw47-kernel-replay", "raw47-stage-tool", "raw47-kernel-replay-report.json"),
    )
    for kind, metadata_relative, tool_relative, report_name in replay_specs:
        report_path = evidence / report_name
        assert report_path.is_file(), f"missing replay report {report_path}"
        report = json.loads(report_path.read_text(encoding="utf-8"))
        metadata_source = work / metadata_relative
        metadata_destination = evidence / "replay-metadata" / kind
        copy_replay_tree(metadata_source, metadata_destination)
        shutil.copy2(report_path, metadata_destination / "report.json")

        tool_source = work / tool_relative
        tool_destination = evidence / "replay-tools" / kind
        tool_destination.mkdir(parents=True, exist_ok=True)
        tool_hashes = {}
        for filename in ("KernelStage.lean", "KernelStage.c", "kernelstage"):
            source = tool_source / filename
            if source.is_file():
                shutil.copy2(source, tool_destination / filename)
                tool_hashes[filename] = sha(source)
            elif report.get("chunks"):
                raise AssertionError(f"missing KernelStage tool file: {source}")

        for chunk in report.get("chunks", []):
            stage = chunk["stage"]
            imports_file = metadata_destination / f"{stage}.imports.txt"
            objects_file = metadata_destination / f"{stage}.objects.txt"
            assert imports_file.is_file(), imports_file
            assert objects_file.is_file(), objects_file
            imports = read_names(imports_file)
            source_modules = chunk.get("source_modules", [])
            source_modules_sha256 = sha_text(
                json.dumps(source_modules, sort_keys=True, separators=(",", ":"))
            )
            entry = {
                "module": stage,
                "kind": kind,
                "imports": imports,
                "project_imports": [name for name in imports if not is_standard(name)],
                "source_modules": source_modules,
                "source_modules_sha256": source_modules_sha256,
                "stage_olean_sha256": chunk["olean_sha256"],
                "report_path": f"replay-metadata/{kind}/report.json",
                "report_sha256": sha(report_path),
                "imports_path": f"replay-metadata/{kind}/{stage}.imports.txt",
                "imports_sha256": sha(imports_file),
                "objects_path": f"replay-metadata/{kind}/{stage}.objects.txt",
                "objects_sha256": sha(objects_file),
                "tool_paths": {
                    filename: f"replay-tools/{kind}/{filename}"
                    for filename in tool_hashes
                },
                "tool_sha256": tool_hashes,
            }
            descriptor = make_replay_descriptor(entry)
            destination = output / f"{stage}.lean"
            destination.write_text(descriptor, encoding="utf-8")
            entry["descriptor_sha256"] = sha(destination)
            stage_entries.append(entry)

    index = {"schema_version": 1, "stage_modules": stage_entries}
    (evidence / "replay-stage-index.json").write_text(
        json.dumps(index, indent=2, sort_keys=True) + "\n",
        encoding="utf-8",
    )
    print(json.dumps({
        "source_root": str(output),
        "source_count": len(list(output.rglob("*.lean"))),
        "kernel_replay_module_count": len(stage_entries),
        "raw39_replay_chunks": sum(1 for item in stage_entries if item["kind"] == "raw39"),
        "raw47_replay_chunks": sum(1 for item in stage_entries if item["kind"] == "raw47"),
    }, sort_keys=True))
    return 0


def validate_overlay_evidence(evidence: Path, report: dict, module_map: dict) -> None:
    """Bind the checked conservative extension to exact exported modules."""
    if report.get("mode") != "authenticated-sweepdata-conservative-extension":
        return
    assert report["complete"] is True and report["chunks"] == []
    metadata = evidence / "replay-metadata" / "raw47"
    ext_path = metadata / "extension-receipt.json"
    assert sha(ext_path) == report["extension_receipt_sha256"]
    ext = json.loads(ext_path.read_text())
    assert ext == report["extension"]
    assert ext["old_sha256"] == "44d38be4c8eb842f03159932301c6c7b0c990d936a5673ba8c5874a31244e655"
    assert ext["new_sha256"] == "31d80edeb0bb7cec3eae0324349dc25da29adfaa9e32f8576223912dd45976e9"
    assert ext["old_kernel_declarations_preserved"] == 174
    assert ext["new_kernel_declarations"] == 52
    assert ext["other_objects_checked"] == ext["project_objects_checked"] + ext["stdlib_objects_checked"]
    assert ext["stdlib_objects_checked"] > 0
    assert sha(metadata / "other-objects.txt") == ext["other_object_list_sha256"]
    assert sha(metadata / "other-object-sha256.tsv") == ext["other_object_inventory_sha256"]
    manifest_path = metadata / "raw47-source-manifest.json"
    assert sha(manifest_path) == report["producer_manifest_sha256"]
    producer = json.loads(manifest_path.read_text())
    assert str(producer["workflow"]["run_id"]) == "46068688341"
    assert producer["proof_source_revision"] == "5bd193066b82be12e3fa5e1e74477a3ff3ca5193"
    assert producer["claim"] == {"theorem": "BB6.Agent50Raw47Complete.cover",
        "parent_table": RAW47_TABLE, "weighted_bound": 143977}
    entries = {m["module"]: m for m in producer["modules"]}
    assert len(entries) == producer["module_count"]
    selected = report["selected_producer_modules"]
    assert {"SweepData", "Raw47Complete"} <= set(selected) <= set(module_map)
    assert selected["SweepData"]["olean_sha256"] == ext["new_sha256"]
    assert selected["SweepData"]["source_sha256"] == ext["new_source_sha256"]
    for name, pin in selected.items():
        for key in ("source_sha256", "olean_sha256"):
            assert pin[key] == entries[name][key] == module_map[name][key], (name, key)


def package(args: argparse.Namespace) -> int:
    canonical = args.canonical_dir.resolve()
    manifest_path = args.manifest.resolve()
    evidence_dir = args.evidence_dir.resolve()
    checkpoint_report = args.checkpoint_report.resolve()
    output = args.output_dir.resolve()
    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    raw112 = json.loads((evidence_dir / EVIDENCE_FILES[0]).read_text(encoding="utf-8"))
    raw47_conditional = json.loads((evidence_dir / EVIDENCE_FILES[1]).read_text(encoding="utf-8"))
    raw47 = json.loads((evidence_dir / EVIDENCE_FILES[2]).read_text(encoding="utf-8"))
    raw39_replay = json.loads((evidence_dir / EVIDENCE_FILES[3]).read_text(encoding="utf-8"))
    raw47_replay = json.loads((evidence_dir / EVIDENCE_FILES[4]).read_text(encoding="utf-8"))
    stage_index = json.loads((evidence_dir / EVIDENCE_FILES[5]).read_text(encoding="utf-8"))
    raw39_parent = json.loads((evidence_dir / EVIDENCE_FILES[6]).read_text(encoding="utf-8"))
    raw39_manifest = json.loads((evidence_dir / EVIDENCE_FILES[7]).read_text(encoding="utf-8"))
    raw39_producer = raw39_parent["producers"]["0LA"]
    raw39_entries = [
        item for item in raw39_manifest.get("modules", [])
        if item.get("module") == "Raw39LAComplete"
    ]
    assert len(raw39_entries) == 1
    raw39_entry = raw39_entries[0]
    assert raw39_manifest["artifact_name"] == "raw39-0LA-semantic-proof"
    assert str(raw39_manifest["workflow"]["run_id"]) == str(raw39_producer["run_id"])
    assert raw39_manifest["proof_source_revision"] == raw39_producer["source_revision"]

    assert manifest["schema_version"] == 1
    assert manifest["artifact_name"] == "canonical37-kernel-closure"
    assert manifest["claim"] == {
        "theorem": ROOT_THEOREM,
        "parent_table": RAW47_TABLE,
        "weighted_bound": 6766859,
    }
    assert manifest["lean_version"].startswith("Lean (version 4.36.0-rc2")
    assert manifest["workflow"]["run_id"]
    assert manifest["workflow"]["workflow_head_sha"] == manifest["proof_source_revision"]
    assert manifest["module_count"] == len(manifest["modules"])
    assert raw112["source_revision"] == manifest["proof_source_revision"]
    assert raw112["raw112_parent_theorem"] == "BB6.Agent47Raw112.parent_cover"
    assert raw112["remaining_residual_count"] == 38
    assert raw112["raw39_transport_mode"] == raw39_replay["mode"]
    assert raw112["exact_at_champion_score"] == (
        "BB6.Agent10Raw112Canonical38AfterRaw39.exact_at_champion_score"
    )
    assert raw47_conditional["source_revision"] == manifest["proof_source_revision"]
    assert raw47_conditional["predecessor_source_revision"] == raw112["source_revision"]
    assert raw47_conditional["raw47_parent_table"] == RAW47_TABLE
    assert raw47_conditional["raw47_cover_hypothesis"] == "Cover (WeightedBound 6766859) p47"
    assert raw47_conditional["predecessor_remaining_residual_count"] == 38
    assert raw47_conditional["remaining_residual_count_conditional_on_raw47_cover"] == 37
    assert raw47["source_revision"] == manifest["proof_source_revision"]
    assert raw47["previous_residual_count"] == 38
    assert raw47["remaining_residual_count"] == 37
    assert raw47["raw47_accepted_run_id"] == RAW47_RUN_ID
    assert raw47["raw47_accepted_parent"]["table"] == RAW47_TABLE
    assert raw47["exact_at_champion_score"] == ROOT_THEOREM
    assert raw47["raw47_transport"]["relocation"]["report"] == raw47_replay
    assert REQUIRED_THEOREMS <= set(raw47["theorems"])
    for theorem in REQUIRED_THEOREMS:
        assert set(raw47["theorems"][theorem]) <= ALLOWED, (theorem, raw47["theorems"][theorem])

    expected_provenance = set(EVIDENCE_FILES)
    assert {Path(item["path"]).name for item in manifest.get("provenance_inputs", [])} == expected_provenance
    assert set(stage_index) == {"schema_version", "stage_modules"}
    modules = manifest["modules"]
    module_map = {entry["module"]: entry for entry in modules}
    assert len(module_map) == len(modules)
    validate_overlay_evidence(evidence_dir, raw47_replay, module_map)
    bridge_entry = module_map["Raw39Canonical40Bridge"]
    assert bridge_entry["source_sha256"] == raw112["raw39_bridge_source_sha256"]
    assert bridge_entry["olean_sha256"] == raw112["roots"]["Raw39Canonical40Bridge.olean"]
    canonical40_pin = validate_canonical40_source_pin(evidence_dir, raw112, module_map)
    stage_map = {item["module"]: item for item in stage_index["stage_modules"]}
    assert len(stage_map) == len(stage_index["stage_modules"])
    assert set(stage_map) <= set(module_map)
    assert len(raw39_replay.get("chunks", [])) == sum(
        1 for item in stage_map.values() if item["kind"] == "raw39"
    )
    assert len(raw47_replay.get("chunks", [])) == sum(
        1 for item in stage_map.values() if item["kind"] == "raw47"
    )
    assert sha(checkpoint_report) == sha(evidence_dir / "raw47-kernel-replay-report.json")

    output.mkdir(parents=True, exist_ok=True)
    (output / "sources").mkdir(exist_ok=True)
    (output / "evidence").mkdir(exist_ok=True)
    total_object_bytes = 0
    generated_sources = 0

    # Verify replay descriptors and their recorded metadata before packaging.
    for module, stage in stage_map.items():
        entry = module_map[module]
        assert entry["source_sha256"] == stage["descriptor_sha256"], module
        assert entry["olean_sha256"] == stage["stage_olean_sha256"], module
        assert entry["project_imports"] == stage["project_imports"], module
        metadata_report = evidence_dir / stage["report_path"]
        imports_file = evidence_dir / stage["imports_path"]
        objects_file = evidence_dir / stage["objects_path"]
        assert metadata_report.is_file() and sha(metadata_report) == stage["report_sha256"]
        assert imports_file.is_file() and sha(imports_file) == stage["imports_sha256"]
        assert objects_file.is_file() and sha(objects_file) == stage["objects_sha256"]
        report = json.loads(metadata_report.read_text(encoding="utf-8"))
        chunk = next(item for item in report.get("chunks", []) if item["stage"] == module)
        assert chunk["olean_sha256"] == stage["stage_olean_sha256"]
        assert chunk.get("source_modules", []) == stage["source_modules"]
        assert set(stage["tool_paths"]) == set(stage["tool_sha256"])
        for filename, relative in stage["tool_paths"].items():
            tool_file = evidence_dir / relative
            assert tool_file.is_file() and sha(tool_file) == stage["tool_sha256"][filename]
        source_value = Path(entry["source_path"])
        source = source_value if source_value.is_absolute() else REPO / source_value
        assert source.is_file() and sha(source) == stage["descriptor_sha256"]
        assert source.read_text(encoding="utf-8") == make_replay_descriptor(stage)

    for entry in modules:
        module = entry["module"]
        object_rel = safe_relative(entry["olean_path"], f"{module} object path")
        object_source = canonical / object_rel
        assert object_source.is_file(), (module, object_source)
        assert sha(object_source) == entry["olean_sha256"], module
        object_target = output / object_rel
        object_target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(object_source, object_target)
        total_object_bytes += object_target.stat().st_size

        source_value = Path(entry["source_path"])
        source = source_value if source_value.is_absolute() else REPO / source_value
        assert source.is_file() and sha(source) == entry["source_sha256"], module
        if module in stage_map:
            source_rel = Path("sources") / f"{module.replace('.', '/')}.lean"
            source_target = output / source_rel
            source_target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(source, source_target)
            entry["source_path"] = source_rel.as_posix()
            entry["source_kind"] = "kernel-replay-generated"
            generated_sources += 1
        elif entry.get("source_kind") != "tracked":
            source_rel = Path("sources") / f"{module.replace('.', '/')}.lean"
            source_target = output / source_rel
            source_target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(source, source_target)
            entry["source_path"] = source_rel.as_posix()
            entry["source_kind"] = "artifact"
            generated_sources += 1
        else:
            source_rel = safe_relative(entry["source_path"], f"{module} source path")
            assert (REPO / source_rel).is_file()
            entry["source_path"] = source_rel.as_posix()

    for module, entry in module_map.items():
        for dependency in entry["project_imports"]:
            assert dependency in module_map or is_standard(dependency), (module, dependency)

    root_entry = module_map[ROOT_MODULE]
    assert root_entry["olean_sha256"] == raw47["root_olean_sha256"]
    assert root_entry["source_sha256"] == raw47["source_sha256"]
    raw39la_entry = module_map["Raw39LAComplete"]
    raw39_pin = raw39_la_source_pin(
        evidence_dir,
        output / "sources" / "Raw39LAComplete.lean",
        output / "Raw39LAComplete.olean",
    )
    assert raw39la_entry["source_sha256"] == raw39_pin["source_sha256"]
    assert raw39la_entry["olean_sha256"] == raw39_pin["canonical_olean_sha256"]

    for name in EVIDENCE_FILES:
        source = evidence_dir / name
        assert source.is_file(), source
        shutil.copy2(source, output / "evidence" / name)
    for directory in ("replay-metadata", "replay-tools"):
        source = evidence_dir / directory
        if source.is_dir():
            shutil.copytree(source, output / "evidence" / directory, dirs_exist_ok=True)

    for item in manifest.get("provenance_inputs", []):
        name = Path(item["path"]).name
        assert name in expected_provenance
        item["path"] = f"evidence/{name}"
        assert sha(output / item["path"]) == item["sha256"], name

    manifest_path = output / "manifest.json"
    manifest_path.write_text(
        json.dumps(manifest, indent=2, sort_keys=True) + "\n",
        encoding="utf-8",
    )
    evidence_hashes = {name: sha(output / "evidence" / name) for name in EVIDENCE_FILES}
    receipt = {
        "schema_version": 1,
        "status": "source-accepted Canonical37 dependency-closed kernel environment",
        "artifact_name": "canonical37-kernel-closure",
        "workflow_run_id": str(manifest["workflow"]["run_id"]),
        "source_revision": manifest["proof_source_revision"],
        "root_module": ROOT_MODULE,
        "theorem": ROOT_THEOREM,
        "parent_table": RAW47_TABLE,
        "weighted_bound": 6766859,
        "previous_residual_count": 38,
        "remaining_residual_count": 37,
        "raw47_parent_run_id": RAW47_RUN_ID,
        "raw39_la_source_pin": raw39_pin,
        "canonical40_source_pin": canonical40_pin,
        "module_count": len(modules),
        "object_count": len(modules),
        "total_object_bytes": total_object_bytes,
        "generated_source_count": generated_sources,
        "checkpoint_chunk_count": len(raw47_replay.get("chunks", [])),
        "raw39_replay_chunk_count": len(raw39_replay.get("chunks", [])),
        "kernel_replay_module_count": len(stage_map),
        "kernel_replay_modules": stage_index["stage_modules"],
        "manifest_sha256": sha(manifest_path),
        "evidence_sha256": evidence_hashes,
    }
    (output / "closure_receipt.json").write_text(
        json.dumps(receipt, indent=2, sort_keys=True) + "\n",
        encoding="utf-8",
    )
    print(json.dumps(receipt, indent=2, sort_keys=True))
    return 0


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    subparsers = parser.add_subparsers(dest="command", required=True)

    prep = subparsers.add_parser("prepare")
    prep.add_argument("--work", type=Path, required=True)
    prep.add_argument("--output", type=Path, required=True)
    prep.set_defaults(function=prepare)

    pack = subparsers.add_parser("package")
    pack.add_argument("--canonical-dir", type=Path, required=True)
    pack.add_argument("--manifest", type=Path, required=True)
    pack.add_argument("--evidence-dir", type=Path, required=True)
    pack.add_argument("--checkpoint-report", type=Path, required=True)
    pack.add_argument("--output-dir", type=Path, required=True)
    pack.set_defaults(function=package)

    args = parser.parse_args()
    return args.function(args)


if __name__ == "__main__":
    raise SystemExit(main())
