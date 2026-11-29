#!/usr/bin/env python3
"""Package an accepted Canonical37 Lean environment as a verified import closure."""

from __future__ import annotations

import argparse
import hashlib
import json
import shutil
from pathlib import Path

REPO = Path(__file__).resolve().parents[2]
ROOT_MODULE = "Raw47Canonical37AfterRaw112"
ROOT_SOURCE = "im-results/agent29-raw47-after-raw112/Raw47Canonical37AfterRaw112.lean"
ROOT_THEOREM = "BB6.Agent29Raw47AfterRaw112.exact_at_champion_score"
RAW47_TABLE = "1RB---_1RC---_0RD---_1LD0RC_------_------"
RAW47_RUN_ID = 46068688341
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
STANDARD_PREFIXES = ("Lean", "Init", "Std", "Batteries", "Mathlib", "Cryptids", "BusyBeaver")
EVIDENCE_FILES = (
    "raw112-after-raw39-canonical38.json",
    "raw47-conditional-after-raw112-canonical37.json",
    "raw47-after-raw112-canonical37.json",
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


def prepare(args: argparse.Namespace) -> int:
    work = args.work.resolve()
    output = args.output.resolve()
    output.mkdir(parents=True, exist_ok=True)
    candidates = list(work.glob("*.lean"))
    for relative in ("raw39-staged", "raw39-generated-sources", "raw47-kernel-replay"):
        folder = work / relative
        if folder.is_dir():
            candidates.extend(folder.rglob("*.lean"))

    copied = 0
    for source in sorted(set(candidates)):
        destination = output / source.name
        if destination.exists():
            if sha(destination) != sha(source):
                raise RuntimeError(f"generated module source collision: {source.name}")
            continue
        shutil.copy2(source, destination)
        copied += 1
    print(json.dumps({
        "status": "prepared generated Lean sources for closure indexing",
        "source_root": str(output),
        "source_count": len(list(output.glob("*.lean"))),
        "newly_copied": copied,
    }, indent=2))
    return 0


def package(args: argparse.Namespace) -> int:
    canonical = args.canonical_dir.resolve()
    manifest_path = args.manifest.resolve()
    evidence_dir = args.evidence_dir.resolve()
    checkpoint_report = args.checkpoint_report.resolve()
    output = args.output_dir.resolve()
    output.mkdir(parents=True, exist_ok=True)
    (output / "sources").mkdir(exist_ok=True)
    (output / "evidence").mkdir(exist_ok=True)

    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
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

    modules = manifest["modules"]
    assert modules and manifest["module_count"] == len(modules)
    module_map = {entry["module"]: entry for entry in modules}
    assert len(module_map) == len(modules)
    assert ROOT_MODULE in module_map
    assert any(root["module"] == ROOT_MODULE for root in manifest["roots"])

    raw112 = json.loads((evidence_dir / EVIDENCE_FILES[0]).read_text(encoding="utf-8"))
    raw47_conditional = json.loads((evidence_dir / EVIDENCE_FILES[1]).read_text(encoding="utf-8"))
    raw47 = json.loads((evidence_dir / EVIDENCE_FILES[2]).read_text(encoding="utf-8"))
    replay = json.loads(checkpoint_report.read_text(encoding="utf-8"))

    assert raw112["source_revision"] == manifest["proof_source_revision"]
    assert raw112["raw112_parent_theorem"] == "BB6.Agent47Raw112.parent_cover"
    assert raw112["remaining_residual_count"] == 38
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
    assert replay.get("chunks"), "accepted Raw47 replay report has no checked chunks"
    required_theorems = {
        ROOT_THEOREM,
        "BB6.Agent29Raw47AfterRaw112.literal_eq_accepted_parent",
        "BB6.Agent29Raw47AfterRaw112.p47_source_cover",
        "BB6.Agent29Raw47AfterRaw112.sound_integrated",
        "BB6.Agent29Raw47AfterRaw112.count37",
    }
    assert required_theorems <= set(raw47["theorems"])
    for evidence in (raw112, raw47_conditional, raw47):
        for theorem, axioms in evidence.get("theorems", {}).items():
            assert set(axioms) <= ALLOWED, (theorem, axioms)

    total_object_bytes = 0
    generated_sources = 0
    for entry in modules:
        module = entry["module"]
        object_rel = safe_relative(entry["olean_path"], f"{module} object path")
        source_value = Path(entry["source_path"])
        source = source_value if source_value.is_absolute() else REPO / source_value
        assert source.is_file(), (module, source)
        assert sha(source) == entry["source_sha256"], module

        object_source = canonical / object_rel
        assert object_source.is_file(), (module, object_source)
        object_digest = sha(object_source)
        assert object_digest == entry["olean_sha256"], module
        object_target = output / object_rel
        object_target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(object_source, object_target)
        total_object_bytes += object_target.stat().st_size

        if entry.get("source_kind") != "tracked":
            source_rel = Path("sources") / (module.replace(".", "/") + ".lean")
            source_target = output / source_rel
            source_target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(source, source_target)
            entry["source_path"] = source_rel.as_posix()
            entry["source_kind"] = "artifact"
            generated_sources += 1
        else:
            source_rel = safe_relative(entry["source_path"], f"{module} source path")
            assert (REPO / source_rel).is_file()

        for dependency in entry["project_imports"]:
            assert dependency in module_map or is_standard(dependency), (
                module, dependency
            )

    root_entry = module_map[ROOT_MODULE]
    assert root_entry["olean_sha256"] == raw47["root_olean_sha256"]
    assert root_entry["source_sha256"] == raw47["source_sha256"]

    evidence_names = list(EVIDENCE_FILES) + ["raw47-kernel-replay-report.json"]
    evidence_sources = [
        evidence_dir / EVIDENCE_FILES[0],
        evidence_dir / EVIDENCE_FILES[1],
        evidence_dir / EVIDENCE_FILES[2],
        checkpoint_report,
    ]
    evidence_hashes = {}
    for name, source in zip(evidence_names, evidence_sources):
        assert source.is_file(), source
        target = output / "evidence" / name
        shutil.copy2(source, target)
        evidence_hashes[name] = sha(target)

    # Provenance paths are rewritten to the packaged evidence names. Their
    # hashes remain unchanged and are independently checked by the consumer.
    expected_provenance = {
        "raw112-after-raw39-canonical38.json",
        "raw47-conditional-after-raw112-canonical37.json",
        "raw47-after-raw112-canonical37.json",
        "report.json",
    }
    assert {Path(item["path"]).name for item in manifest.get("provenance_inputs", [])} == expected_provenance
    provenance_names = {
        "raw112-after-raw39-canonical38.json": "evidence/raw112-after-raw39-canonical38.json",
        "raw47-conditional-after-raw112-canonical37.json": "evidence/raw47-conditional-after-raw112-canonical37.json",
        "raw47-after-raw112-canonical37.json": "evidence/raw47-after-raw112-canonical37.json",
        "report.json": "evidence/raw47-kernel-replay-report.json",
    }
    for item in manifest.get("provenance_inputs", []):
        name = Path(item["path"]).name
        assert name in provenance_names, name
        item["path"] = provenance_names[name]
        assert item["sha256"] == evidence_hashes[Path(item["path"]).name]

    manifest_path = output / "manifest.json"
    manifest_path.write_text(
        json.dumps(manifest, indent=2, sort_keys=True) + "\n",
        encoding="utf-8",
    )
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
        "module_count": len(modules),
        "object_count": len(modules),
        "total_object_bytes": total_object_bytes,
        "generated_source_count": generated_sources,
        "checkpoint_chunk_count": len(replay["chunks"]),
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
