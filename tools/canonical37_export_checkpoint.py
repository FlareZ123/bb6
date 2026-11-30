#!/usr/bin/env python3
"""Create, verify, and restore an authenticated Canonical37 sweep-extension export checkpoint."""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import shutil
from pathlib import Path

MODE = "authenticated-sweepdata-conservative-extension"
ARTIFACT_NAME = "canonical37-sweep-extension-export-checkpoint"
ROOT_MODULE = "Raw47Canonical37AfterRaw112"
ROOT_THEOREM = "BB6.Agent29Raw47AfterRaw112.exact_at_champion_score"
RAW47_TABLE = "1RB---_1RC---_0RD---_1LD0RC_------_------"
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
RAW39_CHILDREN = (
    "Raw39LAComplete",
    "Raw39LBComplete",
    "Raw391LAComplete",
    "Raw391REComplete",
    "Raw390LEComplete",
    "Raw391LEComplete",
)
RAW57_DATA = (
    "Raw57LA1Data", "Raw57LB0Data", "Raw57LB1Data", "Raw57LC0Data",
    "Raw57LC1Data", "Raw57LD0Data", "Raw57LE1Data", "Raw57LF0Data",
    "Raw57LF1Data", "Raw57RAData", "Raw57RA1Data", "Raw57RB0Data",
    "Raw57RB1Data", "Raw57RC0Data", "Raw57RC1Data", "Raw57RE0Data",
    "Raw57RE1Data", "Raw57RF0Data", "Raw57RF1Data",
)
REQUIRED_GENERATED = (
    *RAW39_CHILDREN,
    "Raw112Data",
    "FourHoleData",
    "Canonical40Extra57",
    "Canonical46ReadyR106R79R83R85R69R73R78",
    "Canonical41Extra63R61R67R59R122",
    "Raw39Canonical40Bridge",
    "Raw47KernelBridge",
    *RAW57_DATA,
)
REQUIRED_ROOTS = (
    "canonical",
    "evidence",
    "raw47-kernel-replay",
    "canonical37-generated-sources",
)
OPTIONAL_ROOTS = (
    "raw39-replay-metadata",
    "kernel-tool",
    "raw47-stage-tool",
    "raw39-generated-sources",
)


class CheckpointError(ValueError):
    """The checkpoint or its source-acceptance boundary is invalid."""


def sha256_file(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            digest.update(block)
    return digest.hexdigest()


def require(condition: bool, message: str) -> None:
    if not condition:
        raise CheckpointError(message)


def safe_revision(value: str) -> bool:
    return bool(re.fullmatch(r"[0-9a-f]{40}", value))


def inventory(root: Path, payload_roots: list[str]) -> list[dict]:
    entries = []
    for name in payload_roots:
        base = root / name
        require(base.exists(), f"missing checkpoint payload: {name}")
        require(not base.is_symlink(), f"symlink payload is forbidden: {name}")
        paths = [base] if base.is_file() else sorted(base.rglob("*"))
        for path in paths:
            require(not path.is_symlink(), f"symlink payload is forbidden: {path}")
            if path.is_file():
                entries.append({
                    "path": path.relative_to(root).as_posix(),
                    "size": path.stat().st_size,
                    "sha256": sha256_file(path),
                })
    return sorted(entries, key=lambda item: item["path"])


def validate_payload(root: Path, run_id: str, source_revision: str) -> dict:
    require(run_id.isdigit(), f"invalid producer run id: {run_id!r}")
    require(safe_revision(source_revision), f"invalid proof source revision: {source_revision!r}")
    for name in REQUIRED_ROOTS:
        require((root / name).exists(), f"missing required checkpoint input: {name}")
    for name in EVIDENCE_FILES:
        require((root / "evidence" / name).is_file(), f"missing evidence input: {name}")

    evidence = root / "evidence"
    raw112 = json.loads((evidence / EVIDENCE_FILES[0]).read_text(encoding="utf-8"))
    conditional = json.loads((evidence / EVIDENCE_FILES[1]).read_text(encoding="utf-8"))
    raw47 = json.loads((evidence / EVIDENCE_FILES[2]).read_text(encoding="utf-8"))
    raw39_report = json.loads((evidence / EVIDENCE_FILES[3]).read_text(encoding="utf-8"))
    raw47_report_path = evidence / EVIDENCE_FILES[4]
    raw47_report = json.loads(raw47_report_path.read_text(encoding="utf-8"))

    require(raw112.get("source_revision") == source_revision, "Raw112 source revision differs from checkpoint pin")
    require(conditional.get("source_revision") == source_revision, "Raw47 conditional source revision differs from checkpoint pin")
    require(conditional.get("predecessor_source_revision") == source_revision, "Raw47 conditional predecessor revision differs")
    require(raw47.get("source_revision") == source_revision, "Raw47 source revision differs from checkpoint pin")
    require(raw112.get("remaining_residual_count") == 38, "Raw112 residual count is not 38")
    require(raw47.get("previous_residual_count") == 38, "Raw47 predecessor residual count is not 38")
    require(raw47.get("remaining_residual_count") == 37, "Raw47 residual count is not 37")
    require(raw47.get("exact_at_champion_score") == ROOT_THEOREM, "Raw47 root theorem identity differs")
    require(raw47.get("raw47_accepted_parent", {}).get("table") == RAW47_TABLE, "Raw47 parent table differs")
    require(raw112.get("raw39_transport_mode") == raw39_report.get("mode"), "Raw39 transport report mismatch")

    generated = root / "canonical37-generated-sources"
    raw39_bridge = generated / "Raw39Canonical40Bridge.lean"
    raw47_bridge = root / "raw47-kernel-replay" / "Raw47KernelBridge.lean"
    require(raw39_bridge.is_file(), "generated Raw39 bridge is missing")
    require(sha256_file(raw39_bridge) == raw112.get("raw39_bridge_source_sha256"),
            "generated Raw39 bridge differs from accepted source receipt")
    require(raw47_bridge.is_file(), "Raw47 kernel bridge source is missing from transport metadata")
    generated_raw47_bridge = generated / "Raw47KernelBridge.lean"
    require(generated_raw47_bridge.is_file() and sha256_file(generated_raw47_bridge) == sha256_file(raw47_bridge),
            "generated Raw47 kernel bridge differs from transport metadata")

    missing_generated = [name for name in REQUIRED_GENERATED if not (generated / f"{name}.lean").is_file()]
    require(not missing_generated, f"generated Canonical37 source set is incomplete: {missing_generated}")

    roots = sorted((root / "canonical").rglob(f"{ROOT_MODULE}.olean"))
    require(len(roots) == 1, f"expected exactly one Canonical37 root object, found {len(roots)}")

    require(raw47_report.get("mode") == MODE, f"unexpected Raw47 transport mode: {raw47_report.get('mode')!r}")
    require(raw47_report.get("complete") is True, "sweep-extension report is not complete")
    require(raw47_report.get("chunks") == [], "sweep-extension report unexpectedly contains replay chunks")
    metadata = evidence / "replay-metadata" / "raw47"
    extension_receipt = metadata / "extension-receipt.json"
    producer_manifest = metadata / "raw47-source-manifest.json"
    require(extension_receipt.is_file(), "missing authenticated SweepData extension receipt")
    require(producer_manifest.is_file(), "missing Raw47 source manifest")
    require(sha256_file(extension_receipt) == raw47_report.get("extension_receipt_sha256"),
            "SweepData extension receipt hash mismatch")
    require(sha256_file(producer_manifest) == raw47_report.get("producer_manifest_sha256"),
            "Raw47 producer manifest hash mismatch")
    require((metadata / "other-objects.txt").is_file(), "missing checked non-SweepData object list")
    require((metadata / "other-object-sha256.tsv").is_file(), "missing checked non-SweepData object inventory")

    selected = raw47_report.get("selected_producer_modules", {})
    require(isinstance(selected, dict) and bool(selected), "sweep-extension selected-source bank is empty")
    selected_dir = root / "raw47-kernel-replay" / "selected-sources"
    require(selected_dir.is_dir(), "missing selected-producer source bank")
    for module, pin in selected.items():
        require(module and module.replace("_", "").isalnum(), f"unsafe selected module name: {module!r}")
        source = selected_dir / f"{module}.lean"
        require(source.is_file(), f"missing selected producer source: {module}")
        require(sha256_file(source) == pin.get("source_sha256"), f"selected producer source hash mismatch: {module}")

    return {
        "raw47_report_sha256": sha256_file(raw47_report_path),
        "extension_receipt_sha256": sha256_file(extension_receipt),
        "selected_producer_module_count": len(selected),
        "canonical_root_object": roots[0].relative_to(root).as_posix(),
        "raw39_transport_mode": raw39_report.get("mode"),
    }


def copy_payload(source: Path, destination: Path, payload_roots: list[str], hardlink_stage: bool = False) -> None:
    destination.mkdir(parents=True, exist_ok=True)
    for name in payload_roots:
        src = source / name
        dst = destination / name
        require(not src.is_symlink(), f"symlink payload: {src}")
        if src.is_dir():
            if hardlink_stage:
                for p in src.rglob('*'):
                    require(not p.is_symlink(), f"symlink payload: {p}")
            shutil.copytree(src, dst, copy_function=os.link if hardlink_stage else shutil.copy2)
        else:
            dst.parent.mkdir(parents=True, exist_ok=True)
            (os.link if hardlink_stage else shutil.copy2)(src, dst)


def create_checkpoint(work: Path, output: Path, run_id: str, source_revision: str, hardlink_stage: bool = False) -> dict:
    work = work.resolve()
    output = output.resolve()
    require(output != work and output not in work.parents, "checkpoint output must not replace or contain the work root")
    if output.exists():
        shutil.rmtree(output)
    validate_payload(work, run_id, source_revision)
    payload_roots = list(REQUIRED_ROOTS)
    payload_roots.extend(name for name in OPTIONAL_ROOTS if (work / name).exists())
    copy_payload(work, output, payload_roots, hardlink_stage)
    acceptance = validate_payload(output, run_id, source_revision)
    files = inventory(output, payload_roots)
    manifest = {
        "schema_version": 1,
        "artifact_name": ARTIFACT_NAME,
        "run_id": run_id,
        "proof_source_revision": source_revision,
        "transport": MODE,
        "root_module": ROOT_MODULE,
        "root_theorem": ROOT_THEOREM,
        "parent_table": RAW47_TABLE,
        "weighted_bound": 6766859,
        "previous_residual_count": 38,
        "remaining_residual_count": 37,
        "payload_roots": payload_roots,
        "file_count": len(files),
        "total_bytes": sum(item["size"] for item in files),
        "acceptance": acceptance,
        "files": files,
    }
    (output / "checkpoint.json").write_text(
        json.dumps(manifest, indent=2, sort_keys=True) + "\n", encoding="utf-8"
    )
    return manifest


def verify_checkpoint(checkpoint: Path, expected_run_id: str | None = None) -> dict:
    checkpoint = checkpoint.resolve()
    manifest_path = checkpoint / "checkpoint.json"
    require(manifest_path.is_file(), f"missing checkpoint manifest: {manifest_path}")
    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    require(manifest.get("schema_version") == 1, "unsupported checkpoint schema")
    require(manifest.get("artifact_name") == ARTIFACT_NAME, "unexpected checkpoint artifact name")
    require(manifest.get("transport") == MODE, "checkpoint is not a sweep-extension handoff")
    run_id = str(manifest.get("run_id", ""))
    if expected_run_id is not None:
        require(run_id == str(expected_run_id), "checkpoint run id differs from requested producer")
    source_revision = str(manifest.get("proof_source_revision", ""))
    roots = manifest.get("payload_roots", [])
    require(isinstance(roots, list) and set(REQUIRED_ROOTS) <= set(roots), "checkpoint payload roots are incomplete")
    require(all(isinstance(name, str) and name and not Path(name).is_absolute() and ".." not in Path(name).parts for name in roots),
            "checkpoint payload root path is unsafe")
    acceptance = validate_payload(checkpoint, run_id, source_revision)
    files = inventory(checkpoint, roots)
    require(files == manifest.get("files"), "checkpoint file inventory or SHA-256 verification failed")
    require(manifest.get("file_count") == len(files), "checkpoint file count mismatch")
    require(manifest.get("total_bytes") == sum(item["size"] for item in files), "checkpoint byte count mismatch")
    require(acceptance == manifest.get("acceptance"), "checkpoint acceptance receipt mismatch")
    return manifest


def restore_checkpoint(checkpoint: Path, work: Path, expected_run_id: str | None = None) -> dict:
    checkpoint = checkpoint.resolve()
    work = work.resolve()
    require(work != checkpoint and checkpoint not in work.parents, "restore target must not replace or contain the checkpoint")
    manifest = verify_checkpoint(checkpoint, expected_run_id)
    if work.exists():
        require(not any(work.iterdir()), f"restore target is not empty: {work}")
    work.mkdir(parents=True, exist_ok=True)
    copy_payload(checkpoint, work, manifest["payload_roots"])
    validate_payload(work, str(manifest["run_id"]), str(manifest["proof_source_revision"]))
    return manifest


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="command", required=True)
    create = sub.add_parser("create")
    create.add_argument("--work", type=Path, required=True)
    create.add_argument("--output", type=Path, required=True)
    create.add_argument("--run-id", required=True)
    create.add_argument("--source-revision", required=True)
    create.add_argument("--hardlink-stage", action="store_true")
    verify = sub.add_parser("verify")
    verify.add_argument("--input", type=Path, required=True)
    verify.add_argument("--run-id")
    restore = sub.add_parser("restore")
    restore.add_argument("--input", type=Path, required=True)
    restore.add_argument("--work", type=Path, required=True)
    restore.add_argument("--run-id")
    args = parser.parse_args()
    if args.command == "create":
        manifest = create_checkpoint(args.work, args.output, args.run_id, args.source_revision, args.hardlink_stage)
    elif args.command == "verify":
        manifest = verify_checkpoint(args.input, args.run_id)
    else:
        manifest = restore_checkpoint(args.input, args.work, args.run_id)
    print(json.dumps({
        "status": "ok",
        "artifact_name": ARTIFACT_NAME,
        "run_id": manifest["run_id"],
        "proof_source_revision": manifest["proof_source_revision"],
        "file_count": manifest["file_count"],
        "total_bytes": manifest["total_bytes"],
        "selected_producer_module_count": manifest["acceptance"]["selected_producer_module_count"],
    }, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
