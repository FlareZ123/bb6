#!/usr/bin/env python3
"""Preserve the accepted Canonical37 kernel before downstream source recovery.

This is NOT a consumer closure: it retains the producer work tree, including
generated bridges and transport evidence, so source preparation can be retried
without proving Raw39/Raw112/Raw47 again. Authenticate the originating run and
its artifact independently before restoring; inventory hashes bind its payload.
"""
from __future__ import annotations

import argparse
import json
import os
import shutil
from pathlib import Path

from canonical37_export_checkpoint import (
    MODE, ROOT_MODULE, ROOT_THEOREM, RAW47_TABLE, EVIDENCE_FILES,
    OPTIONAL_ROOTS, require, safe_revision, sha256_file, inventory, copy_payload,
)

NAME = "canonical37-sweep-extension-acceptance-checkpoint"
ROOTS = ("canonical", "evidence", "raw47-kernel-replay", "Raw39Canonical40Bridge.lean")
EARLY_EVIDENCE = tuple(x for x in EVIDENCE_FILES if x != "replay-stage-index.json")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
THEOREMS = {
    "BB6.Agent29Raw47AfterRaw112." + suffix
    for suffix in ("literal_eq_accepted_parent", "p47_source_cover",
                   "sound_integrated", "count37", "exact_at_champion_score")
}


def read(path):
    require(path.is_file(), f"missing acceptance evidence: {path}")
    return json.loads(path.read_text(encoding="utf-8"))


def validate(work, revision):
    require(safe_revision(revision), "invalid proof revision")
    for name in ROOTS:
        require((work / name).exists(), f"missing acceptance payload: {name}")
    e = work / "evidence"
    for name in EARLY_EVIDENCE:
        require((e / name).is_file(), f"missing pre-export evidence: {name}")
    raw112, cond, full, old, report = [read(e / name) for name in EVIDENCE_FILES[:5]]
    require(all(x.get("source_revision") == revision for x in (raw112, cond, full)),
            "proof source revision mismatch")
    require(cond.get("predecessor_source_revision") == revision, "conditional predecessor mismatch")
    require(raw112.get("remaining_residual_count") == 38 and
            full.get("previous_residual_count") == 38 and
            full.get("remaining_residual_count") == 37, "wrong roster count")
    require(full.get("exact_at_champion_score") == ROOT_THEOREM, "wrong root theorem")
    parent = full.get("raw47_accepted_parent", {})
    require(parent.get("table") == RAW47_TABLE and
            str(full.get("raw47_accepted_run_id")) == "46068688341", "wrong Raw47 parent")
    require(raw112.get("raw39_transport_mode") == old.get("mode"), "wrong Raw39 transport")
    profiles = full.get("theorems", {})
    require(THEOREMS <= set(profiles) and all(isinstance(a, list) and set(a) <= ALLOWED
            for a in profiles.values()), "incomplete or forbidden axiom profiles")
    require(report.get("mode") == MODE and report.get("complete") is True and
            report.get("chunks") == [], "not a completed sweep extension")
    relocation = full.get("raw47_transport", {}).get("relocation", {})
    require(relocation.get("report") == report, "transport receipt mismatch")
    roots = sorted((work / "canonical").rglob(ROOT_MODULE + ".olean"))
    require(len(roots) == 1, "expected one accepted Canonical37 root object")
    root = roots[0]
    require(sha256_file(root) == full.get("root_olean_sha256"), "root object mismatch")
    require(sha256_file(work / "Raw39Canonical40Bridge.lean") ==
            raw112.get("raw39_bridge_source_sha256"), "Raw39 bridge source mismatch")
    meta = work / "raw47-kernel-replay"
    bridge = meta / "Raw47KernelBridge.lean"
    require(bridge.is_file() and sha256_file(bridge) == relocation.get("source_sha256"),
            "Raw47 bridge source mismatch")
    require((root.parent / "Raw47KernelBridge.olean").is_file() and
            sha256_file(root.parent / "Raw47KernelBridge.olean") ==
            relocation.get("bridge_olean_sha256"), "Raw47 bridge object mismatch")
    require(read(meta / "report.json") == report, "transport report mismatch")
    for name, key in (("extension-receipt.json", "extension_receipt_sha256"),
                      ("raw47-source-manifest.json", "producer_manifest_sha256")):
        f = meta / name
        require(f.is_file() and sha256_file(f) == report.get(key), f"wrong {name}")
    for name in ("other-objects.txt", "other-object-sha256.tsv", "exact-kernel-pairs.tsv"):
        require((meta / name).is_file(), f"missing {name}")
    selected = report.get("selected_producer_modules", {})
    require("SweepData" in selected and "Raw47Complete" in selected,
            "incomplete selected producer set")
    for name, pin in selected.items():
        require(name and name.replace("_", "").isalnum(), f"invalid module name {name}")
        source = meta / "selected-sources" / (name + ".lean")
        obj = root.parent / (name + ".olean")
        require(source.is_file() and sha256_file(source) == pin.get("source_sha256"),
                f"source mismatch {name}")
        require(obj.is_file() and sha256_file(obj) == pin.get("olean_sha256"),
                f"object mismatch {name}")
    return {"root": root.relative_to(work).as_posix(),
            "root_sha256": full["root_olean_sha256"], "selected": len(selected),
            "source_sha256": full["source_sha256"]}


def create(work, output, run_id, revision, hardlink_stage=False):
    work, output = work.resolve(), output.resolve()
    require(run_id.isdigit(), "invalid producing run id")
    require(work != output and work not in output.parents and output not in work.parents,
            "checkpoint must be outside the proof work tree")
    require(not output.exists(), "checkpoint destination already exists")
    acceptance = validate(work, revision)
    roots = list(ROOTS) + [name for name in OPTIONAL_ROOTS if (work / name).exists()]
    # Inventory the source first: do not follow symlinks while copying.
    if hardlink_stage:
        # The same runner uploads before any later mutation. Do not allocate
        # another multi-gigabyte physical copy or scan the full tree twice.
        for name in roots:
            src, dst = work / name, output / name
            require(not src.is_symlink(), f"symlink payload: {src}")
            if src.is_dir():
                for p in src.rglob("*"):
                    require(not p.is_symlink(), f"symlink payload: {p}")
                shutil.copytree(src, dst, copy_function=os.link)
            else:
                dst.parent.mkdir(parents=True, exist_ok=True)
                os.link(src, dst)
        files = inventory(output, roots)
    else:
        files = inventory(work, roots)
        copy_payload(work, output, roots)
        require(inventory(output, roots) == files, "checkpoint copy changed")
    manifest = {"schema_version": 1, "artifact_name": NAME, "run_id": run_id,
                "proof_source_revision": revision, "payload_roots": roots,
                "acceptance": acceptance, "files": files}
    (output / "checkpoint.json").write_text(json.dumps(manifest, sort_keys=True) + "\n")
    return manifest


def verify(checkpoint, run_id, revision):
    require(run_id.isdigit() and safe_revision(revision), "invalid independent pins")
    manifest = read(checkpoint / "checkpoint.json")
    require(manifest.get("schema_version") == 1 and manifest.get("artifact_name") == NAME and
            manifest.get("run_id") == run_id and
            manifest.get("proof_source_revision") == revision, "checkpoint identity mismatch")
    roots = manifest.get("payload_roots", [])
    require(len(roots) == len(set(roots)) and set(ROOTS) <= set(roots) <=
            set(ROOTS) | set(OPTIONAL_ROOTS), "wrong checkpoint roots")
    require(inventory(checkpoint, roots) == manifest.get("files"), "checkpoint inventory mismatch")
    require(validate(checkpoint, revision) == manifest.get("acceptance"), "acceptance mismatch")
    return manifest


def restore(checkpoint, work, run_id, revision):
    checkpoint, work = checkpoint.resolve(), work.resolve()
    require(work != checkpoint and work not in checkpoint.parents and
            checkpoint not in work.parents, "restore outside checkpoint tree")
    require(not work.exists(), "restore target already exists")
    manifest = verify(checkpoint, run_id, revision)
    copy_payload(checkpoint, work, manifest["payload_roots"])
    require(inventory(work, manifest["payload_roots"]) == manifest["files"],
            "restored inventory differs")
    return manifest


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="command", required=True)
    for command in ("create", "verify", "restore"):
        p = sub.add_parser(command)
        p.add_argument("--run-id", required=True)
        p.add_argument("--source-revision", required=True)
        if command == "create":
            p.add_argument("--work", type=Path, required=True)
            p.add_argument("--output", type=Path, required=True)
            p.add_argument("--hardlink-stage", action="store_true")
        else:
            p.add_argument("--input", type=Path, required=True)
            if command == "restore":
                p.add_argument("--work", type=Path, required=True)
    a = parser.parse_args()
    if a.command == "create":
        m = create(a.work, a.output, a.run_id, a.source_revision, a.hardlink_stage)
    elif a.command == "verify":
        m = verify(a.input, a.run_id, a.source_revision)
    else:
        m = restore(a.input, a.work, a.run_id, a.source_revision)
    print(json.dumps({k: v for k, v in m.items() if k != "files"}, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
