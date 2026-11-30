#!/usr/bin/env python3
"""Checkpoint the source-accepted Canonical38 environment before Raw47.

Only the exact linked kernel directory and retained source/receipt metadata
are staged. Redundant downloaded archives and duplicate object banks are
excluded. This is a resumable producer environment, NOT a Canonical37
consumer closure or a replacement for the downstream source/axiom gates.
"""
from __future__ import annotations

import argparse
import json
import os
from pathlib import Path

from canonical37_export_checkpoint import (
    EVIDENCE_FILES, OPTIONAL_ROOTS, inventory, require, safe_revision, sha256_file,
)

NAME = "canonical38-accepted-kernel-checkpoint"
MODULE = "Raw112Canonical38AfterRaw39"
NS = "BB6.Agent10Raw112Canonical38AfterRaw39"
TARGETS = {NS + "." + s for s in (
    "p112_count39", "p112_cover", "count38", "raw112_removed",
    "sound_integrated", "sound_at", "exact_at_champion_score",
)}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
TABLE = "1RB---_1RC---_0RD---_1LD1RE_---1LC_------"
REQUIRED_ROOTS = ("canonical", "evidence", "Raw39Canonical40Bridge.lean")
REQUIRED_EVIDENCE = tuple(EVIDENCE_FILES[i] for i in (0, 3, 6, 7, 8, 9))
META_SUFFIXES = {".lean", ".json", ".tsv", ".txt", ".log"}


def read(path):
    require(path.is_file(), f"missing checkpoint receipt: {path}")
    return json.loads(path.read_text(encoding="utf-8"))


def validate(work, revision):
    require(safe_revision(revision), "invalid proof revision")
    e = work / "evidence"
    for name in REQUIRED_EVIDENCE:
        require((e / name).is_file(), f"missing Canonical38 evidence: {name}")
    require(not (e / "raw39-source-preservation-error.txt").exists(),
            "Raw39 source preservation failed")
    receipt = read(e / REQUIRED_EVIDENCE[0])
    require(receipt.get("source_revision") == revision, "source revision mismatch")
    require(receipt.get("previous_residual_count") == 39 and
            receipt.get("remaining_residual_count") == 38, "wrong roster counts")
    require(receipt.get("exact_at_champion_score") == NS + ".exact_at_champion_score",
            "wrong root theorem")
    require(receipt.get("raw112_parent_theorem") == "BB6.Agent47Raw112.parent_cover" and
            receipt.get("raw112_parent_table") == TABLE and
            receipt.get("raw112_weighted_bound") == 100000, "wrong Raw112 parent")
    profiles = receipt.get("theorems", {})
    require(TARGETS <= set(profiles) and all(isinstance(v, list) and set(v) <= ALLOWED
            for v in profiles.values()), "incomplete or forbidden theorem profiles")
    transport = read(e / "raw39-replay-report.json")
    require(transport.get("complete") is True and
            receipt.get("raw39_transport_mode") == transport.get("mode"),
            "Raw39 transport mismatch")
    require(sha256_file(work / "Raw39Canonical40Bridge.lean") ==
            receipt.get("raw39_bridge_source_sha256"), "generated bridge source mismatch")
    candidates = sorted((work / "canonical").rglob(MODULE + ".olean"))
    require(len(candidates) == 1, "expected exactly one Canonical38 root")
    root = candidates[0]
    roots = receipt.get("roots", {})
    require(MODULE + ".olean" in roots, "missing accepted root hash")
    for name, digest in roots.items():
        require(Path(name).name == name and name.endswith(".olean"), "unsafe root name")
        obj = root.parent / name
        require(obj.is_file() and sha256_file(obj) == digest, f"root hash mismatch: {name}")
    require((root.parent / "Raw112ClosedCover.olean").is_file(), "missing Raw112 parent object")
    pred = receipt.get("accepted_predecessor", {})
    pin = pred.get("canonical40_source_pin", {})
    require(pred.get("canonical40_source_error") is None and
            pin.get("module") == "Canonical40Extra57", "missing Canonical40 source pin")
    source_rel = Path(pin.get("source_path", ""))
    require(not source_rel.is_absolute() and ".." not in source_rel.parts, "unsafe source pin")
    source = work / "canonical" / source_rel
    require(source.is_file() and sha256_file(source) == pin.get("source_sha256"),
            "Canonical40 source mismatch")
    require(sha256_file(root.parent / "Canonical40Extra57.olean") ==
            pin.get("accepted_olean_sha256") == pin.get("recompiled_olean_sha256"),
            "Canonical40 object mismatch")
    require(sha256_file(e / "canonical40-raw57-delta.json") ==
            pin.get("canonical40_delta_report_sha256"), "Canonical40 delta mismatch")
    return {"root": root.relative_to(work).as_posix(),
            "root_sha256": roots[MODULE + ".olean"],
            "receipt_sha256": sha256_file(e / REQUIRED_EVIDENCE[0]),
            "raw112_run_id": receipt["raw112_run_id"]}


def link_file(work, output, src):
    require(src.is_file() and not src.is_symlink(), f"invalid staging file: {src}")
    dst = output / src.relative_to(work)
    dst.parent.mkdir(parents=True, exist_ok=True)
    os.link(src, dst)


def create(work, output, run_id, revision):
    work, output = work.resolve(), output.resolve()
    require(run_id.isdigit() and safe_revision(revision), "invalid producer pin")
    require(work != output and work not in output.parents and output not in work.parents,
            "checkpoint must be outside work")
    require(not output.exists(), "checkpoint already exists")
    accepted = validate(work, revision)
    linked = (work / accepted["root"]).parent
    output.mkdir()
    # Exactly one linked import root; retain its whole file set (including
    # future companion .olean files). All other canonical banks retain
    # textual metadata only. No downloaded ZIPs or duplicate .olean banks.
    for p in sorted((work / "canonical").rglob("*")):
        require(not p.is_symlink(), f"symlink in canonical tree: {p}")
        if p.is_file() and (p.is_relative_to(linked) or p.suffix in META_SUFFIXES):
            link_file(work, output, p)
    roots = list(REQUIRED_ROOTS)
    link_file(work, output, work / "Raw39Canonical40Bridge.lean")
    for name in ("evidence", *OPTIONAL_ROOTS):
        base = work / name
        if not base.exists():
            continue
        require(not base.is_symlink(), f"symlink payload: {base}")
        paths = [base] if base.is_file() else sorted(base.rglob("*"))
        for p in paths:
            require(not p.is_symlink(), f"symlink payload: {p}")
            if p.is_file():
                link_file(work, output, p)
        if name not in roots and (output / name).exists():
            roots.append(name)
    # Staging uses hard links on the same runner filesystem; the workflow
    # uploads before any subsequent step can mutate the producer. Hash the
    # staged files once, not the entire source tree twice.
    files = inventory(output, roots)
    require(validate(output, revision) == accepted, "staged root mismatch")
    manifest = {"schema_version": 1, "artifact_name": NAME, "run_id": run_id,
                "proof_source_revision": revision, "payload_roots": roots,
                "acceptance": accepted, "files": files,
                "total_bytes": sum(v["size"] for v in files)}
    (output / "checkpoint.json").write_text(json.dumps(manifest, sort_keys=True) + "\n")
    return manifest


def verify(work, run_id, revision):
    require(run_id.isdigit() and safe_revision(revision), "invalid independent pins")
    manifest = read(work / "checkpoint.json")
    require(manifest.get("schema_version") == 1 and manifest.get("artifact_name") == NAME and
            manifest.get("run_id") == run_id and
            manifest.get("proof_source_revision") == revision, "checkpoint identity mismatch")
    roots = manifest.get("payload_roots", [])
    require(len(roots) == len(set(roots)) and set(REQUIRED_ROOTS) <= set(roots) <=
            set(REQUIRED_ROOTS) | set(OPTIONAL_ROOTS), "invalid payload roots")
    files = inventory(work, roots)
    require(files == manifest.get("files"), "checkpoint inventory mismatch")
    require(sum(v["size"] for v in files) == manifest.get("total_bytes"), "byte count mismatch")
    require(validate(work, revision) == manifest.get("acceptance"), "accepted root mismatch")
    return manifest


def main():
    p = argparse.ArgumentParser(description=__doc__)
    sub = p.add_subparsers(dest="command", required=True)
    for name in ("create", "verify"):
        s = sub.add_parser(name)
        s.add_argument("--work", type=Path, required=True)
        s.add_argument("--run-id", required=True)
        s.add_argument("--source-revision", required=True)
        if name == "create":
            s.add_argument("--output", type=Path, required=True)
    a = p.parse_args()
    if a.command == "create":
        m = create(a.work, a.output, a.run_id, a.source_revision)
    else:
        m = verify(a.work, a.run_id, a.source_revision)
    print(json.dumps({k: v for k, v in m.items() if k != "files"}, sort_keys=True))


if __name__ == "__main__":
    main()
