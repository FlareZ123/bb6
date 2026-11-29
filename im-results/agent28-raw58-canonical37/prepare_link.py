#!/usr/bin/env python3
"""Authenticate Canonical37 and Raw58 artifacts, then link only their proof roots."""

from __future__ import annotations

import argparse
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
RAW42_DIR = ROOT / "im-results/agent10-raw42-after-raw47"
RAW58_DIR = ROOT / "im-results/agent4-raw58"

def load_module(name: str, path: Path):
    spec = importlib.util.spec_from_file_location(name, path)
    if spec is None or spec.loader is None:
        raise RuntimeError(f"cannot load {path}")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module

def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--canonical37-run-id", type=int, required=True)
    ap.add_argument("--canonical37-artifact-dir", type=Path, required=True)
    ap.add_argument("--raw58-run-id", type=int, default=45762057732)
    ap.add_argument("--work", type=Path, required=True)
    args = ap.parse_args()

    assert args.raw58_run_id == 45762057732, (
        "Raw58 artifact pin is fixed to the source-accepted run 45762057732"
    )
    work = args.work.resolve()
    work.mkdir(parents=True, exist_ok=False)

    consume = load_module("agent10_raw42_consume", RAW42_DIR / "consume.py")
    raw58 = load_module("agent4_raw58_assemble", RAW58_DIR / "assemble_canonical62.py")
    a68 = raw58.a68

    canonical37_receipt, predecessor, downloaded = consume.verify_canonical37(
        args.canonical37_run_id,
        args.canonical37_artifact_dir.resolve(),
        work,
    )
    canonical_roots = list(downloaded.rglob("Raw47Canonical37AfterRaw112.olean"))
    assert len(canonical_roots) == 1, [str(p) for p in canonical_roots]
    canonical_root = canonical_roots[0].parent
    assert (canonical_root / "Raw112Canonical38AfterRaw39.olean").is_file()
    assert (canonical_root / "Canonical40Extra57.olean").is_file()

    # The conditional predecessor source is deliberately recompiled from the
    # tracked file; it is not assumed to be present in the Canonical37 package.
    conditional_source = (
        ROOT / "im-results/agent29-raw47-after-raw112/"
        "Raw47Canonical37ConditionalAfterRaw112.lean"
    )
    conditional_object = canonical_root / "Raw47Canonical37ConditionalAfterRaw112.olean"
    env = dict(os.environ, LEAN_PATH=str(canonical_root))
    compile_result = subprocess.run(
        ["lean", "-j1", "-o", str(conditional_object), str(conditional_source)],
        cwd=ROOT,
        env=env,
        text=True,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        check=True,
    )
    (work / "raw47-conditional-compile.log").write_text(
        compile_result.stdout, encoding="utf-8"
    )

    raw58_meta, raw58_dirs = raw58.download_raw58(work)
    linked = work / "linked"
    families = [
        (
            "canonical37",
            [canonical_root],
            ["Raw47Canonical37AfterRaw112", "Raw47Canonical37ConditionalAfterRaw112"],
        ),
        ("raw58", raw58_dirs, ["Raw58Exact"]),
    ]
    a68.link_reachable([[canonical_root], raw58_dirs], work, linked, families=families)

    audit = work / "reachable-link-audit.json"
    assert audit.is_file(), audit
    prepared = {
        "canonical37": canonical37_receipt,
        "canonical37_predecessor": {
            "theorem": predecessor.get("exact_at_champion_score"),
            "previous_residual_count": 38,
            "remaining_residual_count": 37,
        },
        "raw58": raw58_meta,
        "linked_root": str(linked),
        "linked_audit_sha256": a68.sha(audit),
        "raw47_conditional_source": str(conditional_source.relative_to(ROOT)),
    }
    (work / "prepared.json").write_text(
        json.dumps(prepared, indent=2, sort_keys=True) + "\n",
        encoding="utf-8",
    )
    (work / "linked_root.txt").write_text(str(linked) + "\n", encoding="utf-8")
    print(json.dumps(prepared, indent=2, sort_keys=True), flush=True)

if __name__ == "__main__":
    main()
