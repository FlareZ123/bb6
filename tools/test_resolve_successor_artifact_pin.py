#!/usr/bin/env python3
"""Focused fixtures for authenticated Canonical36 artifact pin derivation."""
import hashlib
import json
from pathlib import Path
import tempfile

from resolve_successor_artifact_pin import (
    ARTIFACT, ROOT, THEOREM, WORKFLOW, resolve_pin,
)


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def fixture(root):
    root = Path(root)
    evidence = root / "evidence"
    evidence.mkdir(parents=True)
    receipt = {
        "source_revision": "a" * 40,
        "exact_at_champion_score": THEOREM,
        "axioms": {THEOREM: ["Classical.choice", "Quot.sound", "propext"]},
    }
    receipt_path = evidence / "canonical36-raw42-after-raw47.json"
    receipt_path.write_text(json.dumps(receipt), encoding="utf-8")
    delta = {
        "workflow_run_id": "47708579119",
        "source_revision": "a" * 40,
        "artifact_name": ARTIFACT,
        "previous_residual_count": 37,
        "remaining_residual_count": 36,
        "root": ROOT,
        "theorem": THEOREM,
        "source_receipt_sha256": sha(receipt_path),
        "axioms": receipt["axioms"],
    }
    delta_path = root / "delta.json"
    delta_path.write_text(json.dumps(delta), encoding="utf-8")
    run = {
        "status": "completed",
        "conclusion": "success",
        "event": "workflow_dispatch",
        "path": WORKFLOW,
        "head_sha": "a" * 40,
    }
    artifacts = [{
        "name": ARTIFACT,
        "id": 16015513609,
        "expired": False,
        "digest": "sha256:" + "b" * 64,
        "size_in_bytes": 5135997436,
    }]
    return run, artifacts, delta_path


def expect_error(fn, fragment):
    try:
        fn()
    except ValueError as exc:
        assert fragment in str(exc), (fragment, str(exc))
    else:
        raise AssertionError(f"expected ValueError containing {fragment!r}")


with tempfile.TemporaryDirectory() as tmp:
    run, artifacts, delta = fixture(tmp)
    pin = resolve_pin(run, artifacts, 47708579119, 16015513609,
                      "b" * 64, delta)
    assert pin == sha(delta)

    expect_error(
        lambda: resolve_pin(run, artifacts, 47708579119, 16015513609,
                            "c" * 64, delta),
        "digest mismatch",
    )
    bad = dict(json.loads(delta.read_text()))
    bad["remaining_residual_count"] = 35
    delta.write_text(json.dumps(bad))
    expect_error(
        lambda: resolve_pin(run, artifacts, 47708579119, 16015513609,
                            "b" * 64, delta),
        "37-to-36",
    )

print("PASS: exact artifact identity, source receipt, roster edge and axiom fixtures")
