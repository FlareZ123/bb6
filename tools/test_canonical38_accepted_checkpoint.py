#!/usr/bin/env python3
"""Checkpoint before Raw47; fixture is deliberately not a Lean proof."""
import json
import shutil
import tempfile
import unittest
from pathlib import Path

from canonical38_accepted_checkpoint import create, verify, NAME, MODULE, NS, TARGETS, TABLE
from canonical37_export_checkpoint import CheckpointError, sha256_file


class Canonical38CheckpointTests(unittest.TestCase):
    def fixture(self, root):
        work = root / "work"
        linked = work / "canonical/parts/base/linked"
        linked.mkdir(parents=True)
        evidence = work / "evidence"
        evidence.mkdir()
        (work / "canonical/other").mkdir()
        (work / "canonical/other/duplicate.olean").write_bytes(b"redundant")
        (work / "canonical/download.zip").write_bytes(b"redundant")
        (work / "canonical/other/Generated.lean").write_text("import Std\n")
        (work / "canonical/Canonical40Extra57.lean").write_text("import Std\n")
        bridge = work / "Raw39Canonical40Bridge.lean"
        bridge.write_text("import Std\n")
        for name in (MODULE, "Raw39Canonical40Bridge", "Raw112ClosedCover", "Canonical40Extra57"):
            (linked / (name + ".olean")).write_bytes(name.encode())
        for name in ("raw39-parent-accepted.json", "raw39-la-source-manifest.json",
                     "raw39-object-merge.json", "canonical40-raw57-delta.json"):
            (evidence / name).write_text("{}")
        (evidence / "raw39-replay-report.json").write_text(json.dumps(
            {"mode": "replay", "complete": True}))
        rev = "a" * 40
        c40 = sha256_file(linked / "Canonical40Extra57.olean")
        receipt = {"source_revision": rev, "previous_residual_count": 39,
                   "remaining_residual_count": 38,
                   "exact_at_champion_score": NS + ".exact_at_champion_score",
                   "raw112_parent_theorem": "BB6.Agent47Raw112.parent_cover",
                   "raw112_parent_table": TABLE, "raw112_weighted_bound": 100000,
                   "raw112_run_id": 123, "theorems": {t: ["propext"] for t in TARGETS},
                   "roots": {p.name: sha256_file(p) for p in linked.glob("*.olean")},
                   "raw39_transport_mode": "replay",
                   "raw39_bridge_source_sha256": sha256_file(bridge),
                   "accepted_predecessor": {"canonical40_source_error": None,
                       "canonical40_source_pin": {"module": "Canonical40Extra57",
                           "source_path": "Canonical40Extra57.lean",
                           "source_sha256": sha256_file(work / "canonical/Canonical40Extra57.lean"),
                           "accepted_olean_sha256": c40, "recompiled_olean_sha256": c40,
                           "canonical40_delta_report_sha256": sha256_file(
                               evidence / "canonical40-raw57-delta.json")}}}
        (evidence / "raw112-after-raw39-canonical38.json").write_text(json.dumps(receipt))
        return work, rev

    def test_thin_resume_and_tamper(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            work, rev = self.fixture(root)
            out = root / "checkpoint"
            m = create(work, out, "100", rev)
            self.assertEqual(m["artifact_name"], NAME)
            self.assertFalse((out / "canonical/download.zip").exists())
            self.assertFalse((out / "canonical/other/duplicate.olean").exists())
            self.assertTrue((out / "canonical/other/Generated.lean").is_file())
            shutil.rmtree(work)
            self.assertEqual(verify(out, "100", rev), m)
            with self.assertRaises(CheckpointError):
                verify(out, "101", rev)
            (out / "canonical/other/Generated.lean").write_text("changed")
            with self.assertRaises(CheckpointError):
                verify(out, "100", rev)

    def test_forbidden_axiom(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            work, rev = self.fixture(root)
            p = work / "evidence/raw112-after-raw39-canonical38.json"
            v = json.loads(p.read_text())
            v["theorems"][next(iter(TARGETS))] = ["sorryAx"]
            p.write_text(json.dumps(v))
            with self.assertRaises(CheckpointError):
                create(work, root / "checkpoint", "100", rev)


if __name__ == "__main__":
    unittest.main()
