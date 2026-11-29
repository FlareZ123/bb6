#!/usr/bin/env python3
"""Tests for authenticated Canonical37 sweep-extension export checkpoints."""

from __future__ import annotations

import json
import tempfile
import unittest
from pathlib import Path

from canonical37_export_checkpoint import (
    CheckpointError,
    create_checkpoint,
    restore_checkpoint,
    sha256_file,
    verify_checkpoint,
)


class Canonical37ExportCheckpointTests(unittest.TestCase):
    def make_work(self, root: Path) -> tuple[Path, str]:
        work = root / "work"
        for name in (
            "canonical",
            "evidence/replay-metadata/raw47",
            "raw47-kernel-replay/selected-sources",
            "canonical37-generated-sources",
            "raw39-replay-metadata",
            "kernel-tool",
        ):
            (work / name).mkdir(parents=True, exist_ok=True)
        revision = "a" * 40
        (work / "canonical" / "Raw47Canonical37AfterRaw112.olean").write_bytes(b"root-object")
        bridge = "import Raw39LAComplete\ntheorem bridge : True := True.intro\n"
        raw47_bridge = "import Raw39Canonical40Bridge\ntheorem raw47Bridge : True := True.intro\n"
        (work / "Raw39Canonical40Bridge.lean").write_text(bridge)
        (work / "Raw47KernelBridge.lean").write_text(raw47_bridge)
        (work / "canonical37-generated-sources" / "Raw39Canonical40Bridge.lean").write_text(bridge)
        (work / "canonical37-generated-sources" / "Raw47KernelBridge.lean").write_text(raw47_bridge)
        modules = (
            "Raw39LAComplete", "Raw39LBComplete", "Raw391LAComplete",
            "Raw391REComplete", "Raw390LEComplete", "Raw391LEComplete",
            "Raw112Data", "FourHoleData", "Canonical40Extra57",
            "Canonical46ReadyR106R79R83R85R69R73R78",
            "Canonical41Extra63R61R67R59R122",
            "Raw57LA1Data", "Raw57LB0Data", "Raw57LB1Data", "Raw57LC0Data",
            "Raw57LC1Data", "Raw57LD0Data", "Raw57LE1Data", "Raw57LF0Data",
            "Raw57LF1Data", "Raw57RAData", "Raw57RA1Data", "Raw57RB0Data",
            "Raw57RB1Data", "Raw57RC0Data", "Raw57RC1Data", "Raw57RE0Data",
            "Raw57RE1Data", "Raw57RF0Data", "Raw57RF1Data",
        )
        for module in modules:
            (work / "canonical37-generated-sources" / f"{module}.lean").write_text(
                f"theorem {module} : True := True.intro\n"
            )
        selected = {}
        for module in ("SweepData", "Raw47Complete"):
            source = f"theorem {module} : True := True.intro\n"
            path = work / "raw47-kernel-replay" / "selected-sources" / f"{module}.lean"
            path.write_text(source)
            selected[module] = {"source_sha256": sha256_file(path)}
        receipt_path = work / "evidence/replay-metadata/raw47/extension-receipt.json"
        receipt_path.write_text(json.dumps({"old_sha256": "1" * 64, "new_sha256": "2" * 64}))
        producer_path = work / "evidence/replay-metadata/raw47/raw47-source-manifest.json"
        producer_path.write_text(json.dumps({"modules": ["SweepData", "Raw47Complete"]}))
        (work / "evidence/replay-metadata/raw47/other-objects.txt").write_text("Other.olean\n")
        (work / "evidence/replay-metadata/raw47/other-object-sha256.tsv").write_text(
            "Other.olean\t" + "3" * 64 + "\n"
        )
        raw112 = {
            "source_revision": revision,
            "remaining_residual_count": 38,
            "raw39_transport_mode": "chunked-kernel-replay",
            "raw39_bridge_source_sha256": sha256_file(work / "Raw39Canonical40Bridge.lean"),
        }
        conditional = {"source_revision": revision, "predecessor_source_revision": revision}
        raw47 = {
            "source_revision": revision,
            "previous_residual_count": 38,
            "remaining_residual_count": 37,
            "exact_at_champion_score": "BB6.Agent29Raw47AfterRaw112.exact_at_champion_score",
            "raw47_accepted_parent": {"table": "1RB---_1RC---_0RD---_1LD0RC_------_------"},
        }
        raw39_report = {"mode": "chunked-kernel-replay", "chunks": []}
        raw47_report = {
            "mode": "authenticated-sweepdata-conservative-extension",
            "complete": True,
            "chunks": [],
            "extension_receipt_sha256": sha256_file(receipt_path),
            "producer_manifest_sha256": sha256_file(producer_path),
            "selected_producer_modules": selected,
        }
        values = {
            "raw112-after-raw39-canonical38.json": raw112,
            "raw47-conditional-after-raw112-canonical37.json": conditional,
            "raw47-after-raw112-canonical37.json": raw47,
            "raw39-replay-report.json": raw39_report,
            "raw47-kernel-replay-report.json": raw47_report,
            "replay-stage-index.json": {"schema_version": 1, "stage_modules": []},
            "raw39-parent-accepted.json": {},
            "raw39-la-source-manifest.json": {},
            "raw39-object-merge.json": {},
            "canonical40-raw57-delta.json": {},
        }
        for name, value in values.items():
            (work / "evidence" / name).write_text(json.dumps(value))
        return work, revision

    def test_create_verify_and_restore_preserves_exact_inputs(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            work, revision = self.make_work(root)
            checkpoint = root / "checkpoint"
            manifest = create_checkpoint(work, checkpoint, "46291278332", revision)
            self.assertEqual(manifest["artifact_name"], "canonical37-sweep-extension-export-checkpoint")
            self.assertEqual(manifest["acceptance"]["selected_producer_module_count"], 2)
            verified = verify_checkpoint(checkpoint, "46291278332")
            self.assertEqual(verified["proof_source_revision"], revision)
            restored = root / "restored-work"
            restore_checkpoint(checkpoint, restored, "46291278332")
            self.assertEqual(
                (restored / "canonical37-generated-sources" / "Raw57RF1Data.lean").read_text(),
                (work / "canonical37-generated-sources" / "Raw57RF1Data.lean").read_text(),
            )
            self.assertTrue((restored / "canonical" / "Raw47Canonical37AfterRaw112.olean").is_file())

    def test_rejects_tampered_source_and_wrong_run_id(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            work, revision = self.make_work(root)
            checkpoint = root / "checkpoint"
            create_checkpoint(work, checkpoint, "46291278332", revision)
            with self.assertRaises(CheckpointError):
                verify_checkpoint(checkpoint, "46291278333")
            selected = checkpoint / "raw47-kernel-replay/selected-sources/SweepData.lean"
            selected.write_text("theorem SweepData : False := False.elim (by trivial)\n")
            with self.assertRaises(CheckpointError):
                verify_checkpoint(checkpoint, "46291278332")


if __name__ == "__main__":
    unittest.main()
