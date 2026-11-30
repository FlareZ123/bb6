#!/usr/bin/env python3
"""Exercise the pre-source-recovery boundary using synthetic receipt fixtures."""
import json
import shutil
import tempfile
import unittest
from pathlib import Path

from canonical37_acceptance_checkpoint import create, verify, restore, NAME, THEOREMS
from canonical37_export_checkpoint import CheckpointError, sha256_file, ROOT_MODULE
from test_canonical37_export_checkpoint import Canonical37ExportCheckpointTests


class EarlyCheckpointTests(unittest.TestCase):
    def make_work(self, tmp):
        work, rev = Canonical37ExportCheckpointTests().make_work(tmp)
        e = work / "evidence"
        metadata = work / "raw47-kernel-replay"
        canonical = work / "canonical"
        shutil.copy2(work / "canonical37-generated-sources/Raw39Canonical40Bridge.lean",
                     work / "Raw39Canonical40Bridge.lean")
        # Model interruption before the generated-source/export inventory stage.
        shutil.rmtree(work / "canonical37-generated-sources")
        for p in (e / "replay-metadata/raw47").iterdir():
            shutil.copy2(p, metadata / p.name)
        shutil.rmtree(e / "replay-metadata")
        (e / "replay-stage-index.json").unlink()
        (metadata / "exact-kernel-pairs.tsv").write_text("fixture\n")
        report_path = e / "raw47-kernel-replay-report.json"
        report = json.loads(report_path.read_text())
        for name, pin in report["selected_producer_modules"].items():
            obj = canonical / (name + ".olean")
            obj.write_bytes(name.encode())
            pin["olean_sha256"] = sha256_file(obj)
        report_path.write_text(json.dumps(report))
        (metadata / "report.json").write_text(json.dumps(report))
        bridge_obj = canonical / "Raw47KernelBridge.olean"
        bridge_obj.write_bytes(b"bridge-object")
        full_path = e / "raw47-after-raw112-canonical37.json"
        full = json.loads(full_path.read_text())
        full.update(raw47_accepted_run_id=46068688341,
                    root_olean_sha256=sha256_file(canonical / (ROOT_MODULE + ".olean")),
                    source_sha256="b" * 64,
                    theorems={t: ["propext"] for t in THEOREMS},
                    raw47_transport={"relocation": {
                        "report": report,
                        "source_sha256": sha256_file(metadata / "Raw47KernelBridge.lean"),
                        "bridge_olean_sha256": sha256_file(bridge_obj),
                    }})
        full_path.write_text(json.dumps(full))
        return work, rev

    def test_restore_before_source_recovery(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            work, rev = self.make_work(root)
            checkpoint = root / "checkpoint"
            m = create(work, checkpoint, "123", rev)
            self.assertEqual(m["artifact_name"], NAME)
            self.assertFalse((checkpoint / "canonical37-generated-sources").exists())
            self.assertEqual(len(list(work.rglob(ROOT_MODULE + ".olean"))), 1)
            shutil.rmtree(work)
            restore(checkpoint, work, "123", rev)
            self.assertEqual(len(list(work.rglob(ROOT_MODULE + ".olean"))), 1)
            self.assertFalse((work / "evidence/replay-stage-index.json").exists())

    def test_reject_wrong_pins_and_tampering(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            work, rev = self.make_work(root)
            checkpoint = root / "checkpoint"
            create(work, checkpoint, "123", rev)
            with self.assertRaises(CheckpointError):
                verify(checkpoint, "124", rev)
            with self.assertRaises(CheckpointError):
                verify(checkpoint, "123", "c" * 40)
            (checkpoint / "canonical/SweepData.olean").write_bytes(b"changed")
            with self.assertRaises(CheckpointError):
                verify(checkpoint, "123", rev)

    def test_reject_nested_and_forbidden_axiom(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            work, rev = self.make_work(root)
            with self.assertRaises(CheckpointError):
                create(work, work / "checkpoint", "123", rev)
            p = work / "evidence/raw47-after-raw112-canonical37.json"
            full = json.loads(p.read_text())
            full["theorems"][next(iter(THEOREMS))] = ["sorryAx"]
            p.write_text(json.dumps(full))
            with self.assertRaises(CheckpointError):
                create(work, root / "checkpoint", "123", rev)


if __name__ == "__main__":
    unittest.main()
