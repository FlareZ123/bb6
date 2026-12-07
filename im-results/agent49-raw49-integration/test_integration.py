#!/usr/bin/env python3
"""Focused regression for Raw49 transport inputs (no mathematical oracle)."""
from pathlib import Path
from types import ModuleType, SimpleNamespace
import os
import sys
import tempfile
import unittest
from unittest.mock import Mock, patch

from check_after_canonical35 import discover_shard_roots, resume_canonical35, sha


class ShardRootsTest(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.names = {f"raw49-transfer-child-{i}" for i in range(19)}

    def child(self, artifact, nested=True, n=27):
        d = self.root / artifact
        if nested:
            d /= "raw49children"
        d.mkdir(parents=True, exist_ok=True)
        (d / f"Raw49C{n}All.olean").touch()
        return d

    def populate(self, nested=True):
        return sorted([self.child(a, nested, i+27)
                       for i, a in enumerate(sorted(self.names))], key=str)

    def test_exact_nested_layout(self):
        expected = self.populate()
        self.assertEqual(discover_shard_roots(self.root, self.names), expected)

    def test_flat_layout(self):
        expected = self.populate(False)
        self.assertEqual(discover_shard_roots(self.root, self.names), expected)

    def test_missing_shard(self):
        for a in sorted(self.names)[:-1]:
            self.child(a)
        with self.assertRaises(AssertionError):
            discover_shard_roots(self.root, self.names)

    def test_mixed_roots_in_one_artifact(self):
        self.populate()
        self.child("raw49-transfer-child-0", False, 97)
        with self.assertRaises(AssertionError):
            discover_shard_roots(self.root, self.names)

    def test_unpinned_artifact(self):
        self.populate()
        self.child("raw49-transfer-child-99")
        with self.assertRaises(AssertionError):
            discover_shard_roots(self.root, self.names)


class ResumeTest(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.base = self.root / "base"
        self.work = self.root / "work"
        self.linked = self.root / "linked"
        self.c36 = self.root / "c36"
        self.c35 = self.root / "c35"
        for d in (self.base, self.work, self.c36, self.c35):
            d.mkdir()
        for name in ("manifest.json", "closure_receipt.json"):
            (self.base / name).write_text("{}")
        (self.c35 / "delta.json").write_text("exact C35")
        self.r36, self.r35 = self.c36 / "receipt.json", self.c35 / "receipt.json"
        self.r36.write_text("receipt36")
        self.r35.write_text("receipt35")
        self.base_receipt = {"manifest_sha256": "base-pin"}
        self.receipt36 = {"source_revision": "rev36",
                          "canonical37_predecessor": self.base_receipt}
        self.receipt35 = {"source_revision": "rev35", "raw42_remote_resume": None}
        self.remote36 = {"head_sha": "rev36", "source_receipt_sha256": sha(self.r36)}
        self.remote35 = {"head_sha": "rev35", "source_receipt_sha256": sha(self.r35),
                         "artifact_id": 350, "artifact_digest": "sha256:" + "a"*64}
        self.args = SimpleNamespace(
            raw42_work=self.c36, raw43_work=self.c35,
            canonical35_delta_run_id=35, canonical35_artifact_id=350,
            canonical35_artifact_digest="a"*64, canonical36_delta_pin="b"*64,
            canonical36_delta_run_id=36, canonical37_run_id=37,
            canonical37_base_dir=self.base)
        self.successor = ModuleType("successor_delta")
        self.successor.authenticate_remote_delta = Mock(side_effect=lambda *a:
            self.remote35 if a[3] == 43 else self.remote36)
        def materialize(base, base_pin, deltas, pins, target):
            target.mkdir()
            return [{"source_receipt_sha256": sha(self.r36), "remaining_residual_count": 36},
                    {"source_receipt_sha256": sha(self.r35), "remaining_residual_count": 35}]
        self.successor.materialize = Mock(side_effect=materialize)
        self.native = ModuleType("canonical37_object_closure")
        self.native.verify_canonical37_object = Mock(return_value=(self.base_receipt, {}, self.base))

    def resume(self):
        output = self.root / "outputs"
        with patch.dict(sys.modules, {"successor_delta": self.successor,
                                      "canonical37_object_closure": self.native}), \
             patch.dict(os.environ, {"GITHUB_OUTPUT": str(output)}):
            return resume_canonical35(self.args, self.work, self.linked,
                 self.receipt36, self.receipt35, self.r36, self.r35, lambda _: None)

    def test_exact_resume(self):
        self.assertEqual(self.resume(), self.remote35)
        self.successor.materialize.assert_called_once_with(
            self.base, "base-pin", [self.c36, self.c35],
            ["b"*64, sha(self.c35 / "delta.json")], self.linked)
        self.assertTrue((self.linked / "manifest.json").is_file())
        self.assertIn("delta35_run_id=35", (self.root / "outputs").read_text())

    def test_wrong_artifact_id(self):
        self.args.canonical35_artifact_id = 351
        with self.assertRaises(AssertionError):
            self.resume()
        self.successor.materialize.assert_not_called()

    def test_wrong_artifact_digest(self):
        self.args.canonical35_artifact_digest = "c"*64
        with self.assertRaises(AssertionError):
            self.resume()
        self.successor.materialize.assert_not_called()

    def test_wrong_prior_remote_receipt(self):
        self.receipt35["raw42_remote_resume"] = {"head_sha": "other"}
        with self.assertRaises(AssertionError):
            self.resume()
        self.successor.materialize.assert_not_called()

    def test_wrong_base(self):
        self.native.verify_canonical37_object.return_value = ({"manifest_sha256":"other"}, {}, self.base)
        with self.assertRaises(AssertionError):
            self.resume()
        self.successor.materialize.assert_not_called()


if __name__ == "__main__":
    unittest.main()
