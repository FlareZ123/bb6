#!/usr/bin/env python3
"""Small fail-closed regression fixtures for Canonical37 source recovery."""
import json
import tempfile
import unittest
import zipfile
from pathlib import Path
from unittest.mock import patch

import canonical37_recover_sources as recover
import canonical37_source_bank as bank


class RecoveryTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.root = Path(self.temp.name)
        self.generated = self.root / "generated"
        self.generated.mkdir()
        self.source = b"import BB6Coverage\n"
        self.obj = b"accepted object fixture"
        self.source_sha = recover.sha(self.source)
        self.object_sha = recover.sha(self.obj)
        self.records = {}
        self.artifacts = {}

    def tearDown(self):
        self.temp.cleanup()

    def archive(self, name, files):
        target = self.root / (name + ".zip")
        with zipfile.ZipFile(target, "w") as archive:
            for path, payload in files.items():
                archive.writestr(path, payload)
        return target

    def fake_download(self, key, scratch, artifacts):
        run, aid, name, size, digest, rev = recover.PINS[key]
        artifacts[key] = dict(run_id=run, artifact_id=aid, name=name,
                              size_in_bytes=size, digest="sha256:" + digest,
                              head_sha=rev)
        return self.root / (key + ".zip")

    def pins(self, module):
        return {module: {"olean_sha256": self.object_sha}}

    def test_hash_and_collision_gate(self):
        module = "Fixture"
        with self.assertRaisesRegex(RuntimeError, "source hash mismatch"):
            recover.publish(module, b"wrong", self.source_sha, self.object_sha,
                            self.pins(module), self.generated, self.records, {})
        with self.assertRaisesRegex(RuntimeError, "checkpoint object hash"):
            recover.publish(module, self.source, self.source_sha, "0" * 64,
                            self.pins(module), self.generated, self.records, {})
        self.assertEqual(self.records, {})
        (self.generated / "Fixture.lean").write_text("different")
        with self.assertRaisesRegex(RuntimeError, "collision"):
            recover.publish(module, self.source, self.source_sha, self.object_sha,
                            self.pins(module), self.generated, self.records, {})
        self.assertEqual((self.generated / "Fixture.lean").read_text(), "different")

    def test_0re_common_matches_accepted_repair(self):
        module = "Raw124B0REData"
        revision = recover.PINS["raw124_0re_common"][5]
        check = f"{self.source_sha}  {module}.lean\n"
        split = {"source_commit": revision, "branch": "0RE",
                 "stable_source_sha256": {module + ".lean": self.source_sha}}
        self.archive("raw124_0re", {
            "repair-source/SPLIT_MANIFEST.json": json.dumps(split),
            "SOURCE_COMMIT": revision,
            "RAW124_SOURCE.sha256": check,
            module + ".olean": self.obj,
        })
        self.archive("raw124_0re_common", {
            "SOURCE_COMMIT": revision, "RAW124_SOURCE.sha256": check,
            module + ".lean": self.source,
        })
        with patch.object(recover, "recovery_zip", side_effect=self.fake_download):
            recover.recover_0re([module], self.root, self.generated,
                                self.records, self.artifacts, self.pins(module))
        self.assertEqual((self.generated / (module + ".lean")).read_bytes(), self.source)
        self.assertEqual(self.records[module]["accepted_olean_sha256"], self.object_sha)

    def test_rc_final_matches_prepared_plan(self):
        module = "Agent12RCFinal"
        source_map = {module + ".lean": self.source_sha}
        manifest = {
            "proof_source_revision": recover.PINS["raw124_rc"][5],
            "claim": {"theorem": "BB6.Agent12Raw124ZeroLF1RC.bound_all",
                      "parent_table": "1RB---_1RC---_0RD---_1LD1RE_---1LF_1RC0LF",
                      "weighted_bound": 108667},
            "source_sha256": source_map,
            "objects": {module + ".olean": self.object_sha},
        }
        self.archive("raw124_rc", {
            "manifest.json": json.dumps(manifest), module + ".olean": self.obj,
        })
        self.archive("raw124_rc_prepared", {
            "plan.json": json.dumps({"sources": source_map}),
            "core/" + module + ".lean": self.source,
        })
        with patch.object(recover, "recovery_zip", side_effect=self.fake_download):
            recover.recover_rc([module], self.root, self.generated,
                               self.records, self.artifacts, self.pins(module))
        self.assertEqual(self.records[module]["source_sha256"], self.source_sha)
        self.archive("raw124_rc_prepared", {
            "plan.json": json.dumps({"sources": {module + ".lean": "0" * 64}}),
            "core/" + module + ".lean": self.source,
        })
        with patch.object(recover, "recovery_zip", side_effect=self.fake_download):
            with self.assertRaisesRegex(RuntimeError, "plan differs"):
                recover.recover_rc([module], self.root, self.generated,
                                   {}, {}, self.pins(module))

    def test_partial_bank_exact_recovery_roster(self):
        module = "Raw124M264"
        report = {"failures": {key: "missing" for key in recover.SPECIAL_PROVIDERS},
                  "recovered": {module: {"bank_path": module + ".lean",
                                         "source_sha256": self.source_sha,
                                         "branch_olean_sha256": self.object_sha}},
                  "artifacts": {}}
        checkpoint = {"files": [{"path": "canonical/" + module + ".olean",
                                 "sha256": self.object_sha}]}
        archive = self.archive("partial", {
            "generated/" + module + ".lean": self.source,
            "source-bank-recovery.json": json.dumps(report),
        })
        summary = bank.restore_partial_bank(archive, self.generated, self.records,
                     self.artifacts, [module, *bank.PARTIAL_MISSING], checkpoint)
        self.assertEqual(summary["source_file_count"], 1)
        self.assertEqual(self.records[module]["branch_olean_sha256"], self.object_sha)
        wrong = self.archive("wrong-partial", {
            "generated/" + module + ".lean": b"altered source",
            "source-bank-recovery.json": json.dumps(report),
        })
        with self.assertRaisesRegex(RuntimeError, "source record mismatch"):
            bank.restore_partial_bank(wrong, self.generated, {}, {},
                    [module, *bank.PARTIAL_MISSING], checkpoint)

    def test_duplicate_member_rejected(self):
        archive = self.archive("duplicate", {"a/Fixture.lean": b"a", "b/Fixture.lean": b"b"})
        with zipfile.ZipFile(archive) as z:
            with self.assertRaisesRegex(RuntimeError, "exactly one"):
                recover.member(z, "Fixture.lean")


if __name__ == "__main__":
    unittest.main()
