#!/usr/bin/env python3
"""Small, offline transport regressions; no network or multi-GB artifacts."""
import hashlib
import json
from pathlib import Path
import tempfile
import unittest
import zipfile

import canonical37_archive_transport as t


class TransportTests(unittest.TestCase):
    def metadata(self, pin, wrapper=False):
        result = "success" if wrapper else "failure"
        steps = t.WRAPPER_STEPS if wrapper else t.ORIGINAL_STEPS
        run = dict(id=pin["run_id"], head_sha=pin["head_sha"], head_branch="main",
                   status="completed", conclusion=result, path=pin["workflow"])
        job = dict(name="preserve_accepted_archive" if wrapper else "consume",
                   status="completed", conclusion=result,
                   steps=[dict(number=n, name=v[0], conclusion=v[1]) for n,v in steps.items()])
        artifact = dict(id=pin["artifact_id"], name=pin["name"], size_in_bytes=pin["size"],
                        digest=pin["digest"], expired=False,
                        workflow_run=dict(id=pin["run_id"], head_sha=pin["head_sha"]))
        return run, {"jobs": [job]}, artifact

    def test_exact_pins(self):
        for wrapper, pin in ((False,t.ORIGINAL),(True,t.WRAPPER)):
            run, jobs, artifact = self.metadata(pin, wrapper)
            t.check_metadata(pin,run,jobs,artifact,wrapper=wrapper)
            artifact["expired"] = True
            with self.assertRaises(ValueError):
                t.check_metadata(pin,run,jobs,artifact,wrapper=wrapper)
            t.check_metadata(pin,run,jobs,artifact,wrapper=wrapper,require_live=False)
            artifact["digest"] = "sha256:" + "0"*64
            with self.assertRaises(ValueError):
                t.check_metadata(pin,run,jobs,artifact,wrapper=wrapper,require_live=False)

    def test_failed_acceptance_step(self):
        run,jobs,artifact = self.metadata(t.ORIGINAL)
        jobs["jobs"][0]["steps"][0]["conclusion"] = "failure"
        with self.assertRaises(ValueError):
            t.check_metadata(t.ORIGINAL,run,jobs,artifact)

    def test_archive_byte_pin(self):
        with tempfile.TemporaryDirectory() as d:
            p = Path(d)/"original.zip"
            p.write_bytes(b"fixture")
            pin = {"size":7,"digest":"sha256:"+hashlib.sha256(b"fixture").hexdigest()}
            t.check_archive(p,pin)
            p.write_bytes(b"changed")
            with self.assertRaises(ValueError):
                t.check_archive(p,pin)

    def test_inventory_and_selection(self):
        with tempfile.TemporaryDirectory() as d:
            p = Path(d)/"small.zip"
            root = "canonical/linked/"+t.ROOT_MODULE+".olean"
            contents = {root:b"root", "canonical/linked/A.olean":b"A",
                        "canonical/other/A.olean":b"B", "evidence/receipt.json":b"{}",
                        "Raw39Canonical40Bridge.lean":b"x",
                        "raw47-kernel-replay/selected-sources/SweepData.lean":b"s"}
            m = dict(schema_version=1,artifact_name=t.NAME,run_id=str(t.ORIGINAL["run_id"]),
                     proof_source_revision=t.ORIGINAL["proof_revision"],acceptance={"root":root},
                     files=[dict(path=n,size=len(b),sha256=hashlib.sha256(b).hexdigest())
                            for n,b in contents.items()])
            with zipfile.ZipFile(p,"w") as z:
                z.writestr("checkpoint.json",json.dumps(m))
                for n,b in contents.items(): z.writestr(n,b)
            with zipfile.ZipFile(p) as z:
                _,m,inventory = t.check_inventory(z)
                self.assertEqual(t.select_objects(m,inventory),set(contents)-{"canonical/other/A.olean"})
            with zipfile.ZipFile(p,"a") as z:
                z.writestr("../escape",b"bad")
            with zipfile.ZipFile(p) as z:
                with self.assertRaises(ValueError): t.check_inventory(z)


if __name__ == "__main__":
    unittest.main()
