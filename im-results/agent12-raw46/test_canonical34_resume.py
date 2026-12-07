#!/usr/bin/env python3
"""Focused no-download regression tests for the accepted Canonical34 resume."""
import unittest
from consume_after_raw49 import parse_resume, pinned_artifact, check_resume_lineage

PINS = ",".join(f"{r}:{a}:{'a'*64}" for r,a in [(1,11),(1,12),(2,13)])

class ResumeTests(unittest.TestCase):
    def test_exact_pins(self):
        self.assertEqual(parse_resume(PINS), [(1,11,"a"*64),(1,12,"a"*64),(2,13,"a"*64)])
        for bad in (PINS.split(",")[0], PINS+",1:14:"+"a"*64, PINS.replace(":13:",":12:"),
                    PINS.replace("a","A",1), PINS.replace("1:11","0:11",1)):
            with self.subTest(bad=bad), self.assertRaises(RuntimeError):
                parse_resume(bad)

    def test_artifact_pin(self):
        a = dict(name="canonical34-kernel-delta", id=13, digest="sha256:"+"a"*64,
                 expired=False, size_in_bytes=10)
        api = lambda path: {"artifacts":[a]}
        self.assertEqual(pinned_artifact(2,13,"a"*64,49,api),a)
        for field,value in (("id",14),("expired",True),("digest","sha256:"+"b"*64),
                            ("name","canonical35-kernel-delta"),("size_in_bytes",0)):
            wrong = dict(a, **{field:value})
            with self.subTest(field=field), self.assertRaises(RuntimeError):
                pinned_artifact(2,13,"a"*64,49,lambda path: {"artifacts":[wrong]})
        with self.assertRaises(RuntimeError):
            pinned_artifact(2,13,"a"*64,49,lambda path: {"artifacts":[a,a]})

    def test_lineage(self):
        base = {"run_id":42,"manifest_sha256":"base"}
        remotes = [{"source_receipt_sha256":"r36"},{"source_receipt_sha256":"r35"},
                   {"source_receipt_sha256":"r34"}]
        r36 = {"canonical37_predecessor":base}
        r35 = {"raw42_remote_resume":remotes[0]}
        r34 = {"canonical37_run_id":42,"raw42_predecessor_sha256":"r36",
               "raw43_remote_resume":remotes[1]}
        check_resume_lineage(base,[r36,r35,r34],remotes)
        for key,value in (("canonical37_run_id",43),("raw42_predecessor_sha256","other"),
                          ("raw43_remote_resume",remotes[2])):
            with self.subTest(key=key), self.assertRaises(RuntimeError):
                check_resume_lineage(base,[r36,r35,dict(r34,**{key:value})],remotes)
        with self.assertRaises(RuntimeError):
            check_resume_lineage(base,[r36,{"raw42_remote_resume":remotes[1]},r34],remotes)

if __name__ == "__main__":
    unittest.main()
