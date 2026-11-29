#!/usr/bin/env python3
"""Regression test for the Raw39 metadata handoff consumed by Canonical37 export."""

import json
from pathlib import Path
import tempfile
import unittest

from preserve_raw39_metadata import preserve_raw39_source_metadata


class PreserveRaw39MetadataTest(unittest.TestCase):
    def test_copies_receipt_manifest_and_outer_object_merge(self):
        with tempfile.TemporaryDirectory() as tmp:
            work = Path(tmp) / "work"
            evidence = work / "evidence"
            parent = work / "raw39-parent" / "accepted"
            parent_evidence = parent / "evidence"
            metadata = parent / "metadata" / "artifact-15091944603"
            parent_evidence.mkdir(parents=True)
            metadata.mkdir(parents=True)
            evidence.mkdir(parents=True)

            receipt = {
                "producers": {
                    "0LA": {"run_id": 45766252232, "source_revision": "source-revision"}
                }
            }
            manifest = {
                "artifact_name": "raw39-0LA-semantic-proof",
                "workflow": {"run_id": 45766252232},
                "proof_source_revision": "source-revision",
                "modules": [{
                    "module": "Raw39LAComplete",
                    "source_sha256": "source-sha",
                    "olean_sha256": "olean-sha"
                }]
            }
            merge = {"merged_count": 1438, "conflicts": []}
            (parent_evidence / "parent-accepted.json").write_text(json.dumps(receipt))
            (metadata / "manifest.json").write_text(json.dumps(manifest))
            (evidence / "object-merge.json").write_text(json.dumps(merge))

            preserve_raw39_source_metadata(work, evidence)

            self.assertEqual(
                json.loads((evidence / "raw39-parent-accepted.json").read_text()),
                receipt
            )
            self.assertEqual(
                json.loads((evidence / "raw39-la-source-manifest.json").read_text()),
                manifest
            )
            self.assertEqual(
                json.loads((evidence / "raw39-object-merge.json").read_text()),
                merge
            )
            self.assertFalse((evidence / "raw39-source-preservation-error.txt").exists())


if __name__ == "__main__":
    unittest.main()
