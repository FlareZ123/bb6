#!/usr/bin/env python3
"""Unit tests for the Canonical37 closure packager."""

from __future__ import annotations

import argparse
import importlib.util
import json
import tempfile
import unittest
from pathlib import Path

MODULE_PATH = Path(__file__).with_name("export_canonical37.py")
SPEC = importlib.util.spec_from_file_location("export_canonical37", MODULE_PATH)
assert SPEC and SPEC.loader
exporter = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(exporter)


class ExportCanonical37Tests(unittest.TestCase):
    def test_prepare_preserves_all_generated_bridge_and_chunk_sources(self) -> None:
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            work = root / "work"
            output = work / "canonical37-generated-sources"
            (work / "raw39-generated-sources").mkdir(parents=True)
            (work / "raw47-kernel-replay").mkdir()
            (work / "Raw47KernelBridge.lean").write_text("import Raw47Chunk\n")
            (work / "raw39-generated-sources" / "A10Raw39SliceChunk000.lean").write_text(
                "def raw39Chunk := True\n"
            )
            (work / "raw47-kernel-replay" / "A50Raw47SliceChunk000.lean").write_text(
                "def raw47Chunk := True\n"
            )

            result = exporter.prepare(argparse.Namespace(work=work, output=output))
            self.assertEqual(result, 0)
            self.assertEqual(
                {path.name for path in output.glob("*.lean")},
                {
                    "Raw47KernelBridge.lean",
                    "A10Raw39SliceChunk000.lean",
                    "A50Raw47SliceChunk000.lean",
                },
            )

    def test_package_hashes_objects_and_packages_generated_sources(self) -> None:
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            repo = root / "repo"
            canonical = root / "canonical"
            evidence_dir = root / "evidence"
            output = root / "closure"
            source_rel = Path(exporter.ROOT_SOURCE)
            tracked_source = repo / source_rel
            tracked_source.parent.mkdir(parents=True)
            tracked_source.write_text("theorem exact_at_champion_score : True := True.intro\n")
            generated_source = root / "generated" / "Raw47KernelBridge.lean"
            generated_source.parent.mkdir(parents=True)
            generated_source.write_text("def bridgeMarker : True := True.intro\n")
            canonical.mkdir()
            evidence_dir.mkdir()
            output.mkdir()
            root_object = canonical / f"{exporter.ROOT_MODULE}.olean"
            bridge_object = canonical / "Raw47KernelBridge.olean"
            root_object.write_bytes(b"root-object-fixture")
            bridge_object.write_bytes(b"bridge-object-fixture")

            raw112 = {
                "source_revision": "fixture-revision",
                "raw112_parent_theorem": "BB6.Agent47Raw112.parent_cover",
                "remaining_residual_count": 38,
                "exact_at_champion_score": "BB6.Agent10Raw112Canonical38AfterRaw39.exact_at_champion_score",
            }
            conditional = {
                "source_revision": "fixture-revision",
                "predecessor_source_revision": "fixture-revision",
                "raw47_parent_table": exporter.RAW47_TABLE,
                "raw47_cover_hypothesis": "Cover (WeightedBound 6766859) p47",
                "predecessor_remaining_residual_count": 38,
                "remaining_residual_count_conditional_on_raw47_cover": 37,
                "theorems": {},
            }
            required_theorems = {
                exporter.ROOT_THEOREM,
                "BB6.Agent29Raw47AfterRaw112.literal_eq_accepted_parent",
                "BB6.Agent29Raw47AfterRaw112.p47_source_cover",
                "BB6.Agent29Raw47AfterRaw112.sound_integrated",
                "BB6.Agent29Raw47AfterRaw112.count37",
            }
            raw47 = {
                "source_revision": "fixture-revision",
                "previous_residual_count": 38,
                "remaining_residual_count": 37,
                "raw47_accepted_run_id": exporter.RAW47_RUN_ID,
                "raw47_accepted_parent": {"table": exporter.RAW47_TABLE},
                "exact_at_champion_score": exporter.ROOT_THEOREM,
                "root_olean_sha256": exporter.sha(root_object),
                "source_sha256": exporter.sha(tracked_source),
                "theorems": {name: ["propext"] for name in required_theorems},
            }
            evidence = {
                exporter.EVIDENCE_FILES[0]: raw112,
                exporter.EVIDENCE_FILES[1]: conditional,
                exporter.EVIDENCE_FILES[2]: raw47,
            }
            for name, value in evidence.items():
                (evidence_dir / name).write_text(json.dumps(value))
            checkpoint_report = root / "report.json"
            checkpoint_report.write_text(json.dumps({"chunks": [{"index": 0}]}))

            provenance = []
            for name in exporter.EVIDENCE_FILES:
                provenance.append({
                    "path": str(evidence_dir / name),
                    "sha256": exporter.sha(evidence_dir / name),
                })
            provenance.append({
                "path": str(checkpoint_report),
                "sha256": exporter.sha(checkpoint_report),
            })
            manifest = {
                "schema_version": 1,
                "artifact_name": "canonical37-kernel-closure",
                "claim": {
                    "theorem": exporter.ROOT_THEOREM,
                    "parent_table": exporter.RAW47_TABLE,
                    "weighted_bound": 6766859,
                },
                "lean_version": "Lean (version 4.36.0-rc2, fixture)",
                "workflow": {
                    "run_id": "123",
                    "workflow_head_sha": "fixture-revision",
                },
                "proof_source_revision": "fixture-revision",
                "module_count": 2,
                "roots": [{"module": exporter.ROOT_MODULE}],
                "modules": [
                    {
                        "module": exporter.ROOT_MODULE,
                        "olean_path": f"{exporter.ROOT_MODULE}.olean",
                        "source_path": source_rel.as_posix(),
                        "source_kind": "tracked",
                        "source_sha256": exporter.sha(tracked_source),
                        "olean_sha256": exporter.sha(root_object),
                        "project_imports": ["Raw47KernelBridge"],
                    },
                    {
                        "module": "Raw47KernelBridge",
                        "olean_path": "Raw47KernelBridge.olean",
                        "source_path": str(generated_source),
                        "source_kind": "external",
                        "source_sha256": exporter.sha(generated_source),
                        "olean_sha256": exporter.sha(bridge_object),
                        "project_imports": [],
                    },
                ],
                "provenance_inputs": provenance,
            }
            manifest_path = output / "manifest.json"
            manifest_path.write_text(json.dumps(manifest))

            original_repo = exporter.REPO
            try:
                exporter.REPO = repo
                result = exporter.package(argparse.Namespace(
                    canonical_dir=canonical,
                    manifest=manifest_path,
                    evidence_dir=evidence_dir,
                    checkpoint_report=checkpoint_report,
                    output_dir=output,
                ))
            finally:
                exporter.REPO = original_repo

            self.assertEqual(result, 0)
            packaged = json.loads(manifest_path.read_text())
            bridge_entry = next(
                entry for entry in packaged["modules"]
                if entry["module"] == "Raw47KernelBridge"
            )
            self.assertEqual(bridge_entry["source_kind"], "artifact")
            self.assertEqual(bridge_entry["source_path"], "sources/Raw47KernelBridge.lean")
            self.assertEqual(
                (output / bridge_entry["source_path"]).read_text(),
                generated_source.read_text(),
            )
            self.assertEqual(
                (output / "Raw47KernelBridge.olean").read_bytes(),
                bridge_object.read_bytes(),
            )
            receipt = json.loads((output / "closure_receipt.json").read_text())
            self.assertEqual(receipt["module_count"], 2)
            self.assertEqual(receipt["generated_source_count"], 1)
            self.assertEqual(receipt["remaining_residual_count"], 37)
            self.assertEqual(
                set(receipt["evidence_sha256"]),
                set(exporter.EVIDENCE_FILES) | {"raw47-kernel-replay-report.json"},
            )


if __name__ == "__main__":
    unittest.main()
