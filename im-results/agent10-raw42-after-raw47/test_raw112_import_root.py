#!/usr/bin/env python3
"""Focused regression tests for authenticated Raw112 import-root selection."""
from __future__ import annotations

import hashlib
import tempfile
import unittest
from pathlib import Path

from raw112_import_root import MODULE, COVER, resolve_raw112_import_root


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


class Raw112ImportRootTests(unittest.TestCase):
    def fixture(self):
        temporary = tempfile.TemporaryDirectory()
        work = Path(temporary.name)
        parent = work / "canonical" / "parts" / "15159933665" / "1"
        overlay = parent / "raw47-sweep-extension" / "linked"
        parent.mkdir(parents=True)
        overlay.mkdir(parents=True)
        for directory in (parent, overlay):
            (directory / MODULE).write_bytes(b"accepted-raw112-root")
            (directory / COVER).write_bytes(b"accepted-raw112-parent-cover")
        source_revision = "a" * 40
        receipt = {
            "source_revision": source_revision,
            "raw112_parent_theorem": "BB6.Agent47Raw112.parent_cover",
            "remaining_residual_count": 38,
            "roots": {MODULE: digest(parent / MODULE)},
            "source_sha256": "b" * 64,
        }
        manifest = {
            "proof_source_revision": source_revision,
            "files": [
                {
                    "path": path.relative_to(work).as_posix(),
                    "size": path.stat().st_size,
                    "sha256": digest(path),
                }
                for path in sorted(work.rglob("*.olean"))
            ],
        }
        return temporary, work, parent, overlay, receipt, manifest

    def test_selects_original_parent_and_authenticates_overlay_copy(self):
        temporary, work, parent, overlay, receipt, manifest = self.fixture()
        with temporary:
            linked, candidates = resolve_raw112_import_root(work, receipt, manifest)
            self.assertEqual(linked, parent)
            self.assertEqual(set(candidates), {
                parent / MODULE,
                overlay / MODULE,
            })

    def test_fails_closed_when_duplicate_objects_differ(self):
        temporary, work, parent, overlay, receipt, manifest = self.fixture()
        with temporary:
            (overlay / MODULE).write_bytes(b"different-overlay-object")
            manifest["files"] = [
                {
                    "path": path.relative_to(work).as_posix(),
                    "size": path.stat().st_size,
                    "sha256": digest(path),
                }
                for path in sorted(work.rglob("*.olean"))
            ]
            with self.assertRaisesRegex(ValueError, "differs from its source receipt"):
                resolve_raw112_import_root(work, receipt, manifest)

    def test_fails_closed_when_inventory_hash_is_wrong(self):
        temporary, work, parent, overlay, receipt, manifest = self.fixture()
        with temporary:
            manifest["files"][0]["sha256"] = "0" * 64
            with self.assertRaisesRegex(ValueError, "checkpoint inventory mismatch"):
                resolve_raw112_import_root(work, receipt, manifest)

    def test_fails_closed_when_checkpoint_source_revision_differs(self):
        temporary, work, parent, overlay, receipt, manifest = self.fixture()
        with temporary:
            manifest["proof_source_revision"] = "c" * 40
            with self.assertRaisesRegex(ValueError, "source receipt revision"):
                resolve_raw112_import_root(work, receipt, manifest)

    def test_fails_closed_when_original_parent_cover_is_missing(self):
        temporary, work, parent, overlay, receipt, manifest = self.fixture()
        with temporary:
            (parent / COVER).unlink()
            manifest["files"] = [
                {
                    "path": path.relative_to(work).as_posix(),
                    "size": path.stat().st_size,
                    "sha256": digest(path),
                }
                for path in sorted(work.rglob("*.olean"))
            ]
            with self.assertRaisesRegex(ValueError, "parent Cover object is missing"):
                resolve_raw112_import_root(work, receipt, manifest)

    def test_revalidation_receipt_binds_both_duplicate_paths_and_root_hash(self):
        temporary, work, parent, overlay, receipt, manifest = self.fixture()
        with temporary:
            paths = sorted([
                (parent / MODULE).relative_to(work).as_posix(),
                (overlay / MODULE).relative_to(work).as_posix(),
            ])
            cover_hash = digest(parent / COVER)
            receipt["revalidation"] = {
                "revalidated_source_revision": receipt["source_revision"],
                "root_olean_sha256": receipt["roots"][MODULE],
                "theorem_source_sha256": receipt["source_sha256"],
                "raw112_parent_cover_olean_sha256": cover_hash,
                "duplicate_object_paths": paths,
            }
            linked, candidates = resolve_raw112_import_root(work, receipt)
            self.assertEqual(linked, parent)
            receipt["revalidation"]["root_olean_sha256"] = "0" * 64
            with self.assertRaisesRegex(ValueError, "revalidation root hash"):
                resolve_raw112_import_root(work, receipt)


if __name__ == "__main__":
    unittest.main()
