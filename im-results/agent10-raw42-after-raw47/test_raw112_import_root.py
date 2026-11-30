#!/usr/bin/env python3
"""Focused regression tests for authenticated Raw112 import-root selection."""
from __future__ import annotations

import hashlib
import tempfile
import unittest
from pathlib import Path

from raw112_import_root import MODULE, COVER, resolve_raw112_import_root, merge_revalidated_profiles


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


class Raw112CumulativeProfileTests(unittest.TestCase):
    # Reproduce the pinned producer's 4 + 4 ancestor / 7 successor schema.
    ancestors = [
        "BB6.Agent11Raw39Canonical40Bridge." + name for name in (
            "literal_eq_source", "parent_unique_in_roster40", "weighted_cover",
            "cover_at_champion_threshold",
        )
    ] + [
        "BB6.Agent11Raw39Canonical39Successor." + name for name in (
            "count39", "raw39_cover", "sound_integrated", "exact_at_champion_score",
        )
    ]
    targets = [
        "BB6.Agent10Raw112Canonical38AfterRaw39." + name for name in (
            "p112_count39", "p112_cover", "count38", "raw112_removed",
            "sound_integrated", "sound_at", "exact_at_champion_score",
        )
    ]
    allowed = {"propext", "Classical.choice", "Quot.sound"}

    def fixture(self):
        original = {name: sorted(self.allowed) for name in self.ancestors + self.targets}
        fresh = {name: list(reversed(original[name])) for name in self.targets}
        return original, fresh

    def merge(self, original, fresh):
        return merge_revalidated_profiles(original, fresh, self.targets, self.ancestors, self.allowed)

    def test_cumulative_receipt_preserves_all_15_profiles(self):
        original, fresh = self.fixture()
        merged = self.merge(original, fresh)
        self.assertEqual(len(merged), 15)
        self.assertEqual({name: merged[name] for name in self.ancestors},
                         {name: original[name] for name in self.ancestors})
        self.assertEqual({name: merged[name] for name in self.targets}, fresh)

    def test_missing_ancestor_or_target_is_rejected(self):
        for name in (self.ancestors[0], self.targets[0]):
            original, fresh = self.fixture()
            del original[name]
            with self.assertRaisesRegex(ValueError, "missing"):
                self.merge(original, fresh)
        original, fresh = self.fixture()
        del fresh[self.targets[0]]
        with self.assertRaisesRegex(ValueError, "missing"):
            self.merge(original, fresh)

    def test_extra_theorem_is_rejected_in_either_map(self):
        for which in (0, 1):
            maps = self.fixture()
            maps[which]["unknown.theorem"] = []
            with self.assertRaisesRegex(ValueError, "unexpected"):
                self.merge(*maps)

    def test_changed_allowed_axiom_profile_is_rejected(self):
        original, fresh = self.fixture()
        fresh[self.targets[0]] = ["propext"]
        with self.assertRaisesRegex(ValueError, "differs from accepted receipt"):
            self.merge(original, fresh)

    def test_forbidden_axiom_and_malformed_profile_are_rejected(self):
        for which, name in ((0, self.ancestors[0]), (1, self.targets[0])):
            for invalid in (["sorryAx"], ["Lean.ofReduce"], "propext", None):
                maps = self.fixture()
                maps[which][name] = invalid
                with self.assertRaisesRegex(ValueError, "invalid or forbidden axioms"):
                    self.merge(*maps)


if __name__ == "__main__":
    unittest.main()
