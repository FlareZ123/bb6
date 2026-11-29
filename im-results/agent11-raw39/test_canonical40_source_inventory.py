#!/usr/bin/env python3
"""Tests for nested Canonical40 artifact metadata discovery."""
from __future__ import annotations

import tempfile
import unittest
from pathlib import Path

from canonical40_source_inventory import find_canonical40_delta


class Canonical40SourceInventoryTests(unittest.TestCase):
    def test_finds_nested_delta_report(self):
        with tempfile.TemporaryDirectory() as temporary:
            work = Path(temporary)
            expected = (work / "canonical40-raw57" / "metadata" / "15234886499"
                        / "canonical40-raw57-thin-delta" / "payload" / "delta.json")
            expected.parent.mkdir(parents=True)
            expected.write_text('{"status":"accepted"}')
            self.assertEqual(find_canonical40_delta(work, 15234886499), expected)

    def test_finds_root_level_delta_report(self):
        with tempfile.TemporaryDirectory() as temporary:
            work = Path(temporary)
            expected = work / "canonical40-raw57" / "metadata" / "15234886499" / "delta.json"
            expected.parent.mkdir(parents=True)
            expected.write_text("{}")
            self.assertEqual(find_canonical40_delta(work, 15234886499), expected)

    def test_rejects_missing_report(self):
        with tempfile.TemporaryDirectory() as temporary:
            with self.assertRaises(FileNotFoundError):
                find_canonical40_delta(Path(temporary), 15234886499)

    def test_rejects_ambiguous_reports(self):
        with tempfile.TemporaryDirectory() as temporary:
            metadata = Path(temporary) / "canonical40-raw57" / "metadata" / "15234886499"
            for name in ("a/delta.json", "b/delta.json"):
                path = metadata / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text("{}")
            with self.assertRaisesRegex(RuntimeError, "found 2"):
                find_canonical40_delta(Path(temporary), 15234886499)


if __name__ == "__main__":
    unittest.main()
