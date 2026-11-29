#!/usr/bin/env python3
"""Tests for exhaustive Lean import-source diagnostics."""
from __future__ import annotations

import tempfile
import unittest
from pathlib import Path

from audit_lean_source_graph import audit_source_graph


class LeanSourceGraphAuditTests(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory()
        self.repo = Path(self.temporary.name) / "repo"
        self.generated = Path(self.temporary.name) / "generated"
        self.repo.mkdir()
        self.generated.mkdir()
        (self.repo / "Root.lean").write_text("import A\nimport B\n")
        (self.repo / "A.lean").write_text("import MissingA\n")
        (self.repo / "Duplicate.lean").write_text("def trackedDuplicate := True\n")
        (self.generated / "B.lean").write_text(
            "import MissingB\nimport Deep\nimport Duplicate\n"
        )
        nested = self.generated / "nested" / "Deep.lean"
        nested.parent.mkdir()
        nested.write_text("import MissingC\n")
        (self.generated / "Duplicate.lean").write_text(
            "def generatedDuplicate := True\n"
        )

    def tearDown(self):
        self.temporary.cleanup()

    def test_collects_all_missing_and_ambiguous_imports(self):
        report = audit_source_graph(
            self.repo / "Root.lean",
            [self.generated],
            repo_root=self.repo,
        )
        missing = {(item["importer"], item["module"]) for item in report["missing"]}
        self.assertEqual(
            missing,
            {("A", "MissingA"), ("B", "MissingB"), ("Deep", "MissingC")},
        )
        self.assertEqual(
            {(item["importer"], item["module"]) for item in report["ambiguous"]},
            {("B", "Duplicate")},
        )
        self.assertEqual(report["status"], "blocked")
        self.assertIn("Deep", report["sources"])
        self.assertEqual(report["resolved_module_count"], 4)

    def test_exact_override_resolves_duplicate_and_keeps_generated_descendants(self):
        selected = self.generated / "Duplicate.lean"
        report = audit_source_graph(
            self.repo / "Root.lean",
            [self.generated],
            overrides={"Duplicate": str(selected)},
            repo_root=self.repo,
        )
        self.assertEqual(report["ambiguous"], [])
        self.assertEqual(
            {(item["importer"], item["module"]) for item in report["missing"]},
            {("A", "MissingA"), ("B", "MissingB"), ("Deep", "MissingC")},
        )
        self.assertEqual(report["sources"]["Duplicate"]["path"], str(selected))

    def test_reports_import_cycles(self):
        (self.repo / "A.lean").write_text("import B\n")
        (self.generated / "B.lean").write_text("import A\n")
        report = audit_source_graph(
            self.repo / "Root.lean",
            [self.generated],
            repo_root=self.repo,
        )
        self.assertIn(["A", "B", "A"], report["cycles"])


if __name__ == "__main__":
    unittest.main()
