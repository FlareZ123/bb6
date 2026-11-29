#!/usr/bin/env python3
"""Regression tests for manifest-first q0 proof-object joins."""
import hashlib
import importlib.util
import json
from pathlib import Path
import tempfile
import unittest

SCRIPT = Path(__file__).with_name("shard-coarse-proof.py")
SPEC = importlib.util.spec_from_file_location("shard_coarse_proof", SCRIPT)
SHARD = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(SHARD)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def entry(name, imports, content):
    return {
        "module": name,
        "source_sha256": digest((name + ":source").encode()),
        "project_imports": imports,
        "olean_sha256": digest(content),
        "import_closure_sha256": digest((name + ":closure").encode()),
        "module_identity_sha256": digest((name + ":identity").encode()),
        "olean_path": name + ".olean",
    }


def manifest(entries):
    return {
        "schema_version": 1,
        "lean_version": "Lean (version 4.36.0-rc2, test)",
        "lean_binary": {"sha256": "a" * 64},
        "proof_source_revision": "b" * 40,
        "module_count": len(entries),
        "modules": entries,
    }


def write_folder(root, name, entries, objects):
    folder = root / name
    folder.mkdir()
    (folder / "manifest.json").write_text(json.dumps(manifest(entries), indent=2))
    for module, content in objects.items():
        (folder / (module + ".olean")).write_bytes(content)
    return folder


class ManifestFirstMergeTests(unittest.TestCase):
    def test_late_identity_conflict_is_reported_before_any_copy(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            base = entry("base", [], b"base-object")
            shared = entry("shared", ["base"], b"shared-object")
            conflict = entry("shared", ["base"], b"different-shared-object")
            good = entry("good_root", ["shared"], b"good-root-object")
            core = write_folder(root, "core", [base, shared], {
                "base": b"base-object",
                "shared": b"shared-object",
            })
            shard = write_folder(root, "shard", [conflict, good], {
                "shared": b"different-shared-object",
                "good_root": b"good-root-object",
            })
            output = root / "union"
            with self.assertRaises(SystemExit):
                SHARD.merge(core, [shard], output)
            self.assertFalse(output.exists())
            report = json.loads((root / "union-preflight.json").read_text())
            self.assertFalse(report["ok"])
            self.assertEqual(report["module_conflicts"][0]["module"], "shared")
            self.assertIn("good_root", report["module_names"])

    def test_thinned_shared_object_and_prior_union_supply_missing_root(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            base = entry("base", [], b"base-object")
            root_a = entry("root_a", ["base"], b"root-a-object")
            root_b = entry("root_b", ["base"], b"root-b-object")
            core = write_folder(root, "core", [base], {"base": b"base-object"})
            # The shard retains the shared module's manifest entry but is
            # intentionally thinned: its object is supplied by the core.
            shard = write_folder(root, "shard", [base, root_a], {
                "root_a": b"root-a-object",
            })
            # The prior partial union supplies a root absent from the new shard.
            prior = write_folder(root, "prior", [root_b], {
                "root_b": b"root-b-object",
            })
            output = root / "union"
            SHARD.merge(core, [shard, prior], output)
            merged = json.loads((output / "manifest.json").read_text())
            names = {item["module"] for item in merged["modules"]}
            self.assertEqual(names, {"base", "root_a", "root_b"})
            for name in names:
                self.assertTrue((output / (name + ".olean")).is_file())


if __name__ == "__main__":
    unittest.main()
