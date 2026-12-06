#!/usr/bin/env python3
"""Exercise mixed affected/unaffected theorem roots using real Lean objects.

The proof depends on a literal in a stable sibling and on a conflicting
definition in a different sibling. The source consumer must import the actual
relocated theorem, with the original literal name. Missing roots and roots
outside the producer import cone must fail before replay.
"""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

REPO = Path(__file__).resolve().parents[1]
SLICE = REPO / "im-results/agent32-raw59/kernel-slice"
sys.path.insert(0, str(REPO / "im-results/agent11-raw39"))
from chunked_kernel_replay import relocate_chunked
from stage_relocate import relocate
from immutable_object_views import hardlink_object, merge_objects, digest, require_space


def run(args, cwd, lean_path=None):
    env = dict(os.environ)
    if lean_path is not None:
        env["LEAN_PATH"] = str(lean_path)
    return subprocess.run(args, cwd=cwd, env=env, check=True,
                          text=True, capture_output=True)


def compile_lean(directory, module, source):
    (directory / (module + ".lean")).write_text(source)
    run(["lean", "-o", module + ".olean", module + ".lean"],
        directory, directory)


class MixedRoots(unittest.TestCase):
    def test_real_kernel_replay(self):
        with tempfile.TemporaryDirectory(prefix="mixed-kernel-roots-") as tmp:
            root = Path(tmp)
            producer = root / "producer"
            base = root / "base"
            producer.mkdir()
            base.mkdir()
            compile_lean(producer, "MixStable", "def mixLiteral : Nat := 7\n")
            compile_lean(producer, "MixConflict", "def mixMarker : Nat := 1\n")
            compile_lean(producer, "MixUnseen", "def mixExtra : Nat := 4\n")
            compile_lean(producer, "MixTop",
                         "import MixStable\nimport MixConflict\nimport MixUnseen\n"
                         "theorem mixBound : mixLiteral + mixMarker + mixExtra = 12 := rfl\n")
            compile_lean(producer, "MixOutside", "def mixOutside : Nat := 9\n")
            shutil.copy2(producer / "MixStable.olean", base / "MixStable.olean")
            compile_lean(base, "MixConflict", "def mixMarker : Nat := 2\n")
            shutil.copy2(SLICE / "KernelStage.lean", root / "KernelStage.lean")
            run(["lean", "-c", "KernelStage.c", "KernelStage.lean"], root)
            run(["leanc", "-O2", "-o", "kernelstage", "KernelStage.c"], root)
            common = dict(producer_files=sorted(producer.glob("*.olean")),
                          base=base, root_module="MixTop",
                          prefix="A40Mix", tool=root / "kernelstage")
            original_hashes = {p: digest(p) for d in (producer, base) for p in d.glob("*.olean")}
            requested = ["mixBound", "mixLiteral"]
            for method, suffix in [(relocate, "per-module"),
                                   (relocate_chunked, "chunked")]:
                with self.subTest(method=suffix):
                    extra = {"space_gate": require_space} if method is relocate_chunked else {}
                    report, objects, names = method(
                        **common, work=root / suffix, root_names=requested,
                        object_installer=hardlink_object, **extra)
                    self.assertTrue((producer / "MixUnseen.olean").samefile(objects / "MixUnseen.olean"))
                    self.assertTrue(report["complete"])
                    self.assertEqual(report["root_names"],
                                     {"mixBound": "A40Mix.mixBound",
                                      "mixLiteral": "mixLiteral"})
                    self.assertIn("mixBound", names)
                    self.assertIn("mixMarker", names)
                    self.assertNotIn("mixLiteral", names)
                    self.assertEqual(report["affected_modules"], 2)
                    check = root / "Check.lean"
                    check.write_text(
                        f"import {report['staged_root']}\n"
                        "example : mixLiteral + A40Mix.mixMarker + mixExtra = 12 := A40Mix.mixBound\n"
                        "example : mixMarker = 2 := rfl\n"
                        "#print axioms A40Mix.mixBound\n")
                    # The conflicting original base declaration is not
                    # necessarily imported by the replay; import it explicitly.
                    check.write_text(check.read_text().replace(
                        "\nexample :", "\nimport MixConflict\nexample :", 1))
                    merged = root / (suffix + "-merged")
                    merged.mkdir()
                    merge_objects(base, merged)
                    merge_objects(objects, merged)
                    for obj in objects.glob("*.olean"):
                        self.assertTrue(obj.samefile(merged / obj.name))
                    p = run(["lean", str(check)], root, merged)
                    self.assertIn("does not depend on any axioms", p.stdout)
                    shutil.rmtree(merged)
                    self.assertEqual({p: digest(p) for p in original_hashes}, original_hashes)
                    if method is relocate_chunked:
                        restored, restored_objects, _ = relocate_chunked(
                            **common, work=root / "resumed", root_names=requested,
                            object_installer=hardlink_object, space_gate=require_space,
                            resume_from=root / suffix)
                        self.assertTrue(restored["complete"])
                        self.assertEqual(restored["staged_root"], report["staged_root"])
                        stage = report["staged_root"] + ".olean"
                        self.assertTrue((restored_objects / stage).samefile(objects / stage))
                        p = run(["lean", str(check)], root,
                                os.pathsep.join(map(str, [restored_objects, base])))
                        self.assertIn("does not depend on any axioms", p.stdout)
            for root_name in ("mixMissing", "mixOutside"):
                with self.subTest(root=root_name):
                    with self.assertRaisesRegex(ValueError, "0 owners"):
                        relocate_chunked(**common, work=root / root_name,
                                         root_names=["mixBound", root_name])
            # All-compatible link retains its existing public mapping.
            clean = root / "clean"
            clean.mkdir()
            shutil.copy2(producer / "MixStable.olean", clean / "MixStable.olean")
            args = dict(common, base=clean)
            report, objects, names = relocate_chunked(
                **args, work=root / "compatible", root_names=requested,
                allow_compatible=True, object_installer=hardlink_object)
            self.assertTrue((producer / "MixTop.olean").samefile(objects / "MixTop.olean"))
            self.assertEqual(report["mode"], "authenticated-original-compatible-link")
            self.assertEqual(report["root_names"], {n: n for n in requested})
            self.assertEqual(names, set(requested))


class Raw42Template(unittest.TestCase):
    def test_transport_uses_global_cover_name(self):
        # The real final source names cover_global, not the small parent
        # certificate. Keep the two contracts explicit.
        import ast
        here = REPO / "im-results/agent10-raw42-after-raw47"
        source = (here / "consume.py").read_text()
        template = (here / "Raw42Canonical36AfterRaw47.lean").read_text()
        vals = {}
        for node in ast.parse(source).body:
            if isinstance(node, ast.Assign) and isinstance(node.value, ast.Constant):
                for target in node.targets:
                    if isinstance(target, ast.Name):
                        vals[target.id] = node.value.value
        self.assertIn(vals["FINAL_PARENT_THEOREM"], template)
        self.assertNotIn(vals["PARENT_THEOREM"], template)
        self.assertIn('FINAL_PARENT_THEOREM, "BB6.Agent10Raw42KernelBridge.cover"', source)


if __name__ == "__main__":
    unittest.main()
