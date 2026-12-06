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
            compile_lean(producer, "MixTop",
                         "import MixStable\nimport MixConflict\n"
                         "theorem mixBound : mixLiteral + mixMarker = 8 := rfl\n")
            compile_lean(producer, "MixOutside", "def mixOutside : Nat := 9\n")
            shutil.copy2(producer / "MixStable.olean", base / "MixStable.olean")
            compile_lean(base, "MixConflict", "def mixMarker : Nat := 2\n")
            shutil.copy2(SLICE / "KernelStage.lean", root / "KernelStage.lean")
            run(["lean", "-c", "KernelStage.c", "KernelStage.lean"], root)
            run(["leanc", "-O2", "-o", "kernelstage", "KernelStage.c"], root)
            common = dict(producer_files=sorted(producer.glob("*.olean")),
                          base=base, root_module="MixTop",
                          prefix="A40Mix", tool=root / "kernelstage")
            requested = ["mixBound", "mixLiteral"]
            for method, suffix in [(relocate, "per-module"),
                                   (relocate_chunked, "chunked")]:
                with self.subTest(method=suffix):
                    report, objects, names = method(
                        **common, work=root / suffix, root_names=requested)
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
                        "example : mixLiteral + A40Mix.mixMarker = 8 := A40Mix.mixBound\n"
                        "example : mixMarker = 2 := rfl\n"
                        "#print axioms A40Mix.mixBound\n")
                    # The conflicting original base declaration is not
                    # necessarily imported by the replay; import it explicitly.
                    check.write_text(check.read_text().replace(
                        "\nexample :", "\nimport MixConflict\nexample :", 1))
                    p = run(["lean", str(check)], root,
                            os.pathsep.join(map(str, [objects, base])))
                    self.assertIn("does not depend on any axioms", p.stdout)
            for root_name in ("mixMissing", "mixOutside"):
                with self.subTest(root=root_name):
                    with self.assertRaisesRegex(ValueError, "0 owners"):
                        relocate_chunked(**common, work=root / root_name,
                                         root_names=["mixBound", root_name])
            # All-compatible link retains its existing public mapping.
            clean = root / "clean"
            clean.mkdir()
            for f in producer.glob("*.olean"):
                shutil.copy2(f, clean / f.name)
            args = dict(common, base=clean)
            report, _, names = relocate_chunked(
                **args, work=root / "compatible", root_names=requested,
                allow_compatible=True)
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
