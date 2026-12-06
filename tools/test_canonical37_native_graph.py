#!/usr/bin/env python3
"""Real rc2 import-DAG and missing-import regressions, before large downloads."""
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

from canonical37_native_graph import reachable, module_rel


class NativeGraphTests(unittest.TestCase):
    def test_exact_native_cone(self):
        with tempfile.TemporaryDirectory() as d:
            d = Path(d)
            env = {**os.environ, "LEAN_PATH": str(d)}
            for name, source in (
                    ("A", "def baseVal : Nat := 37\n"),
                    ("B", "import A\ntheorem baseVal_eq : baseVal = 37 := rfl\n"),
                    ("Root", "import B\ntheorem root_eq : baseVal = 37 := baseVal_eq\n"),
                    ("Unused", "def notInCone := 123\n")):
                (d / (name+".lean")).write_text(source)
                subprocess.run(["lean","-o",name+".olean",name+".lean"], cwd=d, env=env, check=True)
            locate = lambda m: d / module_rel(m)
            graph, std, version = reachable("Root", locate, lambda m: locate(m).is_file())
            self.assertEqual(set(graph), {"Root","A","B"})
            self.assertIn("B",graph["Root"]["imports"])
            self.assertIn("A",graph["B"]["imports"])
            self.assertIn("Init",std)
            self.assertIn("4.36.0-rc2",version)
            (d/"A.olean").unlink()
            with self.assertRaisesRegex(ValueError,"unresolved native import: A"):
                reachable("Root", locate, lambda m: locate(m).is_file())


if __name__ == "__main__":
    unittest.main()
