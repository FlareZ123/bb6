#!/usr/bin/env python3
"""Regression for qualified upstream module paths and flat im-results imports.

Run with:
  python3 tools/test_lean_compile_module_index.py
"""
import importlib.util
from pathlib import Path
import tempfile
import sys

ROOT = Path(__file__).resolve().parents[1]
SPEC = importlib.util.spec_from_file_location(
    "lean_compile_closure", ROOT / "tools/lean_compile_closure.py"
)
assert SPEC and SPEC.loader
MODULE = importlib.util.module_from_spec(SPEC)
sys.modules[SPEC.name] = MODULE
SPEC.loader.exec_module(MODULE)


def main():
    with tempfile.TemporaryDirectory(prefix="bb6-module-index-") as tmp:
        source_root = Path(tmp)
        (source_root / "Cryptids").mkdir()
        (source_root / "Cryptids" / "Machines.lean").write_text(
            "namespace Cryptids\nend Cryptids\n", encoding="utf-8"
        )
        nested = source_root / "BusyBeaver" / "BB6" / "NonHalt"
        nested.mkdir(parents=True)
        (nested / "Example.lean").write_text(
            "namespace BusyBeaver\nend BusyBeaver\n", encoding="utf-8"
        )
        (source_root / "BB6ModuleIndexFlatProbe.lean").write_text(
            "namespace BB6ModuleIndexFlatProbe\nend BB6ModuleIndexFlatProbe\n", encoding="utf-8"
        )

        index = MODULE.module_index([source_root])
        import_probe = source_root / "ImportModifiers.lean"
        import_probe.write_text(
            "public import Cryptids.Machines\n"
            "meta import BusyBeaver.Basic\n"
            "import Foo Bar\n",
            encoding="utf-8",
        )
        assert MODULE.parse_imports(import_probe) == [
            "Cryptids.Machines", "BusyBeaver.Basic", "Foo", "Bar"
        ]
        old_overrides = MODULE.OVERRIDES.copy()
        MODULE.OVERRIDES.clear()
        try:
            assert MODULE.resolve_source("Cryptids.Machines", index) == (
                source_root / "Cryptids" / "Machines.lean"
            ).resolve()
            assert MODULE.resolve_source(
                "BusyBeaver.BB6.NonHalt.Example", index
            ) == (nested / "Example.lean").resolve()
            assert MODULE.resolve_source("BB6ModuleIndexFlatProbe", index) == (
                source_root / "BB6ModuleIndexFlatProbe.lean"
            ).resolve()
        finally:
            MODULE.OVERRIDES.update(old_overrides)

    with tempfile.TemporaryDirectory(prefix="bb6-precompiled-inplace-") as tmp:
        source = Path(tmp) / "Probe.olean"
        target = Path(tmp) / "Probe-copy.olean"
        source.write_bytes(b"verified-precompiled-object")
        MODULE.copy_precompiled_object(source, source)
        assert source.read_bytes() == b"verified-precompiled-object"
        MODULE.copy_precompiled_object(source, target)
        assert target.read_bytes() == b"verified-precompiled-object"

    # Exercise the real source-staging loop (not only the object-copy helper).
    # A mock Lean executable is sufficient here: the regression is the
    # SameFileError raised before any kernel invocation.
    with tempfile.TemporaryDirectory(prefix="bb6-source-inplace-") as tmp:
        work = Path(tmp)
        source = work / "BB6InplaceSourceProbe.lean"
        source.write_text("theorem inplaceProbe : True := True.intro\n", encoding="utf-8")
        from unittest.mock import patch
        import subprocess
        def fake_run(args, **kwargs):
            assert args[0] == "lean"
            Path(args[2]).write_bytes(b"mock-object")
            return subprocess.CompletedProcess(args, 0, "")
        with patch.object(MODULE.subprocess, "run", side_effect=fake_run):
            MODULE.compile_closure([source], work, 1, "lean", extra_source_roots=[work])
        assert source.read_text() == "theorem inplaceProbe : True := True.intro\n"
        assert source.with_suffix(".olean").read_bytes() == b"mock-object"

    print("PASS: module resolution and in-place source/object reuse")


if __name__ == "__main__":
    main()
